import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.CrossedHomomorphismExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
open scoped Pointwise
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def rightRegularFunctionRep (G : Type) [Group G] : Representation (ZMod p) G (G → ZMod p) where
  toFun x :=
    { toFun := fun f z => f (z * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext z
    simp
  map_mul' x x' := by
    apply LinearMap.ext
    intro f
    funext z
    simp [Module.End.mul_apply, mul_assoc]

theorem sum_comp_surjective_eq_card_ker_smul {Q Q₀ R : Type} [Group Q] [Group Q₀] [Fintype Q] [Fintype Q₀]
    [AddCommMonoid R] (π : Q →* Q₀) (hπ : Function.Surjective π) (F : Q₀ → R) :
    ∑ u, F (π u) = Nat.card π.ker • ∑ v, F v := by
  classical
  rw [Finset.smul_sum, ← Finset.sum_fiberwise Finset.univ π (fun u => F (π u))]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨u₀, rfl⟩ := hπ v
  rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun u => ⟨u₀⁻¹ * u.1, by simp [MonoidHom.mem_ker, u.2]⟩
      invFun := fun k => ⟨u₀ * k.1, by simp [MonoidHom.mem_ker.mp k.2]⟩
      left_inv := fun u => by ext; simp
      right_inv := fun k => by ext; simp }

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ]

theorem exists_openNormal_invariant_of_isLocallyConstant {X : Type} (f : Γ → X) (hf : IsLocallyConstant f) :
    ∃ N : Subgroup Γ, N.Normal ∧ IsOpen (N : Set Γ) ∧ ∀ y, ∀ n ∈ N, f (y * n) = f y := by
  classical
  have hV : ∀ c : X, ∃ V ∈ nhds (1 : Γ), f ⁻¹' {c} * V ⊆ f ⁻¹' {c} := fun c =>
    compact_open_separated_mul_right (hf.isClosed_fiber c).isCompact (hf.isOpen_fiber c) subset_rfl
  choose V hV1 hV2 using hV
  have hW : (⋂ c ∈ Set.range f, V c) ∈ nhds (1 : Γ) :=
    (Filter.biInter_mem hf.range_finite).mpr fun c _ => hV1 c
  obtain ⟨U, hUW, hUo, hU1⟩ := mem_nhds_iff.mp hW
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo hU1
  refine ⟨N.toOpenSubgroup.toSubgroup, N.isNormal', N.toOpenSubgroup.isOpen', fun y n hn => ?_⟩
  have h1 : n ∈ V (f y) := Set.mem_iInter₂.mp (hUW (hN hn)) (f y) ⟨y, rfl⟩
  have h2 : y * n ∈ f ⁻¹' {f y} * V (f y) := Set.mul_mem_mul rfl h1
  exact hV2 _ h2

theorem not_finite_of_surfSys {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : SurfSys p ⊤ g a b) :
    ¬ Finite Γ := by
  intro hfin
  have hg := hS.1
  have hc : 0 < Nat.card (⊤ : Subgroup Γ) := Nat.card_pos
  obtain ⟨t, ⟨-, hta, -⟩, -⟩ := hS.2.2 (Multiplicative (ZMod (p ^ Nat.card (⊤ : Subgroup Γ))))
    (AbsoluteGrothendieck.SecondMomentDistributions.MM.isPGroup_multiplicative_zmod_pow₃ p _)
    (fun j => if (j : ℕ) = 0 then Multiplicative.ofAdd 1 else 1) (fun _ => 1) (by simp)
  have h1 : (a ⟨0, by omega⟩) ^ Nat.card (⊤ : Subgroup Γ) = 1 := pow_card_eq_one'
  have h2 := congrArg (fun z => Multiplicative.toAdd (t z)) h1
  simp only [map_pow, toAdd_pow, hta, map_one, toAdd_one] at h2
  simp only [if_true, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h2
  have h3 := (ZMod.natCast_eq_zero_iff _ _).mp h2
  have h4 := Nat.le_of_dvd hc h3
  have h5 := Nat.lt_pow_self (n := Nat.card (⊤ : Subgroup Γ)) (Fact.out : p.Prime).one_lt
  omega

theorem exists_openNormal_lt {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : SurfSys p ⊤ g a b)
    (N : Subgroup Γ) [N.Normal] (hN : IsOpen (N : Set Γ)) :
    ∃ N' : Subgroup Γ, N'.Normal ∧ IsOpen (N' : Set Γ) ∧ N' ≤ N ∧ ∃ n ∈ N, n ∉ N' := by
  have hex : ∃ n ∈ N, n ≠ 1 := by
    by_contra h
    push_neg at h
    apply not_finite_of_surfSys p hS
    haveI : Finite (Γ ⧸ N) := N.quotient_finite_of_isOpen hN
    have hbot : N = ⊥ := (Subgroup.eq_bot_iff_forall N).mpr h
    have hcard := Subgroup.card_mul_index N
    have hN1 : Nat.card N = 1 := by rw [hbot]; exact Subgroup.card_bot
    rw [hN1, one_mul] at hcard
    apply Nat.finite_of_card_ne_zero
    rw [← hcard]
    exact Subgroup.index_ne_zero_of_finite
  obtain ⟨n, hnN, hn1⟩ := hex
  have hUo : IsOpen ({n}ᶜ : Set Γ) := isOpen_compl_singleton
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo
    (by simpa [eq_comm] using hn1)
  haveI : M.toOpenSubgroup.toSubgroup.Normal := M.isNormal'
  refine ⟨N ⊓ M.toOpenSubgroup.toSubgroup, inferInstance, hN.inter M.toOpenSubgroup.isOpen',
    inf_le_left, n, hnN, fun h => ?_⟩
  exact hM h.2 rfl

theorem exists_surfSys_open_riemannHurwitz (hP : ProP p Γ) {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)}
    (hS : SurfSys p ⊤ g a b) (V : Subgroup Γ) (hV : IsOpen (V : Set Γ)) :
    ∃ (h : ℕ) (a' b' : Fin h → V), SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g := by
  refine AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) Γ hP (fun V => ∃ (h : ℕ) (a' b' : Fin h → V),
      SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g)
    ⟨g, a, b, hS, by rw [Subgroup.index_top]; ring⟩ ?_ V hV
  rintro U U' - ⟨h, a1, b1, hS1, he⟩ hI
  have hh := hS1.1
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  obtain ⟨a2, b2, hS2⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_of_index_p p U U' m a1 b1 hI hS1
  refine ⟨p * m + 1, a2, b2, hS2, ?_⟩
  rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p U U' hI]
  have e : m + U.index = U.index * g := by
    have he' := he
    generalize U.index * g = t at he' ⊢
    omega
  calc p * m + 1 + p * U.index = 1 + p * (m + U.index) := by ring
    _ = 1 + p * U.index * g := by rw [e]; ring
end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
