import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.IndicatorSumDecomposition
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)

section General
variable {X B : Type} [TopologicalSpace X] [CommRing B]

theorem isCont_const_mul {I : Ideal B} {f : X → B} (h : IsCont I f) (b : B) : IsCont I (fun x => b * f x) := by
  refine ⟨h.compact.mul_left, fun e => ?_⟩
  have := (h.smooth e).comp (fun y => Ideal.Quotient.mk (I ^ e) b * y)
  convert this using 1
  funext x
  simp

theorem isCont_ite [T2Space X] {I : Ideal B} {U : Set X} (hU : IsTest .univ U) {φ : X → B}
    (hφ : ∀ e, IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ φ)) : IsCont I (fun x => if x ∈ U then φ x else 0) := by
  refine ⟨HasCompactSupport.intro hU.compact fun x hx => by simp [hx], fun e => ?_⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨V, hV, hxV, hV'⟩ := (IsLocallyConstant.iff_exists_open _).1 (hφ e) x
    refine ⟨U ∩ V, hU.isOpen.inter hV, ⟨hx, hxV⟩, fun y hy => ?_⟩
    have := hV' y hy.2
    simp only [Function.comp_apply] at this ⊢
    rw [if_pos hy.1, if_pos hx]
    exact this
  · refine ⟨Uᶜ, hU.compact.isClosed.isOpen_compl, hx, fun y hy => ?_⟩
    simp only [Function.comp_apply]
    rw [if_neg hy, if_neg hx]

theorem isCont_ind [T2Space X] {I : Ideal B} {U : Set X} (hU : IsTest .univ U) (b : B) :
    IsCont I (fun x => if x ∈ U then b else 0) :=
  isCont_ite hU fun _ => IsLocallyConstant.const _

theorem decomp [T2Space X] {f : X → B} (hf : IsCc f) :
    ∃ T : Finset B, (∀ b ∈ T, IsTest .univ (f ⁻¹' {b})) ∧ ∀ x, f x = ∑ b ∈ T, if x ∈ f ⁻¹' {b} then b else 0 := by
  have hfin : (Set.range f).Finite := by
    have hC : IsCompact (tsupport f) := hf.compact
    have : CompactSpace (tsupport f) := isCompact_iff_compactSpace.1 hC
    have h1 : (Set.range (f ∘ (Subtype.val : tsupport f → X))).Finite :=
      (hf.smooth.comp_continuous continuous_subtype_val).range_finite
    refine (h1.union (Set.finite_singleton 0)).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ tsupport f
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr (image_eq_zero_of_notMem_tsupport hx)
  refine ⟨hfin.toFinset.erase 0, fun b hb => ?_, fun x => ?_⟩
  · have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    refine ⟨hf.compact.of_isClosed_subset (hf.smooth.isClosed_fiber b) fun x hx => subset_tsupport f ?_,
      hf.smooth.isOpen_fiber b, Set.subset_univ _⟩
    rw [Function.mem_support]
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [hx]
    exact hb0
  · simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq (hfin.toFinset.erase 0) (f x) (fun b => b)]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 ⟨x, rfl⟩⟩)

end General

section Eta
variable {p : ℕ} [Fact p.Prime] {K : PField p} {N : ℕ} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]

theorem eta_lc (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ℕ) :
    IsLocallyConstant (Ideal.Quotient.mk (E.𝕀 Λ ^ e) ∘
      fun g : GL (Fin N) K => algebraMap Λ (E.𝔸 Λ) ((η (S.π g.det))⁻¹ : Λˣ).val) := by
  obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη e
  have hle : (maximalIdeal Λ ^ e).map (algebraMap Λ (E.𝔸 Λ)) ≤ E.𝕀 Λ ^ e := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (Weak.max_le Λ E)) e
  have hG : IsLocallyConstant (fun x : G => Ideal.Quotient.mk (E.𝕀 Λ ^ e) (algebraMap Λ (E.𝔸 Λ) ((η x)⁻¹ : Λˣ).val)) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (U : Set G), (U.isOpen).preimage (continuous_const_mul _), by simp, fun y hy => ?_⟩
    have hy' : x⁻¹ * y ∈ U := hy
    have hv : x * y⁻¹ ∈ U := by
      have := U.inv_mem hy'
      simpa [mul_comm] using this
    have hm := hU _ hv
    rw [Ideal.Quotient.eq]
    have key : ((η y)⁻¹ : Λˣ).val - ((η x)⁻¹ : Λˣ).val = ((η x)⁻¹ : Λˣ).val * ((η (x * y⁻¹) : Λˣ).val - 1) := by
      rw [mul_sub, mul_one, map_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
        map_inv]
    rw [← map_sub, key]
    exact hle (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ hm))
  exact hG.comp_continuous (by fun_prop)

end Eta

section Meas
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K)
  (s : Bool) {N : ℕ} [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]
  [Algebra (Z2 p) Λ]

theorem twist_mu_sum (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {ι : Type} (T : Finset ι)
    (U : ι → Set (GL (Fin N) K)) (hU : ∀ k ∈ T, IsTest .univ (U k)) (b : ι → E.𝔸 Λ) (α : Pole p (F.Idx N)) :
    E.twist η hη (mu F s S Λ (fun x => ∑ k ∈ T, if x ∈ U k then b k else 0) α) =
      ∑ k ∈ T, E.twist η hη (b k) * E.twist η hη (mu F s S Λ (fun x => if x ∈ U k then (1 : E.𝔸 Λ) else 0) α) := by
  have d := (isMeas F s N S Λ).dist α
  unfold mu
  rw [adic_sum d (fun k hk => isCont_ind (hU k hk) (b k)), map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [adic_ite d (hU k hk), adic_ite d (hU k hk), map_mul, map_mul, map_one, mul_one, mul_comm]

theorem mu_eta_sum (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {ι : Type} (T : Finset ι)
    (U : ι → Set (GL (Fin N) K)) (hU : ∀ k ∈ T, IsTest .univ (U k)) (b : ι → E.𝔸 Λ) (α : Pole p (F.Idx N)) :
    mu F s S Λ (fun g => (η (S.π g.det))⁻¹.val • E.twist η hη (∑ k ∈ T, if g ∈ U k then b k else 0)) α =
      ∑ k ∈ T, E.twist η hη (b k) *
        mu F s S Λ (fun g => (η (S.π g.det))⁻¹.val • E.twist η hη (if g ∈ U k then (1 : E.𝔸 Λ) else 0)) α := by
  have d := (isMeas F s N S Λ).dist α
  have hk : ∀ k ∈ T, IsCont (E.𝕀 Λ)
      (fun g : GL (Fin N) K => (η (S.π g.det))⁻¹.val • E.twist η hη (if g ∈ U k then (1 : E.𝔸 Λ) else 0)) := by
    intro k hk
    have e : (fun g : GL (Fin N) K => (η (S.π g.det))⁻¹.val • E.twist η hη (if g ∈ U k then (1 : E.𝔸 Λ) else 0)) =
        fun g => if g ∈ U k then algebraMap Λ (E.𝔸 Λ) ((η (S.π g.det))⁻¹ : Λˣ).val else 0 := by
      funext g
      split_ifs <;> simp [Algebra.smul_def]
    rw [e]
    exact isCont_ite (hU k hk) (eta_lc S Λ η hη)
  have e : (fun g : GL (Fin N) K => (η (S.π g.det))⁻¹.val • E.twist η hη (∑ k ∈ T, if g ∈ U k then b k else 0)) =
      fun g => ∑ k ∈ T, E.twist η hη (b k) *
        ((η (S.π g.det))⁻¹.val • E.twist η hη (if g ∈ U k then (1 : E.𝔸 Λ) else 0)) := by
    funext g
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [Algebra.smul_def, mul_comm]
  unfold mu
  rw [e, adic_sum d (fun k hk' => isCont_const_mul (hk k hk') _)]
  refine Finset.sum_congr rfl fun k hk' => ?_
  rw [adic_const_mul d (hk k hk')]

end Meas

end ArtinAllFieldsProofs.IndicatorSumDecomposition
