import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Averages
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Pointwise
open Function
namespace ArtinAllFields.Cx.FlagStrata
open Ch Sys Lc
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (map_cob cob_map)
variable {p g : ℕ} [Fact p.Prime] {R Δ I Q H A : Type} [CommRing R] [Group Δ] [MulAction Δ I] [AddCommGroup Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [T2Space Q] {e : Q →+ Fin g → ℚ_[p]} {τ : Δ → Q} [AddCommGroup A] [Module R A]

variable (R I τ) in
def fibre : Sys R Δ I (Unit × Q → R) := ⟨(· • ·), fun γ h z => h (z.1, z.2 - τ γ), fun _ => schwartzTensor Q ⊤, fun _ => vanish R R .univ⟩

theorem mem_top {φ : Unit × Q → R} : φ ∈ schwartzTensor Q (⊤ : Submodule R _) ↔ IsSch .univ fun q => φ ((), q) :=
  ⟨(isSch_section_of_mem_tests · ()), fun s => mem_schwartzTensor.2 ⟨s.comp (fun r _ => r) rfl, fun _ => trivial⟩⟩

theorem comp_top {φ : Unit × Q → R} (m : φ ∈ schwartzTensor Q (⊤ : Submodule R _)) (α : Q ≃ₜ Q) : (fun z => φ (z.1, α z.2)) ∈ schwartzTensor Q (⊤ : Submodule R _) :=
  mem_top.2 ((mem_top.1 m).precomp α.isClosedEmbedding)

variable (free : ∀ (γ : Δ) (i : I), γ • i = i → γ = 1) (de : IsDense p τ)
include free de

theorem valid_fibre : (fibre R I τ).Valid :=
  have : τ 1 = 0 := by simpa using de.mul 1 1
  ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [fibre, this], by simp [fibre, de.mul, sub_sub], fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl, fun _ _ _ m => comp_top m (.subRight _), fun _ _ _ m _ _ => mem_vanish.1 m _ trivial⟩

variable (nil : IsNilpotent (p : R))
include nil

theorem aff [IsMulCommutative Δ] : IsAffSys p (fibre R I τ) ⊤ .univ (id : Unit → Unit) fun γ _ => τ γ :=
  ⟨nil, valid_fibre free de, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, isTopologicalBasis_isClopen, fun _ _ _ _ => trivial,
    fun _ _ => ⟨.univ, isCompact_univ, by simp⟩, fun _ => continuous_const, fun _ => de⟩

variable (ad : IsAdic p e)
include ad

theorem scalar [IsMulCommutative Δ] [Algebra ℤ_[p] R] [Group H] [DistribMulAction H Q] [TopologicalSpace H] [IsTopologicalGroup H] [ContinuousSMul H Q]
    {χ : H →* ℤ_[p]} (ori : ∀ γ : H, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom Q γ) (χ γ)) (h : H) (b : Q) {π : I → I} {q : Δ → Δ}
    (hπ : ∀ γ i, π (γ • i) = q γ • π i) (hq : ∀ γ, τ (q γ) = h • τ γ) : ∃ T : Module.End R (fibre R I τ).Ch,
      (∀ s, ∀ φ ∈ (fibre R I τ).sub s, T (of _ s φ) = of _ (s.map π) fun z => φ (z.1, h⁻¹ • (z.2 - b))) ∧
      ∀ x, d x = 0 → ∃ y, d y = algebraMap _ R (χ h) • T x - x := by
  have v := valid_fibre (R := R) free de
  have m : (fibre R I τ).IsMap (fibre R I τ) q π fun φ z => φ (z.1, h⁻¹ • (z.2 - b)) :=
    ⟨hπ, fun _ _ => .of_comb fun _ _ _ _ _ => rfl, fun γ _ _ φ _ => by simp [fibre, hq, smul_sub, sub_right_comm],
      fun _ _ _ m => comp_top m ((Homeomorph.subRight b).trans (.smul h⁻¹)), fun _ _ _ _ m _ _ => mem_vanish.1 m _ trivial⟩
  refine ⟨_, fun s φ => m.map_of, fun x cx => ?_⟩
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty I
  · have : ∀ x : (fibre R I τ).Ch, x = 0 := Sys.Ch.ind (fun s _ _ => of_eq_zero (.inl (Subsingleton.elim ..))) (by simp +contextual)
    exact ⟨0, (this _).trans (this _).symm⟩
  obtain ⟨tr, ⟨co, cont, t, U, hU, st, one⟩, -⟩ := ad.exists_trace χ ori
  obtain ⟨w, w0, hw⟩ : ∃ w : I → Q, w o = 0 ∧ ∀ γ i, w (γ • i) = τ γ + w i :=
    let ⟨c, h⟩ := v.exists_coord
    ⟨fun i => τ (c i) - τ (c o), sub_self _, fun γ i => by rw [← add_sub_assoc, ← de.mul, ← h]; rfl⟩
  let fr (i : I) : Q × H := (w i, 1)
  let μ (s U) := algebraMap _ R (tr s U)
  have dist (s) : IsDist .univ (μ s) := fun U V a b c => by simp only [μ, co.dist s trivial U V a b c, map_add]
  have cl (s U) (t : IsTest .univ U) : cob (μ · U) s = 0 := by rw [← map_cob, co.closed s U trivial t, map_zero]
  have sym (b : Q) (h : H) (s U) (t : IsTest .univ U) :
      algebraMap _ R (χ h) * μ (List.map (fun v => (b + h • v.1, h * v.2)) s) ((b + h • ·) '' U) = μ s U :=
    (map_mul ..).symm.trans (congrArg (algebraMap _ R) (co.sym _ ⟨(b, h), rfl⟩ s U trivial t))
  have T := (aff free de nil).isTrace ad (fun _ s => μ (s.map fr)) (fun _ => ⟨⟨by ext; simp [μ, co.nil], fun _ _ => dist _,
    fun s U a t d => by simp only [μ, co.supp (s.map fr) U a t d, map_zero], by
      rintro _ ⟨γ, rfl⟩ s U - t
      simpa only [map_one, one_smul, one_mul, List.map_map, comp_def, fr, fibre, hw] using sym (τ γ) 1 (s.map fr) U t⟩,
    fun s l => by ext; simp [μ, co.deg, l], fun s U _ t => (cob_map ..).symm.trans (cl _ U t)⟩) (fun _ _ _ => .const _) fun _ => by
      have op : IsOpen (AddAction.stabilizer Q U : Set Q) := by
        obtain ⟨V, nh, le⟩ := compact_open_separated_add_left hU.compact hU.isOpen subset_rfl
        refine AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (Filter.inter_mem nh (neg_mem_nhds_zero _ nh)) fun x hx => ?_)
        exact Set.Subset.antisymm ((Set.vadd_set_subset_add hx.1).trans le) fun y hy => ⟨_, le (Set.add_mem_add (Set.mem_neg.1 hx.2) hy), add_neg_cancel_left x y⟩
      have k : Continuous fun t : Fin g → Q => kuhn (tr · U) fun T => (∑ i ∈ T, t i, 1) :=
        continuous_finset_sum _ fun σ _ => ((cont U hU).comp (by fun_prop)).zsmul _
      obtain ⟨t', st', u⟩ := (DenseRange.piMap fun _ : Fin g => de.dense).exists_mem_open
        ((isOpen_set_pi Set.finite_univ fun _ _ => op).inter (Units.isOpen.preimage k)) ⟨t, fun i _ => st i, by simp [one]⟩
      have l (l : List Δ) : w (l.prod • o) = (l.map τ).sum := by induction l with | nil => simp [w0] | cons a l ih => rw [List.prod_cons, mul_smul, hw, ih]; rfl
      refine ⟨o, t', U, hU, fun i => st' i trivial, ?_⟩
      simpa only [torus, kuhn, map_sum, map_zsmul, μ, List.map_ofFn, comp_def, fr, fibre, l, List.map_map, Finset.sum_map_toList, Pi.map_apply]
        using IsUnit.map (algebraMap _ R) u
  obtain ⟨C, hC⟩ : ∃ C : List (Q × H) → (Unit × Q → R) → R, ∀ s φ, C s φ = integ (μ s) fun q => φ ((), q) := ⟨_, fun _ _ => rfl⟩
  have inv (b : Q) (h : H) (s) {φ} (m : φ ∈ schwartzTensor Q (⊤ : Submodule R _)) :
      algebraMap _ R (χ h) * C (List.map (fun v => (b + h • v.1, h * v.2)) s) (fun z => φ (z.1, h⁻¹ • (z.2 - b))) = C s φ := by
    have z (s) : μ s ∅ = 0 := by simpa using dist s ∅ ∅ (by constructor <;> simp) (by constructor <;> simp)
    rw [hC, hC, ← integ_image (e := (b + h • ·)) fun x => ⟨h⁻¹ • (x - b), by simp⟩]
    simp only [add_sub_cancel_left, inv_smul_smul]
    rw [← smul_eq_mul (algebraMap _ R (χ h)), ← integ_mul_left (by simp only [Set.image_empty, z]) (mem_top.1 m)]
    exact integ_congr (mem_top.1 m) fun U t _ => sym b h s U t
  let fr' (i : I) : Q × H := (h⁻¹ • (w (π i) - b), h⁻¹)
  have θ : (fibre R I τ).IsCo fun s φ => ArtinSoluble.Z.K.prism fr fr' (C · φ) s := .of_comb v (fun _ => rfl) <| by
    rintro s - γ r x y _ ⟨hx, hy, z, -, z0, rfl⟩
    rw [show z = 0 from funext (z0 · trivial), add_zero]
    refine CapAux.prism_comb _ _ _ (fun v => (τ γ + v.1, v.2)) (by simp [fr, fibre, hw]) (by simp [fr', fibre, hπ, hw, hq, add_sub_assoc]) r
      (s.map fr ++ s.map fr') s (fun i m => ⟨List.mem_append_left _ (List.mem_map_of_mem m), List.mem_append_right _ (List.mem_map_of_mem m)⟩) fun t _ => ?_
    have := inv (τ γ) 1 t (add_mem (Submodule.smul_mem _ r hx) hy)
    simp only [map_one, one_mul, one_smul, inv_one] at this
    refine this.trans ?_
    rw [hC, hC, hC, ← integ_smul (dist t) (mem_top.1 hx), ← integ_add (dist t) ((mem_top.1 hx).const_smul r) (mem_top.1 hy)]; rfl
  let L := (vanish R R (.univ : Set Unit)).mkQ ∘ₗ LinearMap.pi fun _ => .id
  replace T : (fibre R I τ).IsTrace g (fun s φ => L (C (s.map fr) φ)) (.map (Submodule.mkQ _) ⊤) := by simp only [hC]; exact T
  refine T.inj _ (by simp [(m.isHom v v).comm, cx]) ?_
  have : desc _ (fun s φ => L (C (s.map fr) φ)) ∘ₗ (algebraMap _ R (χ h) • (fibre R I τ).map (fibre R I τ) π (fun φ z => φ (z.1, h⁻¹ • (z.2 - b))) - .id) =
      L ∘ₗ desc _ (fun s φ => ArtinSoluble.Z.K.prism fr fr' (C · φ) s) ∘ₗ (fibre R I τ).D := hom_ext fun s n φ k => by
    have z : ArtinSoluble.Z.K.prism fr fr' (cob (C · φ)) s = 0 := ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup R)) fun t _ _ => by
      simp only [hC, ← integ_cob (fun t _ => dist t) (mem_top.1 k)]; exact integ_eq_zero (mem_top.1 k) fun U u _ => cl t U u
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, D_apply]
    rw [θ.desc_d v k, m.map_of k, T.toIsCo.desc_of k, T.toIsCo.desc_of (m.sub s n φ k), ArtinSoluble.Z.K.cob_prism, z, ← map_smul, ← map_sub, ← inv b h (s.map fr') k]
    simp only [List.map_map, comp_def, fr, fr', smul_inv_smul, add_sub_cancel, mul_inv_cancel, sub_zero, smul_eq_mul]
  exact congr($this x).trans (by simp [cx])

open AffineBundleTrace in
theorem lift_bound {Λ : AddSubgroup Q} (tame : Λ ≤ e.ker) (cpt : IsCompact (Λ : Set Q)) {Φ : Sys R Δ I A} {j} (m : Φ.IsMap (fibre R I τ) id id j)
    (im : ∀ s, ∀ φ ∈ schwartzTensor Q (⊤ : Submodule R _), (∃ a ∈ Φ.sub s, j a = φ) ↔ ∀ y w, ∀ l ∈ Λ, φ (y, w + l) = φ (y, w)) {x y}
    (h : d y = Φ.map (fibre R I τ) id j x) : ∃ y, d (Φ.map (fibre R I τ) id j y) = Φ.map _ id j x := by
  have v := valid_fibre (R := R) free de
  choose! av mem inv z using fun (φ : Unit × Q → R) => exists_means (k := φ) (fun _ => Λ) ad nil (fun _ => tame) (fun _ => ⟨_, cpt, le_rfl⟩) (𝒮 := ⊤)
    fun f _ => Submodule.subset_span (by simp)
  have un {φ ψ : Unit × Q → R} (k : φ ∈ schwartzTensor Q (⊤ : Submodule R _)) (i : ∀ y w, ∀ l ∈ Λ, ψ (y, w + l) = ψ (y, w)) (h : φ - ψ ∈ meanZeros R R fun _ => Λ) : av φ = ψ :=
    funext fun x => sub_eq_zero.1 <| meanZero_eq ((mem_meanZeros _).1 (sub_sub_sub_cancel_left ψ (av φ) φ ▸ sub_mem h (z φ k)) x.1)
      (fun w l m => by simp only [Pi.sub_apply, i _ w l m, inv φ k _ w l m]) x.2
  have k : (fibre R I τ).IsMap (fibre R I τ) id id av := by
    refine ⟨fun _ _ => rfl, fun _ _ => .of_comb fun r a ha b hb => un (add_mem (Submodule.smul_mem _ r ha) hb)
      (fun y w l m => by simp [inv a ha y w l m, inv b hb y w l m]) ?_, fun γ s _ a ha => un (v.sub_act γ s a ha)
      (fun y w l m => by simp only [fibre, add_sub_right_comm, inv a ha y _ l m]) ?_, fun _ _ => mem, fun _ _ a ha z => ?_⟩
    · convert add_mem (Submodule.smul_mem _ r (z a ha)) (z b hb) using 1; module
    · exact (mem_meanZeros _).2 fun y => meanZero_map ((mem_meanZeros _).1 (z a ha) y) (.id R) (· - τ γ) fun l m => ⟨l, m, fun _ => add_sub_right_comm ..⟩
    · rwa [un (ψ := a) ha (fun _ _ _ _ => (z _ trivial).trans (z _ trivial).symm) (by simp)]
  obtain ⟨y', e⟩ : (fibre R I τ).map (fibre R I τ) id av y ∈ LinearMap.range (Φ.map _ id j) := by
    refine Sys.Ch.ind (fun s φ h => ?_) (fun _ _ a b => by rw [map_add]; exact add_mem a b) y
    obtain ⟨a, ha, e⟩ := (im s _ (mem φ h)).2 (inv φ h)
    exact ⟨of _ s a, by rw [m.map_of ha, k.map_of h, e]⟩
  use y'
  rw [e, (k.isHom v v).comm, h]
  refine Sys.Ch.ind' (by simp) (fun s n a ha => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
  have t := m.sub s n a ha
  rw [m.map_of ha, k.map_of t, un t ((im s _ t).1 ⟨a, ha, rfl⟩) (by simp), List.map_id]

end ArtinAllFields.Cx.FlagStrata
