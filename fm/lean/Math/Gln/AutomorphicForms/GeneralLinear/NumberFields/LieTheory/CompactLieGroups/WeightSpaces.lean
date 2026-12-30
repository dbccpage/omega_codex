import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

open Matrix Function Complex Module
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.Unique.CompactLieGroupWeights
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (A : RealCoordinateSpace₂ r → End ℂ V)
def ws (μ : RealWeightSpace r) : Submodule ℂ V := ⨅ Z, (A Z).eigenspace (μ Z : ℂ)
theorem mem_ws_iff_apply_eq_smul {μ : RealWeightSpace r} {x : V} : x ∈ ws A μ ↔ ∀ Z, A Z x = (μ Z : ℂ) • x := by simp [ws, Submodule.mem_iInf]
theorem wt_eq {μ ν : RealWeightSpace r} {x : V} (h : x ∈ ws A μ) (h' : x ∈ ws A ν) (n : x ≠ 0) : μ = ν := by
  refine LinearMap.ext fun Z => ?_
  have := ((mem_ws_iff_apply_eq_smul A).1 h Z).symm.trans ((mem_ws_iff_apply_eq_smul A).1 h' Z)
  exact_mod_cast smul_left_injective ℂ n this
theorem iSupIndep_ws_of_commute (c : ∀ Z Z', Commute (A Z) (A Z')) : iSupIndep (ws A) := by
  have := (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (c j i) φ).comp
    (f := fun (μ : RealWeightSpace r) Z => (μ Z : ℂ)) fun μ ν e => LinearMap.ext fun Z => ofReal_injective (congrFun e Z)
  exact this.mono fun μ => iInf_mono fun Z => End.eigenspace_le_maxGenEigenspace
theorem extract (c : ∀ Z Z', Commute (A Z) (A Z')) {S : Set V} (hS : ∀ s ∈ S, ∃ ν, s ∈ ws A ν) {μ x} (h : x ∈ ws A μ) (m : x ∈ Submodule.span ℂ S) :
    x ∈ Submodule.span ℂ {s ∈ S | s ∈ ws A μ} := by
  have : Submodule.span ℂ S ≤ Submodule.span ℂ {s ∈ S | s ∈ ws A μ} ⊔ ⨆ ν, ⨆ (_ : ν ≠ μ), ws A ν := by
    refine Submodule.span_le.2 fun s hs => ?_
    obtain ⟨ν, k⟩ := hS s hs
    by_cases e : ν = μ
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨hs, e ▸ k⟩)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem e k))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (this m)
  have y' : y ∈ ws A μ := (Submodule.span_le.2 fun s hs => hs.2) hy
  have : z = 0 := Submodule.disjoint_def.1 (iSupIndep_ws_of_commute A c μ) z ((Submodule.add_mem_iff_right _ y').1 h) hz
  rwa [this, add_zero]
theorem extract' (c : ∀ Z Z', Commute (A Z) (A Z')) {S : Set V} (hS : ∀ s ∈ S, ∃ ν, s ∈ ws A ν) {μ x} (h : x ∈ ws A μ) (m : x ∈ Submodule.span ℂ S)
    (n : x ≠ 0) : ∃ s ∈ S, s ≠ 0 ∧ s ∈ ws A μ := by
  by_contra! k
  exact n ((Submodule.span_le (p := ⊥)).2 (fun s hs => by_contra fun e => k s hs.1 e hs.2) (extract A c hS h m))
end

theorem exists_orthonormalBasis_weightVectors {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (A : RealCoordinateSpace₂ r → End ℂ E)
    (ad : ∀ Z Z', A (Z + Z') = A Z + A Z') (sm : ∀ (t : ℝ) Z, A (t • Z) = (t : ℂ) • A Z) (s : ∀ Z, (A Z).IsSymmetric) (c : ∀ Z Z', Commute (A Z) (A Z')) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (a : Fin (finrank ℂ E) → RealWeightSpace r), ∀ i, b i ∈ ws A (a i) := by
  have h := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute s fun Z Z' _ => c Z Z'
  have o := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces s
  have := h.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have h' := DirectSum.isInternal_ne_bot_iff.2 h
  have o' := o.comp (f := fun x : {α : RealCoordinateSpace₂ r → ℂ // (⨅ j, End.eigenspace (A j) (α j)) ≠ ⊥} => x.1) Subtype.val_injective
  let b := h'.subordinateOrthonormalBasis rfl o'
  refine ⟨b, fun i => ⟨⟨fun Z => (inner ℂ (b i) (A Z (b i))).re, fun Z Z' => by simp [ad]⟩, fun t Z => by simp [sm]⟩, fun i => (mem_ws_iff_apply_eq_smul A).2 fun Z => ?_⟩
  have k : A Z (b i) = _ := End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (h'.subordinateOrthonormalBasis_subordinate rfl i o') Z)
  have e : ((inner ℂ (b i) (A Z (b i))).re : ℂ) = inner ℂ (b i) (A Z (b i)) := by
    apply conj_eq_iff_re.1; rw [inner_conj_symm, s Z]
  show _ = (((inner ℂ (b i) (A Z (b i))).re : ℝ) : ℂ) • _
  rw [e, k, inner_smul_right, b.inner_eq_one, mul_one]

theorem diag {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (C : InnerProductSpace.Core ℂ V) (A : RealCoordinateSpace₂ r → End ℂ V)
    (ad : ∀ Z Z', A (Z + Z') = A Z + A Z') (sm : ∀ (t : ℝ) Z, A (t • Z) = (t : ℂ) • A Z) (s : ∀ Z x y, C.inner (A Z x) y = C.inner x (A Z y))
    (c : ∀ Z Z', Commute (A Z) (A Z')) {D N : Submodule ℂ V} (le : D ≤ N) (hD : ∀ Z, ∀ x ∈ D, A Z x ∈ D) (hN : ∀ Z, ∀ x ∈ N, A Z x ∈ N) :
    ∃ (l : ℕ) (e : Fin l → V) (a : Fin l → RealWeightSpace r), (∀ i, e i ∈ N ∧ e i ∈ ws A (a i) ∧ ∀ y ∈ D, C.inner y (e i) = 0) ∧
      (∀ i k, C.inner (e i) (e k) = if i = k then 1 else 0) ∧ N ≤ D ⊔ Submodule.span ℂ (Set.range e) := by
  let := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore C.toCore
  have hW : ∀ Z, ∀ x ∈ Dᗮ ⊓ N, A Z x ∈ Dᗮ ⊓ N := fun Z x h => ⟨fun y m => (s Z y x).symm.trans (h.1 _ (hD Z y m)), hN Z x h.2⟩
  obtain ⟨b, a, k⟩ := exists_orthonormalBasis_weightVectors (fun Z => (A Z).restrict (hW Z)) (fun Z Z' => LinearMap.ext fun x => Subtype.ext (by simp [ad]))
    (fun t Z => LinearMap.ext fun x => Subtype.ext (by simp [sm])) (fun Z x y => s Z x y) fun Z Z' => LinearMap.restrict_commute (c Z Z') _ _
  refine ⟨_, fun i => b i, a, fun i => ⟨(b i).2.2, (mem_ws_iff_apply_eq_smul A).2 fun Z => congrArg Subtype.val ((mem_ws_iff_apply_eq_smul _).1 (k i) Z), (b i).2.1⟩,
    fun i k => orthonormal_iff_ite.1 b.orthonormal i k, ?_⟩
  refine (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection le).ge.trans (sup_le_sup_left (fun x m => ?_) _)
  have := Submodule.mem_map_of_mem (f := (Dᗮ ⊓ N).subtype) (b.toBasis.mem_span ⟨x, m⟩)
  rwa [Submodule.map_span, ← Set.range_comp] at this

abbrev vectorInnerCore (d : ℕ) : InnerProductSpace.Core ℂ (Fin d → ℂ) where
  inner x y := star x ⬝ᵥ y
  conj_inner_symm x y := by rw [star_dotProduct]; simp
  re_inner_nonneg x := (RCLike.nonneg_iff.1 (dotProduct_star_self_nonneg x)).1
  add_left x y z := by simp [add_dotProduct]
  smul_left x y t := by simp [star_smul]
  definite x h := dotProduct_star_self_eq_zero.1 h
abbrev matrixTraceInnerCore (d : ℕ) : InnerProductSpace.Core ℂ (Mat d) where
  inner x y := (y * xᴴ).trace
  conj_inner_symm x y := by rw [starRingEnd_apply, ← trace_conjTranspose]; simp
  re_inner_nonneg x := (RCLike.nonneg_iff.1 (posSemidef_self_mul_conjTranspose x).trace_nonneg).1
  add_left x y z := by simp [mul_add]
  smul_left x y t := by simp
  definite x h := trace_mul_conjTranspose_self_eq_zero_iff.1 h

theorem dot_adj {d d' : ℕ} (M : Matrix (Fin d) (Fin d') ℂ) (x y) : star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Mᴴ *ᵥ y := by rw [star_mulVec, dotProduct_mulVec]

section
variable {d r : ℕ} {T : RealCoordinateSpace₂ r → Mat d}
theorem sp_eq (μ : RealWeightSpace r) : sp T μ = ws (fun Z => toLin' (T Z)) μ := rfl
theorem mem_weightSpace_iff_forall {μ : RealWeightSpace r} {v} : v ∈ sp T μ ↔ ∀ Z, T Z *ᵥ v = (μ Z : ℂ) • v := mem_ws_iff_apply_eq_smul _
theorem comm_lin (h : Toral T) (Z Z') : Commute (toLin' (T Z) : End ℂ _) (toLin' (T Z')) := by
  show _ ∘ₗ _ = _ ∘ₗ _
  rw [← toLin'_mul, ← toLin'_mul, ((h.2 Z).2 Z').eq]
theorem exists_orthonormal_weightVectors_complement (h : Toral T) {D N : Submodule ℂ (Fin d → ℂ)} (le : D ≤ N) (hD : ∀ Z, ∀ x ∈ D, T Z *ᵥ x ∈ D) (hN : ∀ Z, ∀ x ∈ N, T Z *ᵥ x ∈ N) :
    ∃ (l : ℕ) (e : Fin l → Fin d → ℂ) (a : Fin l → RealWeightSpace r), (∀ i, e i ∈ N ∧ e i ∈ sp T (a i) ∧ ∀ y ∈ D, star y ⬝ᵥ e i = 0) ∧
      (∀ i k, star (e i) ⬝ᵥ e k = if i = k then 1 else 0) ∧ N ≤ D ⊔ Submodule.span ℂ (Set.range e) :=
  diag (vectorInnerCore d) (fun Z => toLin' (T Z)) (fun Z Z' => by simp only [h.1.map_add, map_add])
    (fun t Z => by rw [h.1.map_smul, ← map_smul]; rfl) (fun Z x y => (dot_adj (T Z) x y).trans (by rw [(h.2 Z).1.eq]; rfl)) (comm_lin h) le hD hN

variable (T) in
abbrev adT (Z : RealCoordinateSpace₂ r) : End ℂ (Mat d) := LieAlgebra.ad ℂ (Mat d) (T Z)
theorem hasWt_iff {c : RealWeightSpace r} {x} : HasWt T c x ↔ x ∈ ws (adT T) c := (mem_ws_iff_apply_eq_smul (adT T)).symm
theorem comm_ad (h : Toral T) (Z Z') : Commute (adT T Z) (adT T Z') := LieAlgebra.commute_ad_of_commute ((h.2 Z).2 Z')
theorem exists_orthonormal_weightMatrices_complement (h : Toral T) {D N : Submodule ℂ (Mat d)} (le : D ≤ N) (hD : ∀ Z, ∀ x ∈ D, ⁅T Z, x⁆ ∈ D) (hN : ∀ Z, ∀ x ∈ N, ⁅T Z, x⁆ ∈ N) :
    ∃ (l : ℕ) (e : Fin l → Mat d) (a : Fin l → RealWeightSpace r), (∀ i, e i ∈ N ∧ e i ∈ ws (adT T) (a i) ∧ ∀ y ∈ D, (e i * yᴴ).trace = 0) ∧
      (∀ i k, (e k * (e i)ᴴ).trace = if i = k then 1 else 0) ∧ N ≤ D ⊔ Submodule.span ℂ (Set.range e) :=
  diag (matrixTraceInnerCore d) (adT T) (fun Z Z' => by simp only [adT, h.1.map_add, map_add])
    (fun t Z => by rw [adT, h.1.map_smul, ← map_smul]; rfl) (fun Z x y => by
      show (y * (T Z * x - x * T Z)ᴴ).trace = ((T Z * y - y * T Z) * xᴴ).trace
      simp only [conjTranspose_sub, conjTranspose_mul, (h.2 Z).1.eq, mul_sub, sub_mul, trace_sub, mul_assoc]
      rw [trace_mul_comm (T Z), mul_assoc]) (comm_ad h) le hD hN
end

end GeneralLinearForms.Unique.CompactLieGroupWeights
