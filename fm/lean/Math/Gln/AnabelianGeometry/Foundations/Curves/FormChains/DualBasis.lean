import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.InverseMatrixDualMembership

theorem map_inv_eq {R S : Type} [Field R] [Field S] (φ : R →+* S) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (hM : M.det ≠ 0) : (M.map φ)⁻¹ = M⁻¹.map φ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.map_one _ φ.map_zero φ.map_one]

theorem dual_mem {A Ω : Type} [Field A] [Field Ω] [Algebra Ω A] (U : Submodule Ω A) {r : ℕ}
    (ev : Fin r → A → Ω) (f : Fin r → A) (hf : ∀ b, f b ∈ U) (hli : LinearIndependent Ω f)
    (hexp : ∀ u ∈ U, u = ∑ b, ev b u • f b)
    (F' : Subfield A) (hspan : U = Submodule.span Ω ((U : Set A) ∩ (F' : Set A)))
    (hval : ∀ w ∈ U, w ∈ F' → ∀ a, algebraMap Ω A (ev a w) ∈ F') : ∀ b, f b ∈ F' := by
  set t : Set A := (U : Set A) ∩ (F' : Set A)
  obtain ⟨s, hst, hsspan, hsli⟩ := exists_linearIndependent Ω t
  have hUf : U = Submodule.span Ω (Set.range f) := by
    apply le_antisymm
    · intro u hu
      rw [hexp u hu]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    · exact Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact hf b)
  have hsU : Submodule.span Ω s = U := by rw [hsspan, ← hspan]
  have hfin : Finite s := hsli.finite_of_le_span_finite _ (Set.range f) (by
    rintro _ ⟨x, rfl⟩
    rw [← hUf]
    exact (hst x.2).1)
  haveI : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = r := by
    have h2 := finrank_span_eq_card hsli
    rw [Subtype.range_coe, hsU, hUf, finrank_span_eq_card hli, Fintype.card_fin] at h2
    convert h2.symm
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let B : Fin r → A := fun c => (e c : A)
  have hBU : ∀ c, B c ∈ U := fun c => (hst (e c).2).1
  have hBF : ∀ c, B c ∈ F' := fun c => (hst (e c).2).2
  have hBli : LinearIndependent Ω B := hsli.comp e e.injective
  let M : Matrix (Fin r) (Fin r) Ω := Matrix.of fun a c => ev a (B c)
  have hB : ∀ c, B c = ∑ a, M a c • f a := fun c => hexp _ (hBU c)
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv0
    have : ∑ c, v c • B c = 0 := by
      simp_rw [hB, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_smul]
      have := congrFun hv a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [show ∑ c, v c * M a c = ∑ c, M a c * v c from Finset.sum_congr rfl fun _ _ => mul_comm _ _, this,
        zero_smul]
    funext c
    exact (Fintype.linearIndependent_iff.1 hBli) v this c
  have hfb : ∀ b, f b = ∑ c, M⁻¹ c b • B c := by
    intro b
    simp_rw [hB, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
    have : ∀ a, ∑ c, M⁻¹ c b * M a c = (1 : Matrix (Fin r) (Fin r) Ω) a b := by
      intro a
      rw [← hMM, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp_rw [← Finset.sum_smul, this, Matrix.one_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp
  let M' : Matrix (Fin r) (Fin r) F' := Matrix.of fun a c => ⟨algebraMap Ω A (M a c), hval _ (hBU c) (hBF c) a⟩
  have hM'map : M'.map F'.subtype = M.map (algebraMap Ω A) := by
    ext a c
    rfl
  have hdet' : M'.det ≠ 0 := by
    intro h0
    have e1 : F'.subtype M'.det = (M'.map F'.subtype).det := RingHom.map_det _ _
    have e2 : algebraMap Ω A M.det = (M.map (algebraMap Ω A)).det := RingHom.map_det _ _
    rw [h0, map_zero, hM'map, ← e2] at e1
    exact hdet ((algebraMap Ω A).injective (by rw [← e1, map_zero]))
  have hinv : ∀ c b, algebraMap Ω A (M⁻¹ c b) ∈ F' := by
    intro c b
    have h1 : M⁻¹.map (algebraMap Ω A) = (M'⁻¹).map F'.subtype := by
      rw [← map_inv_eq _ M hdet, ← hM'map, map_inv_eq _ M' hdet']
    have h2 := congrFun (congrFun h1 c) b
    simp only [Matrix.map_apply] at h2
    rw [h2]
    exact (M'⁻¹ c b).2
  intro b
  rw [hfb b]
  refine F'.sum_mem fun c _ => ?_
  rw [Algebra.smul_def]
  exact F'.mul_mem (hinv c b) (hBF c)

end PadicSections.G.InverseMatrixDualMembership
