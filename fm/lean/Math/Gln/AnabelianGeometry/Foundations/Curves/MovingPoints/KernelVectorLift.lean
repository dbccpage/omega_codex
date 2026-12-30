import Mathlib

namespace PadicSections
namespace G

open Matrix

theorem OOpMvA_map {O k : Type} [CommRing O] [CommRing k] (φ : O →+* k) {m r : Type} [Fintype r]
    (A : Matrix m r O) (v : r → O) : (fun i => φ ((A *ᵥ v) i)) = (A.map φ) *ᵥ (fun q => φ (v q)) := by
  ext i; exact RingHom.map_mulVec φ A v i

theorem OOpMvA_cramer {O k : Type} [CommRing O] [Field k] (φ : O →+* k) (ψ : k →+* O)
    (hφψ : ∀ c, φ (ψ c) = c) (hunit : ∀ x, φ x ≠ 0 → IsUnit x)
    {m r : Type} [Fintype m] [DecidableEq m] [Fintype r] (M : Matrix m r O)
    (hsurj : Function.Surjective (fun s : r → k => (M.map φ) *ᵥ s))
    (c : r → k) (hc : (M.map φ) *ᵥ c = 0) :
    ∃ σ : r → O, M *ᵥ σ = 0 ∧ ∀ q, φ (σ q) = c q := by
  classical
  choose R hR using fun i : m => hsurj (Pi.single i 1)
  let Rm : Matrix r m k := Matrix.of fun q i => R i q
  have hMR : M.map φ * Rm = 1 := by
    ext i i'
    have h := congrFun (hR i') i
    simp only [mulVec, dotProduct] at h
    simp only [mul_apply, Rm, Matrix.of_apply]
    rw [h]
    simp [Pi.single_apply, one_apply]
  let R' : Matrix r m O := Rm.map ψ
  let W : Matrix m m O := M * R'
  have hW : W.map φ = 1 := by
    have : (M * R').map φ = M.map φ * R'.map φ := Matrix.map_mul
    simp only [W]; rw [this]
    have hR' : R'.map φ = Rm := by ext q i; simp [R', hφψ]
    rw [hR', hMR]
  have hdet : IsUnit W.det := by
    apply hunit
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hW, det_one]; exact one_ne_zero
  let c' : r → O := fun q => ψ (c q)
  refine ⟨c' - R' *ᵥ (W⁻¹ *ᵥ (M *ᵥ c')), ?_, ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    have : M * R' * W⁻¹ = 1 := mul_nonsing_inv W hdet
    rw [this, one_mulVec, sub_self]
  · intro q
    have h0 : (fun i => φ ((M *ᵥ c') i)) = 0 := by
      rw [OOpMvA_map]; simpa [c', hφψ] using hc
    have h1 : (fun i => φ ((W⁻¹ *ᵥ (M *ᵥ c')) i)) = 0 := by
      rw [OOpMvA_map, h0, mulVec_zero]
    have h2 : φ ((R' *ᵥ (W⁻¹ *ᵥ (M *ᵥ c'))) q) = 0 := by
      have := congrFun (OOpMvA_map φ R' (W⁻¹ *ᵥ (M *ᵥ c'))) q
      rw [this, h1, mulVec_zero]; rfl
    simp only [Pi.sub_apply, map_sub, h2, sub_zero, c', hφψ]

end G
end PadicSections
