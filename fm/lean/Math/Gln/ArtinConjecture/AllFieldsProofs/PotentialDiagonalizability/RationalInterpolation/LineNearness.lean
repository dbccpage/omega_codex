import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LinearInterpolationNearness
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem line_near {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (h : E ≤ E') {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] (S : Dom E' A) {lam : Sg E → Fin n → ℕ} {δ δ₁ δ₂ : Dat lam (inc h)}
    {δA : Dat lam (S.res h).o} (o1 : Over S.o δ δA) {κ m : ℕ}
    (n1 : ∀ i j, IsSmallInDeRham p _ κ m ((δ₁.γ.val - δ.γ.val) i j))
    (n2 : ∀ i j, IsSmallInDeRham p _ κ m ((δ₂.γ.val - δ.γ.val) i j)) (i j : Fin n) :
    IsSmallInDeRham p A κ m (((1 - S.sD) • δ₁.γ.val.map (xD S.o) + S.sD • δ₂.γ.val.map (xD S.o) - δA.γ.val) i j) := by
  obtain ⟨r, d, e⟩ := (n1 i j).map S.o
  obtain ⟨r', d', e'⟩ := (n2 i j).map S.o
  refine ⟨(1 - aR p A S.s) * r + aR p A S.s * r', (1 - S.sD) * d + S.sD * d', ?_⟩
  simp only [o1.2.2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_sub, map_add, map_mul, map_one, Dom.sD] at e e' ⊢
  linear_combination (1 - coeffAinfToBdRPlus p A (aR p A S.s)) * e + coeffAinfToBdRPlus p A (aR p A S.s) * e'
end ArtinAllFieldsProofs.LinearInterpolationNearness
