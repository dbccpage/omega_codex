import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.ReferenceFunctionRows
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DistributionProduct

theorem prodMul_append_bound {N M : ℕ} [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ} {b : ℤ}
    (anti : StrictAnti (Fin.append w w')) (hb : ∀ i, 1 ≤ w' i + b) : ∀ i, 1 ≤ Fin.append w w' i + b := by
  have h0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  intro i
  induction i using Fin.addCases with
  | left j =>
    have hj := j.2
    have lt : Fin.append w w' (Fin.natAdd N (⟨0, h0⟩ : Fin M)) < Fin.append w w' (Fin.castAdd M j) :=
      anti (Fin.lt_def.2 (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
    simp only [Fin.append_left, Fin.append_right] at lt ⊢
    have := hb ⟨0, h0⟩
    omega
  | right j => simp only [Fin.append_right]; exact hb j

end ArtinAllFieldsProofs.DistributionProduct
