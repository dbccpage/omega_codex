import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
open AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eigenvalue_zero_or_one_of_isDiagonalisableZeroOne {h : ℕ} {T : Matrix (Fin h) (Fin h) ℂ_[p]} (hT : isDiagonalisableZeroOne p T)
    {y : Fin h → ℂ_[p]} {k : ℤ} (hy : T.mulVec y = (k : ℂ_[p]) • y) (hne : y ≠ 0) :
    k = 0 ∨ k = 1 := by
  obtain ⟨m, e, kk, hk, he, hsp⟩ := hT
  have h2 : ∀ z : Fin h → ℂ_[p], T.mulVec (T.mulVec z) = T.mulVec z := by
    intro z
    obtain ⟨s, rfl⟩ := hsp z
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, he]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hk l with h0 | h1
    · simp [h0]
    · simp [h1]
  have h3 := h2 y
  rw [hy, Matrix.mulVec_smul, hy, smul_smul] at h3
  have h4 : (((k * k - k : ℤ)) : ℂ_[p]) • y = 0 := by
    push_cast; rw [sub_smul, h3, sub_self]
  rcases smul_eq_zero.1 h4 with h5 | h5
  · have h6 : k * k - k = 0 := by exact_mod_cast h5
    have h7 : k * (k - 1) = 0 := by rw [mul_sub, mul_one]; exact h6
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact Or.inl h8
    · right; linarith
  · exact absurd h5 hne

def wordExtendByZero {R : ℕ} (j : ℕ) (u : W0 R 2 → ℂ_[p]) : W0 R j → ℂ_[p] := fun s =>
  if h : s.1.length ≤ 2 then u ⟨s.1, h⟩ else 0

theorem wordExtendByZero_tr {R j : ℕ} (hj : 2 ≤ j) (u : W0 R 2 → ℂ_[p]) :
    (fun w : W0 R 2 => wordExtendByZero p j u ⟨w.1, w.2.trans hj⟩) = u := by
  funext w
  exact dif_pos w.2

theorem wordExtendByZero_of {R j : ℕ} (u : W0 R 2 → ℂ_[p]) (s : W0 R j) (hs : s.1.length ≤ 2) :
    wordExtendByZero p j u s = u ⟨s.1, hs⟩ := dif_pos hs

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
