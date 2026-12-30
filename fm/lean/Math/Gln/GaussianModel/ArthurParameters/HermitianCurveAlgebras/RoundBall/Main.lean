import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Ball
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.Main

namespace ArthurParameters.Spectator.Round

theorem claim (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (e κ : ℕ) (h : 3 ≤ p ^ e) : Claim k p (p ^ e) κ := by
  obtain ⟨b, H⟩ := exists_model k p e κ h
  refine ⟨48 * (2 * b + 2 + p ^ e), fun n => ⟨5 ^ n, fun C ℜ R => ?_⟩⟩
  obtain ⟨B, ⟨X⟩⟩ := H _ C ℜ R
  have := Plane.finite_rees X.R
  have : IsMulCommutative ℜ.B := ⟨⟨R.comm⟩⟩
  exact ⟨⟨B.nonneg, fun j l => B.good j (le_trans (Nat.cast_le.2 (by omega)) l)⟩, X.hasBall le_rfl⟩

end ArthurParameters.Spectator.Round
