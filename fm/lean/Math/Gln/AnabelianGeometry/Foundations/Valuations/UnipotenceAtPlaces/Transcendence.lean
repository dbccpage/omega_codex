import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.SpanReduction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ReductionKernel

open FrobeniusLevelData Polynomial

variable {X : FrobeniusLevelData}

theorem red_W (hX : X.IsFrobeniusLevelData) (c : X.Wk) :
    X.red (algebraMap X.Wk X.A c) = algebraMap X.k X.K (IsLocalRing.residue X.Wk c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h c

theorem ker_red (hX : X.IsFrobeniusLevelData) : RingHom.ker X.red = X.pA := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h

theorem red_eq_zero (hX : X.IsFrobeniusLevelData) {a : X.A} : X.red a = 0 ↔ a ∈ X.pA := by
  rw [← ker_red hX, RingHom.mem_ker]

theorem findim (hX : X.IsFrobeniusLevelData) : FiniteDimensional X.K0 X.K := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h

theorem isFunField_residue_field (hX : X.IsFrobeniusLevelData) : B.IsFunField X.k X.K := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h

theorem red_aeval (hX : X.IsFrobeniusLevelData) (P : Polynomial X.Wk) :
    X.red (aeval X.Dt.y P) = aeval (X.red X.Dt.y) (P.map (IsLocalRing.residue X.Wk)) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow, red_W hX, Polynomial.map_monomial, aeval_monomial]

theorem y_transc (hX : X.IsFrobeniusLevelData) : Transcendental X.k (X.red X.Dt.y) := by
  intro halg
  obtain ⟨-, ⟨x, hx, -⟩, -⟩ := isFunField_residue_field hX
  apply hx
  have hint : IsIntegral X.k (X.red X.Dt.y) := halg.isIntegral
  have : FiniteDimensional X.k X.K0 := IntermediateField.adjoin.finiteDimensional hint
  have := findim hX
  have : FiniteDimensional X.k X.K := Module.Finite.trans X.K0 X.K
  exact (Algebra.IsAlgebraic.of_finite X.k X.K).isAlgebraic x

theorem d_ne (hX : X.IsFrobeniusLevelData) : X.red (X.EvalAtCoordinate X.D0) ≠ 0 := by
  intro h
  rw [FrobeniusIterateAeval.Dy_eq_aeval, red_aeval hX] at h
  apply y_transc hX
  refine ⟨X.D0.map (IsLocalRing.residue X.Wk), ?_, h⟩
  exact ((MonicDenominatorReduction.D0_monic hX).map _).ne_zero

end ReductionKernel
end Hzk
end G
end PadicSections
