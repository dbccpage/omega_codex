import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.PowerMultiplication

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessClosedCellLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_k1 → ExponentListShiftRules → PartitionOfUnityLeibnizRule → RestrictionOfDerivative → MultiplicationByCoordinatePower := by
  intro _ hlst hvE hrE 𝕜 _ n M A
  have key : ∀ A : ℕ, ∀ G ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) (sh1 M n (-(A : ℤ) • tau 𝕜)), (fun g => vv 0 g ^ A * G g) ∈ NormalisedPrincipalSeries (n := n + 1) M ∧
      ∀ x, JacquetFunctionals.res (fun g => vv 0 g ^ A * G g) x = JacquetFunctionals.res G x := by
    intro A
    induction A with
    | zero =>
      intro G hG
      have e : (fun g => vv 0 g ^ 0 * G g) = G := by funext g; simp
      rw [e]
      refine ⟨?_, fun _ => rfl⟩
      have hII : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) (sh1 M n (-((0 : ℕ) : ℤ) • tau 𝕜)) = NormalisedPrincipalSeries M := by
        obtain ⟨-, -, -, hD0, hE0, -, -⟩ := hlst n M 0 0 (-((0 : ℕ) : ℤ) • tau 𝕜) 0
        refine (hlst (n + 1) M 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact hE0 i h
        · subst h; rw [hD0]; simp
      rw [← hII]; exact hG
    | succ A ih =>
      intro G hG
      have h1 := ((hvE 𝕜 n G hG.1).2.2.2 _ hG 0).1
      have hl : sh1 (sh1 M n (-((A + 1 : ℕ) : ℤ) • tau 𝕜)) n (tau 𝕜) = sh1 M n (-(A : ℤ) • tau 𝕜) := by
        rw [(hlst n M 0 0 (-((A + 1 : ℕ) : ℤ) • tau 𝕜) (tau 𝕜)).2.2.2.2.2.1]
        congr 1
        push_cast
        module
      rw [hl] at h1
      obtain ⟨i1, i2⟩ := ih _ h1
      have e : (fun g => vv 0 g ^ (A + 1) * G g) = fun g => vv 0 g ^ A * (vv 0 g * G g) := by
        funext g; rw [pow_succ, mul_assoc]
      rw [e]
      exact ⟨i1, fun x => by rw [i2 x, (hrE 𝕜 n G x hG.1).1]⟩
  intro G hG
  obtain ⟨k1, k2⟩ := key A G hG
  exact ⟨k1, k2, fun hA g hg => by rw [hg, zero_pow hA.ne', zero_mul]⟩

end GeneralLinearForms.Proofs₂.UniquenessClosedCellLemma
