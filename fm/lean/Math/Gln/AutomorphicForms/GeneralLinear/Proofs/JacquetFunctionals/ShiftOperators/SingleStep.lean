import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShiftOperatorSingleStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma res_lin (a : ℂ) (f f' : GL (Fin (n + 1)) 𝕜 → ℂ) (x : Fin n → 𝕜) : JacquetFunctionals.res (a • f + f') x = a • JacquetFunctionals.res f x + JacquetFunctionals.res f' x := by
  funext h
  simp only [JacquetFunctionals.res, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem main : InducedSpaceStability → ExponentListShiftRules → St_ext → PartitionOfUnityLeibnizRule → FirstRowIntegralConvergence → RestrictionOfDerivative → FirstRowIntegralWhittakerType → WhittakerTypeLieAction → St_step := by
  intro hk1d hlst hext hvE hJc hrE hJp htypL 𝕜 _ _ _ μ n c ι _ w k p M l hSD hS hC hT hD hD' F hF
  have lin : ∀ M' : List CharacterEntry, Ctk (NormalisedPrincipalSeries (n := n) M') l → HasRestrictionDecay l (NormalisedPrincipalSeries (n := n + 1) M') (DegreeMulRankAddOne 𝕜 n) →
      ∃ J : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ, ∀ f ∈ NormalisedPrincipalSeries (n := n + 1) M', J f = FirstRowIntegral μ c l f := by
    intro M' h1 h2
    obtain ⟨hi, -⟩ := hJc 𝕜 μ n c M' l hSD h1 h2
    refine hext _ (NormalisedPrincipalSeries M') (FirstRowIntegral μ c l) fun f hf f' hf' a => ⟨(hk1d 𝕜 (n + 1) M' f f' hf hf').1 a, ?_⟩
    unfold FirstRowIntegral
    have e : ∀ x : Fin n → 𝕜, l (JacquetFunctionals.res (a • f + f') x) * ek (-(c * sup 0 (ur x))) = a * (l (JacquetFunctionals.res f x) * ek (-(c * sup 0 (ur x)))) + l (JacquetFunctionals.res f' x) * ek (-(c * sup 0 (ur x))) := by
      intro x
      rw [res_lin, map_add, map_smul, smul_eq_mul]; ring
    simp only [e]
    rw [integral_add ((hi f hf).const_mul a) (hi f' hf'), integral_const_mul]
  obtain ⟨-, -, -, hD1, hE1, hF1, hG1⟩ := hlst n M 0 0 (-tau 𝕜) (tau 𝕜)
  have hIIn : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (sh1 M n (-tau 𝕜)) = NormalisedPrincipalSeries M := hG1 𝕜 _ hE1
  have hII1 : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) (sh1 (sh1 M n (-tau 𝕜)) n (tau 𝕜)) = NormalisedPrincipalSeries M := by
    rw [hF1]
    obtain ⟨-, -, -, hD0, hE0, -, -⟩ := hlst n M 0 0 (-tau 𝕜 + tau 𝕜) 0
    refine (hlst (n + 1) M 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact hE0 i h
    · subst h; rw [hD0]; simp
  obtain ⟨J, hJ⟩ := lin M hC hD
  obtain ⟨J', hJ'⟩ := lin (sh1 M n (-tau 𝕜)) (by rw [hIIn]; exact hC) hD'
  have hCJ : Ctk (NormalisedPrincipalSeries (n := n + 1) M) J := by
    obtain ⟨-, N, C, hb⟩ := hJc 𝕜 μ n c M l hSD hC hD
    exact ⟨N, C, fun f hf B hB => by rw [hJ f hf]; exact hb f hf B hB⟩
  have hb := (htypL 𝕜 (n + 1) c M J hCJ).2 (hJp 𝕜 μ n c M l hSD hC hT hD J hJ)
  have ha : ∀ G ∈ NormalisedPrincipalSeries (n := n + 1) (sh1 M n (-tau 𝕜)), J (fun g => vv 0 g * G g) = J' G := by
    intro G hG
    have hmem : (fun g => vv 0 g * G g) ∈ NormalisedPrincipalSeries (n := n + 1) M := by
      rw [← hII1]
      exact ((hvE 𝕜 n G hG.1).2.2.2 _ hG 0).1
    rw [hJ _ hmem, hJ' G hG]
    unfold FirstRowIntegral
    simp only [(hrE 𝕜 n G _ hG.1).1]
  obtain ⟨hm, he⟩ := hS M J J' ha hb F hF
  rw [← hJ F hF, he, hJ' _ hm]

end GeneralLinearForms.Proofs₂.ShiftOperatorSingleStep
