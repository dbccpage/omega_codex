import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MagnusCoordinates.LogarithmOneParameter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators

namespace AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Polynomial

theorem log_main : Log_Cut p := by
  intro H V _ _ _ _ _ _ ρ R b μ hB hμ f z hz ⟨e, hec, he1, H2, hH2o, _, hAt⟩
  classical
  obtain ⟨w0, hw0ne, hw0⟩ := exists_magnus_coordinate_ne_zero p hB hμ z hz
  have hex : ∃ m, ∃ w : List (Fin R), w ≠ [] ∧ w.length = m ∧ μ z w ≠ 0 := ⟨_, w0, hw0ne, rfl, hw0⟩
  obtain ⟨wd, hwdne, hwdlen, hwd⟩ := Nat.find_spec hex
  have hlow : ∀ w : List (Fin R), w ≠ [] → w.length < Nat.find hex → μ z w = 0 := fun w hw hlt => by
    by_contra h
    exact Nat.find_min hex hlt ⟨w, hw, rfl, h⟩
  refine ⟨Nat.find hex, by have := List.length_pos_of_ne_nil hwdne; omega, ?_⟩
  intro n Θ hdn ⟨H1, B, hH1o, hyp172, hact, _, hD⟩
  let ξ : W0 R n → ℂ_[p] := fun w => (magnusNewtonPoly p μ z w.1).coeff 1
  refine ⟨ξ, fun w hw => ?_, ⟨⟨wd, by omega⟩, hwdlen, ?_⟩, ?_⟩
  · show (magnusNewtonPoly p μ z w.1).coeff 1 = 0
    by_cases h : w.1 = []
    · rw [h, magnusNewtonPoly_nil_coeff_one p hμ]
    · rw [magnusCoord_Q_short p hμ z _ hlow w.1 h hw.le, hlow w.1 h hw]
      exact map_zero _
  · show (magnusNewtonPoly p μ z wd).coeff 1 ≠ 0
    rw [magnusCoord_Q_short p hμ z _ hlow wd hwdne hwdlen.le]
    intro h
    exact hwd (AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence.padicIntToComplexPadic_injective₂ p (by rw [h]; simp))
  · have h := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂.log_eig p H1 (H1 ⊓ H2) B Θ hD (hH1o.inter hH2o) inf_le_left ξ
      (fun σ j => smul_magnusNewtonPoly_coeff p μ z j.1 σ 1) 1 ?_
    · simpa using h
    intro σ hσ
    have hσH : σ ∈ H := hyp172 hσ.1
    have hz1 := hAt ⟨σ, hσH⟩ hσ.2
    have hc : Continuous (ρ ⟨σ, hσH⟩) := hB.2.2.2.2.comp (Continuous.prodMk_right (⟨σ, hσH⟩ : H))
    have hloc := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_loc_ext p (ρ ⟨σ, hσH⟩) hc e hec (inertiaCyclotomicCharVal p σ) (f ⟨σ, hσH⟩)⁻¹
      (by rw [he1, ← hz1]; group)
    have hconj : ∀ c : ℤ_[p], f ⟨σ, hσH⟩ * ρ ⟨σ, hσH⟩ (e (Multiplicative.ofAdd c)) * (f ⟨σ, hσH⟩)⁻¹ =
        e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * c)) := fun c => by
      rw [hloc c]; group
    funext w
    have hP : (∑ w' : W0 R n, C (padicIntToComplexPadic p (B σ w w')) * magnusNewtonPoly p μ z w'.1) =
        (magnusNewtonPoly p μ z w.1).comp (C (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) * X) := by
      refine polynomial_ext_of_eval_natCast p _ _ fun N => ?_
      have hN : (N : ℂ_[p]) = padicIntToComplexPadic p (N : ℤ_[p]) := (map_natCast _ N).symm
      have h1 := hact ⟨σ, hσH⟩ hσ.1 (e (Multiplicative.ofAdd (N : ℤ_[p]))) w
      rw [hconj] at h1
      rw [eval_comp, eval_mul, eval_C, eval_X, hN,
        show padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) * padicIntToComplexPadic p (N : ℤ_[p]) = padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ * N)
          from (map_mul _ _ _).symm, ← he1, magnusNewtonPoly_eval_oneParameter p hμ e hec, h1, eval_finsetSum]
      simp only [eval_mul, eval_C, magnusNewtonPoly_eval_oneParameter p hμ e hec]
      simp only [padicIntToComplexPadic, map_sum, map_mul]
    have h2 := congrArg (fun P => P.coeff 1) hP
    simp only [finsetSum_coeff, coeff_C_mul, comp_C_mul_X_coeff] at h2
    rw [app_eq, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact h2

end
end AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
