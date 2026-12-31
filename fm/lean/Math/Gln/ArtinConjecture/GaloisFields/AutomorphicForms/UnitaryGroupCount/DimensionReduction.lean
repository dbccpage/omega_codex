import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicComplexCount
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

theorem divisionCount_of_dim_core (hD : ConstituentContribution) (hC : Core) : DCount := by
  unfold DCount ForallHyperspecialFrames
  unfold Core ForallHyperspecialFrames at hC
  unfold ConstituentContribution ForallHyperspecialFrames at hD
  intro k _ _ B _ _ _ _ _ N C S A F l hU hO h1 hDat hHyp p b κ f _ ι w₀ w₁ π₀ σ₀ hN hκ ha hp h0 h0' hq h1' h01 h01'
    htor hcst hsph
  obtain ⟨d, Λ, h₁, hΛ, hmain⟩ := hC k B N C S A F l hU hO h1 hDat hHyp p b κ f ι w₀ w₁ π₀ σ₀ hN hκ ha hp h0 h0' hq
    h1' h01 h01' htor hcst hsph
  obtain ⟨c, hc⟩ := hD k B N C S A F l hU hO h1 hDat hHyp d Λ σ₀ hΛ
  refine ⟨c, fun m m' θ hm hmm' hθ hθ' => ?_⟩
  obtain ⟨r, π, σ, hind, hy, hle⟩ := hmain m m' θ hm hmm' hθ hθ'
  have hsp : conjPlace k w₁ ≠ w₁ := (hp w₁ h1').1
  have hb : ∀ y, Module.finrank ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (π y))) ≤ c * mlt m θ (σ y w₁) :=
    fun y => (hc w₁ h₁ m θ (π y) (σ y) hsp (hy y).1 (hy y).2.1).2
  let T := {y : Fin r // mlt m θ (σ y w₁) ≠ 0}
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨Fintype.card T, fun i => π (e.symm i).1, fun i => σ (e.symm i).1, ?_, ?_, ?_⟩
  · have hinj : Function.Injective fun i : Fin (Fintype.card T) => ((e.symm i : T) : Fin r) :=
      fun i j h => e.symm.injective (Subtype.ext h)
    exact hind.comp hinj
  · intro i
    obtain ⟨h1, h2, h3, h4⟩ := hy (e.symm i).1
    exact ⟨h1, (e.symm i).2, h2, h3, h4⟩
  · have hs1 : ∑ i : Fin (Fintype.card T), mlt m θ (σ (e.symm i).1 w₁) = ∑ t : T, mlt m θ (σ t.1 w₁) :=
      Equiv.sum_comp e.symm (fun t : T => mlt m θ (σ t.1 w₁))
    have hs2 : ∑ t : T, mlt m θ (σ t.1 w₁) = ∑ y, mlt m θ (σ y w₁) := by
      have h0 : ∑ i : {y : Fin r // ¬ mlt m θ (σ y w₁) ≠ 0}, mlt m θ (σ i.1 w₁) = 0 :=
        Finset.sum_eq_zero fun i _ => not_not.mp i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (fun y => mlt m θ (σ y w₁) ≠ 0), h0, add_zero]
    calc (PrincipalCongruenceSubgroup₆ w₁ N m).relIndex (PrincipalCongruenceSubgroup₆ w₁ N 1) ≤ ∑ y, Module.finrank ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (π y))) := hle
      _ ≤ ∑ y, c * mlt m θ (σ y w₁) := Finset.sum_le_sum fun y _ => hb y
      _ = c * ∑ i : Fin (Fintype.card T), mlt m θ (σ (e.symm i).1 w₁) := by rw [← Finset.mul_sum, hs1, hs2]

end ArtinGaloisProofs.UnitaryCountDimensionReduction
