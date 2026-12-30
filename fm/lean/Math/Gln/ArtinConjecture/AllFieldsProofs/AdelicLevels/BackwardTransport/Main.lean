import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EigenvectorBackTransfer
open NumberField
open ArtinAllFieldsProofs.EligibleFormCount.Count
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem back : CongruentEigenformsBackwardTransport := by
  intro _hfwd hbwd k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hctx h₁ hdec G P m m' θ hm hmm hθ hθ' I J s hOp hfin
  have : RingHomSurjective ι.symm.toRingHom := ⟨ι.symm.surjective⟩
  have hnv : ∀ b : {b // b ∈ I}, ∀ c : AutomorphyLiftingStatement.Ql p, nvD (n := n) p ι κ W₀ b.1 (ι (c / s b)) = c := by
    intro b c
    rw [(hOp b).2.2.2.2.1, ι.symm_apply_apply, mul_div_cancel₀ c (hOp b).2.1]
  have hsub : {f | f ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m) (fun u => ι.symm (θ u)) ∧
      ∀ b : {b // b ∈ I}, ∃ c : AutomorphyLiftingStatement.Ql p, ‖c - (fun b : {b // b ∈ I} => nvD (n := n) p ι κ W₀ b.1 (baseHeckeEigenvalue W₀ σ₀ b.1)) b‖ < 1 ∧
        ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f = c • f} ⊆
      P.Tr '' CongruentEigenvectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M p ι κ W₀ w₁ h₁ σ₀ m θ I := by
    rintro f ⟨hf1, hf2⟩
    obtain ⟨y, hy, rfl⟩ := hbwd k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hctx h₁ hdec G P m m' hmm θ hθ' f hf1
    refine ⟨y, ⟨hy, fun b hb => ?_⟩, rfl⟩
    obtain ⟨c, hc1, hc2⟩ := hf2 ⟨b, hb⟩
    obtain ⟨hbS, J', hJ', hTr⟩ := (hOp ⟨b, hb⟩).2.2.2.2.2
    have hs := (hOp ⟨b, hb⟩).2.1
    refine ⟨hbS, J', ι (c / s ⟨b, hb⟩), hJ', P.inj ?_, ?_⟩
    · have e : ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J ⟨b, hb⟩) (s ⟨b, hb⟩) (P.Tr y) =
          s ⟨b, hb⟩ • ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J ⟨b, hb⟩) 1 (P.Tr y) := by
        funext x
        simp [ArtinGaloisProofs.UnitaryCountDimensionReduction.Og, Matrix.smul_mulVec, Finset.smul_sum]
      rw [e] at hc2
      rw [hTr y, P.Tr.map_smulₛₗ]
      show _ = ι.symm (ι (c / s ⟨b, hb⟩)) • P.Tr y
      rw [ι.symm_apply_apply, div_eq_inv_mul, mul_smul, ← hc2, smul_smul, inv_mul_cancel₀ hs, one_smul]
    · rw [hnv ⟨b, hb⟩ c]
      exact hc1
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.1 hfin
  have : FiniteDimensional (AutomorphyLiftingStatement.Ql p)
      (Submodule.span (AutomorphyLiftingStatement.Ql p) (P.Tr '' CongruentEigenvectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M p ι κ W₀ w₁ h₁ σ₀ m θ I)) := by
    have : FiniteDimensional (AutomorphyLiftingStatement.Ql p) (Submodule.span (AutomorphyLiftingStatement.Ql p) (P.Tr '' (t : Set M.Y))) :=
      FiniteDimensional.span_of_finite _ (t.finite_toSet.image _)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span (AutomorphyLiftingStatement.Ql p) (P.Tr '' (t : Set M.Y))) ?_
    rw [Submodule.span_image, Submodule.span_image]
    refine Submodule.map_mono ?_
    rw [ht]
    exact Submodule.span_mono fun y hy => hy.1
  calc Module.finrank (AutomorphyLiftingStatement.Ql p) (Submodule.span (AutomorphyLiftingStatement.Ql p) _)
      ≤ Module.finrank (AutomorphyLiftingStatement.Ql p)
          (Submodule.span (AutomorphyLiftingStatement.Ql p) (P.Tr '' CongruentEigenvectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M p ι κ W₀ w₁ h₁ σ₀ m θ I)) :=
        Submodule.finrank_mono (Submodule.span_mono hsub)
    _ = _ := ArtinGaloisProofs.UnitaryCountDimensionReduction.semi_finrank ι.symm P.Tr P.inj _

end ArtinAllFieldsProofs.EigenvectorBackTransfer
