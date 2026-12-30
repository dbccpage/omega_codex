import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.PairingStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AnnihilationBase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AnnihilationStep

theorem main : AdelicBasicFactsHold → HeckeSumsFiniteRepresentatives → HeckeSumPairingEigenvalue → IsobaricHeckePolynomialOnePlace := by
  intro K epR pairE k _ _ _ _ m u ϖ P d F g h0 φ hφ β hϖ hP hB hK hg _ hS n0 a b
  have hgU : ∀ w ∈ ({u} : Set (Pl k)), gv w g = 1 := by
    rintro w rfl
    exact hg
  have st : PairingShiftProperty (fun i : Fin m => ep u ϖ (i.val + 1)) (IsBoundedAndFixed g {u})
      (fun G a b => bd (fun h => G (uh h * g) * φ h) a b) (fun i : Fin m => i.val + 1)
      (fun i : Fin m => β.esymm (i.val + 1)) ((√(q u) : ℝ) : ℂ)⁻¹ (Real.log (q u)) := by
    intro i G hG
    have := step K epR pairE h0 g {u} hgU rfl hϖ (Nat.succ_le_of_lt i.isLt) hφ hS n0 G hG
    refine ⟨this.1, fun a b => ?_⟩
    rw [inv_pow]
    exact this.2 a b
  have := abs st (List.finRange m) (fr_prod m) (fr_sum m) (fun s c Gs hG a b => lin K h0 g hφ s c Gs (fun n hn => (hG n hn).1) a b) P d hP F
    ⟨hB, by rintro w rfl; exact hK⟩ a b
  rw [inv_pow] at this
  exact this

end GeneralLinearForms.Proofs₂.AnnihilationBase
