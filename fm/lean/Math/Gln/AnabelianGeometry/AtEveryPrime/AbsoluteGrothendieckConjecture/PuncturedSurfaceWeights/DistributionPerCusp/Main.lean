import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.DistributionPerCusp.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.ClopenVanishing.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistributionFormula
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def oneDistributionPerCusp₂AtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OneDistributionPerCusp p H0 F ρ x

theorem oneDistributionPerCusp_of_cuspDistribution_atEveryPrime (hCuspFormOfCuspidalRep : CuspPropertiesAtEveryPrime p) (hKAP : CuspDistributionOnClassFunctionsAtEveryPrime p) (hLNK : MomentEqIndexMulDistributionAtEveryPrime p) : oneDistributionPerCusp₂AtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hZ j hj e he he1
  obtain ⟨Q, hQ⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.momentDistributionExists_of_senOperator_atEveryPrime p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main_atEveryPrime p) H0 F ρ hyp.1 j
  have hInv := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.inv_main_atEveryPrime p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main_atEveryPrime p) H0 F ρ hyp.1 j Q hQ
  obtain ⟨κ, -, hκ⟩ := hKAP hCuspFormOfCuspidalRep hyp.1.1 F g n α β x hyp.1.2.2.1 hyp.2.1 e he he1 Q
    (fun f hf => AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing.gc_main_atEveryPrime p H0 F ρ hyp.1 j Q hj hQ f fun d hd => hf d (hZ hd))
  refine ⟨κ, ?_⟩
  intro V M hV hMo hMn hMV ψ hψ Th hTh h hh
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  let : Fintype (F ⧸ V) := Fintype.ofFinite _
  have e1 := hLNK H0 F ρ hyp.1 j Q hQ V M hV hMo hMn hMV ψ hψ Th hTh
    (invCharExtendByZero p V M hMo hMV ψ hψ) fun z => rfl
  have e0 := hLNK H0 F ρ hyp.1 j Q hQ V M hV hMo hMn hMV 1 (fun _ _ => rfl) Th hTh
    (invCharExtendByZero p V M hMo hMV 1 (fun _ _ => rfl)) fun z => rfl
  have e2 := hκ (inducedInvCharSubTrivial p V M hMo hMV ψ hψ) h (inducedInvCharSubTrivial_conj p V M hMo hMV ψ hψ)
    (fun c a => by rw [hh c a, inducedInvCharSubTrivial_apply])
  rw [inducedInvCharSubTrivial_one, zero_mul, zero_add, map_inducedInvCharSubTrivial_eq_index_mul p V M hMo hMV ψ hψ Q hInv, mul_sub, e1, e0] at e2
  rw [← e2]
  ring

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistributionFormula
