import Gln.ArtinConjecture.GaloisFields.Families.SemilinearTransport.CoefficientModules
import Gln.ArtinConjecture.GaloisFields.Families.SemilinearTransport.GroupCohomology
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.HeckeConvolution
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory NumberField ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientTransportOperators
open DworkFamily.St (Ql)
variable {B : Base} (D : Datum B) (U' : Subgroup (FiniteAdelicGL₁₁ D)) {R S M M' : Type} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] {φ : R →+* S}
  {σ : Representation R (GL (Fin D.N) D.K) M} {σ' : Representation S (GL (Fin D.N) D.K) M'}

def onFixedFunctions (s : M →+ M') (sl : ∀ r x, s (r • x) = φ r • s x) (eq : ∀ γ x, s (σ γ x) = σ' γ (s x)) :
    SL φ (Rep.of (DiagonalInvariantFunctionsRep D U' σ)) (Rep.of (DiagonalInvariantFunctionsRep D U' σ')) where
  f := AddMonoidHom.mk' (fun F => (⟨fun g => s (F.1 g), fun u hu g => congrArg s (F.2 u hu g)⟩ :
      LevelInvariantFunctions₂ D (R := S) (M := M') U'))
    fun F F' => Subtype.ext (funext fun g => map_add s _ _)
  sl r F := Subtype.ext (funext fun g => sl r _)
  eq γ F := Subtype.ext (funext fun g => eq γ _)

end ArtinGaloisProofs.CoefficientTransportOperators

theorem ArtinGalois.Fam.iotaTrH_holds : ArtinGalois.Fam.IotaTrH := by
  intro B D c W0 U' Mp _ _ σp k hk M _ _ σ hσ i
  obtain ⟨s, sl, eq⟩ := ArtinGaloisProofs.CoefficientTransportOperators.mod_iso W0 σp k hk σ hσ
  let T := ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC : DworkFamily.St.Ql B.p →+* ℂ)) (σ := σp) (σ' := σ) s.toAddMonoidHom sl eq
  let U := ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (φ := (B.iC.symm : ℂ →+* DworkFamily.St.Ql B.p)) (σ := σ) (σ' := σp) s.symm.toAddMonoidHom
    (fun r x => s.injective (by simp [sl]))
    (fun γ x => s.injective (by simp [eq]))
  have hTU : ∀ F, U.f (T.f F) = F := fun F => Subtype.ext (funext fun g => s.symm_apply_apply _)
  have hUT : ∀ F, T.f (U.f F) = F := fun F => Subtype.ext (funext fun g => s.apply_symm_apply _)
  refine ⟨ArtinGaloisProofs.CoefficientTransportOperators.fh T i, Function.bijective_iff_has_inverse.2
    ⟨ArtinGaloisProofs.CoefficientTransportOperators.fh U i, ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_leftInverse T U hTU i, ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_leftInverse U T hUT i⟩,
    ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_smul T i, ?_, ?_, ?_⟩
  · intro t ψp ψ hp h x
    refine ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_map_comm T ψp ψ (fun F => Subtype.ext (funext fun g => ?_)) i x
    refine Eq.trans ?_ (h (T.f F) g).symm
    show s ((ψp.hom F).1 g) = _
    refine (congrArg s (hp F g)).trans ?_
    rw [AddEquiv.map_finsum]
    refine finsum_congr fun h' => ?_
    rw [AddEquiv.map_finsum]
    rfl
  · intro u ψp ψ hp h x
    refine ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_map_comm T ψp ψ (fun F => Subtype.ext (funext fun g => ?_)) i x
    refine Eq.trans ?_ (h (T.f F) g).symm
    exact congrArg s (hp F g)
  · intro hh ψp ψ hp h x
    obtain ⟨Rs, hR⟩ := ArtinGaloisProofs.HeckeConvolutionHomotopy.exists_valid (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B) hh
    refine ArtinGaloisProofs.CoefficientTransportOperators.cohomologyTransport_map_comm T ψp ψ (fun F => Subtype.ext (funext fun g => ?_)) i x
    refine Eq.trans ?_ (h Rs hR.1 hR.2 (T.f F) g).symm
    show s ((ψp.hom F).1 g) = _
    refine (congrArg s (hp Rs hR.1 hR.2 F g)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => sl _ _
end
