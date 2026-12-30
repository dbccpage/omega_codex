import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.ArchimedeanParameters
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralityThetaTwist
open ArtinGalois.Fam
variable {B : Base} {D : Datum B}

theorem basic_rev (τ : D.F →+* DworkFamily.St.Ql B.p) (i : Fin D.N) : (basic D).a τ i.rev = -(basic D).a τ i := by
  have hN : D.N = 2 * B.b + 1 := by have := B.hp; unfold Datum.N; omega
  have h : (i.rev.val : ℤ) = 2 * (B.b : ℤ) - i.val := by
    have := i.isLt; rw [Fin.val_rev]; omega
  simp only [RegularWeightTuple.a, ArtinGalois.Fam.basic, h]
  ring

theorem parOf_basic (τ : D.F →+* DworkFamily.St.Ql B.p) :
    (parOf (basic D) τ).map (fun x => (-x.1, -x.2)) = parOf (basic D) τ := by
  unfold parOf
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (Fin.revPerm (n := D.N)), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [basic_rev]

theorem hasWt_basic_transposeInverse {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : RamanujanSelberg.IsCuspForm φ) (hw : HasWt (basic D) φ) :
    HasWt (basic D) (ft φ) := by
  intro w hc τ
  refine ⟨fun hA => ?_, fun hA => ?_⟩
  · have := archimedeanParameter_transposeInverse h w hc ((hw w hc τ).1 hA)
    rwa [parOf_basic] at this
  · have := archimedeanParameter_transposeInverse h w hc ((hw w hc τ).2 hA)
    have e : ((parOf (basic D) τ).map fun x => (-x.1, x.2)).map (fun x => (-x.1, -x.2)) =
        (parOf (basic D) τ).map fun x => (-x.1, x.2) := by
      conv_rhs => rw [← parOf_basic τ]
      rw [Multiset.map_map, Multiset.map_map]
      rfl
    rwa [e] at this

end ArtinGaloisProofs.IntegralityThetaTwist

open ArtinGaloisProofs.IntegralityThetaTwist in
theorem ArtinGalois.Fam.twistedIntegralityOfIntegrality_holds : ArtinGalois.Fam.TwistedIntegralityOfIntegrality := by
  unfold ArtinGalois.Fam.TwistedIntegralityOfIntegrality ArtinGalois.Fam.TwistedLocalIntegrality
  intro hI B D φ hφ hs hwt w hw σw hl σ' hS hT cc ϖ χw hcc hχ
  by_cases h : ArtinGalois.Fam.Str D w
  · cases hS h
    exact hI B D φ hφ hs hwt w hw σw hl cc ϖ χw hcc hχ
  · obtain ⟨e, he⟩ := hT h
    exact hI B D (ft φ) (isCuspForm_transposeInverse hφ) (spherical_transposeInverse hφ hs) (hasWt_basic_transposeInverse hφ hwt) w hw σ' (localComponent_transposeInverse hφ e he hl) cc ϖ χw hcc hχ
