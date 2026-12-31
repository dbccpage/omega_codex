import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnDivisors
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.RigidEffectiveDivisor
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.ClosedFieldCriterion
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.LinearCombinationMap

noncomputable section

open Classical

namespace PadicSections.G.GaloisFixedDivisor

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.GaloisLiftDivisorAction

theorem fix_D1 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T' : ThetaVarietyData K Ω} {C' : Cv K Ω}
    {Φ' : C'.Frm} {d' : C'.Dv → Ω} {η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ}
    {iJ' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)} (hMd' : C'.IsCurveModelWithThetaCharacteristic) (hJd' : C'.IsJacobianData (k0 K k Ω) T' Φ' d' η' iJ')
    (L : Set Ω) (hk0 : ∀ c ∈ k0 K k Ω, c ∈ L) (y₁ : T'.M) (hfl : (T'.fl y₁ : Set Ω) ⊆ L)
    (D₁ : C'.Dv) (m : ℕ) (hD₁ : 0 ≤ D₁) (hℓ : C'.ℓ D₁ = 1)
    (hiy : (iJ' y₁ : C'.Dv) = D₁ - C'.nInf (m : ℤ)) :
    ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C'.gs σ D₁ = D₁ := by
  intro σ hσ
  have hJ5 : J5 := divisorClassField_of (placeDivisorFifthStatement_of rationalDivisorDifference_holds) rationalDivisorDifference_holds (ac_of gn_holds₃) gn_holds₃ genericValuesStatement_holds placeDivisorSecondStatement_holds
  have hPc : GaloisActionFirstClause := rationalPlaceClosedFieldCriterion_of gn_holds₃ (ac_of gn_holds₃) placeDivisorSecondStatement_holds
  have hcl := (c0_of p K k Ω hp hU).1
  have hPt : C'.IsRationalPointOver (k0 K k Ω) C'.inf :=
    rationalPlace_of_rationalPlace_bot placeDivisorSecondStatement_holds p K k Ω hp hU C' hMd'.1 C'.inf hMd'.1.2.2.2.2.2.2.2.1
  have hinf : C'.gp σ C'.inf = C'.inf :=
    (hPc p K k Ω hp hU C' hMd'.1 (k0 K k Ω) C'.inf hcl).1.2 hPt σ (fun c hc => hσ c (hk0 c hc))
  have hX0 := (iJ' y₁).2
  have h5 := ((hJ5 p K k Ω hp hU C' hMd'.1 (k0 K k Ω) _ _ hX0 hX0).2.2.2.1 σ).2 (by
    intro a ha
    apply hσ
    apply hfl
    rw [hJd'.2.2.2.2.2.2.1 y₁]
    exact ha)
  have hgn : C'.gs σ (C'.nInf (m : ℤ)) = C'.nInf (m : ℤ) := by
    unfold Cv.nInf
    rw [show C'.gs σ ((m : ℤ) • Finsupp.single C'.inf 1) = (m : ℤ) • C'.gs σ (Finsupp.single C'.inf 1)
      from map_zsmul (HDiv.push (C'.lift σ)) _ _, galoisDivisorAction_single, hinf]
  have hP : C'.gs σ D₁ - D₁ ∈ B.Prin Ω C'.F := by
    rw [hiy, show C'.gs σ (D₁ - C'.nInf (m : ℤ)) = C'.gs σ D₁ - C'.gs σ (C'.nInf (m : ℤ))
      from map_sub (HDiv.push (C'.lift σ)) _ _, hgn] at h5
    convert h5 using 1
    abel
  have : IsAlgClosed Ω := hU.2.2.1
  have hbase : ∀ V : C'.CurvePlace₂, ∃ t, B.IsUnif V t := fun V =>
    (PadicSections.V.CBaseT_base Ω C'.F hMd'.1.1).2.1 V
  exact PadicSections.G.EffectiveDivisorRigidity.rigid hbase hD₁ (galoisDivisorAction_nonneg hMd'.1 σ hD₁) hℓ hP

end PadicSections.G.GaloisFixedDivisor
