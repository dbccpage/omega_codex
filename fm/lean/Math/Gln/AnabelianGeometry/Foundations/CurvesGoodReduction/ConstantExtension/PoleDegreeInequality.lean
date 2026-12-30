import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.PoleDivisor

noncomputable section

namespace PadicSections
namespace V

open B

def PoleDegreeLeFieldDegree : Prop :=
  ∀ (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F], IsFunField k F →
    ∀ z : F, Transcendental k z → ∀ B : HDiv k F, TowGenUp_IsPole z B →
      B.deg ≤ (Module.finrank (IntermediateField.adjoin k ({z} : Set F)) F : ℤ)

def FieldDegreeLePoleDegree : Prop :=
  ∀ (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F], IsFunField k F →
    ∀ z : F, Transcendental k z → ∀ B : HDiv k F, TowGenUp_IsPole z B →
      (Module.finrank (IntermediateField.adjoin k ({z} : Set F)) F : ℤ) ≤ B.deg

def FieldDegreeConstExtLe : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j → ∀ x : FK, Transcendental K x →
      Module.finrank (IntermediateField.adjoin E' ({j x} : Set FE')) FE' ≤
        Module.finrank (IntermediateField.adjoin K ({x} : Set FK)) FK

theorem TowGenUpD_deg (hU : PoleDegreeLeFieldDegree) (hL : FieldDegreeLePoleDegree) (hBC : FieldDegreeConstExtLe)
    (hT : TranscendentalConstExt) : PoleDegreeConstExtLe := by
  intro K FK E' FE' _ _ _ _ _ _ _ ι j hF hFE hbc x hx B B' hB hB'
  have : CharZero E' := (RingHom.charZero_iff ι.injective).mp inferInstance
  have h1 := hU E' FE' hFE (j x) (hT K FK E' FE' ι j hbc x hx) B' hB'
  have h2 : (Module.finrank (IntermediateField.adjoin E' ({j x} : Set FE')) FE' : ℤ) ≤
      Module.finrank (IntermediateField.adjoin K ({x} : Set FK)) FK := by
    exact_mod_cast hBC K FK E' FE' ι j hF hFE hbc x hx
  have h3 := hL K FK hF x hx B hB
  omega

end V
end PadicSections

end
