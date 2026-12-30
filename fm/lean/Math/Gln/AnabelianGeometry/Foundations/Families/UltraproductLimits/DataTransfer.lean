import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Statement
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

noncomputable section

namespace PadicSections
namespace G
namespace InducedSubfieldIso

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField FunctionFieldTransport₂ LimitIsomorphismProperties

section
variable {Sf Sf' As As' : Type} [Field Sf] [Field Sf'] [Field As] [Field As'] [Algebra Sf As]
  [Algebra Sf' As']

theorem exists_preimage_in_subfield (th : As ≃+* As')
    (preservesFunctionField : ∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ th x ∈ Set.range (algebraMap Sf' As'))
    (x : Sf) : ∃ y : Sf', algebraMap Sf' As' y = th (algebraMap Sf As x) :=
  (preservesFunctionField _).1 ⟨x, rfl⟩

variable (Sf' As') in
def fieldEquivRange : Sf' ≃+* (algebraMap Sf' As').range :=
  RingEquiv.ofBijective (algebraMap Sf' As').rangeRestrict
    ⟨fun _ _ h => (algebraMap Sf' As').injective (congrArg Subtype.val h),
      (algebraMap Sf' As').rangeRestrict_surjective⟩

theorem fieldEquivRange_val (y : Sf') : ((fieldEquivRange Sf' As' y : (algebraMap Sf' As').range) : As') = algebraMap Sf' As' y := rfl

theorem fieldEquivRange_symm (z : (algebraMap Sf' As').range) : algebraMap Sf' As' ((fieldEquivRange Sf' As').symm z) = z := by
  rw [← fieldEquivRange_val, RingEquiv.apply_symm_apply]

def inducedSubfieldHom (th : As ≃+* As')
    (preservesFunctionField : ∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ th x ∈ Set.range (algebraMap Sf' As')) :
    Sf →+* Sf' :=
  (fieldEquivRange Sf' As').symm.toRingHom.comp
    ((th.toRingHom.comp (algebraMap Sf As)).codRestrict _ fun x => exists_preimage_in_subfield th preservesFunctionField x)

theorem inducedSubfieldHom_spec (th : As ≃+* As')
    (preservesFunctionField : ∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ th x ∈ Set.range (algebraMap Sf' As'))
    (x : Sf) : algebraMap Sf' As' (inducedSubfieldHom th preservesFunctionField x) = th (algebraMap Sf As x) := by
  simp only [inducedSubfieldHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [fieldEquivRange_symm]
  rfl

def inducedSubfieldEquiv (th : As ≃+* As')
    (preservesFunctionField : ∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ th x ∈ Set.range (algebraMap Sf' As')) :
    Sf ≃+* Sf' :=
  RingEquiv.ofBijective (inducedSubfieldHom th preservesFunctionField) (by
    constructor
    · intro a b h
      have h2 := congrArg (algebraMap Sf' As') h
      rw [inducedSubfieldHom_spec, inducedSubfieldHom_spec] at h2
      exact (algebraMap Sf As).injective (th.injective h2)
    · intro y
      obtain ⟨x, hx⟩ := (preservesFunctionField (th.symm (algebraMap Sf' As' y))).2 (by simp)
      refine ⟨x, (algebraMap Sf' As').injective ?_⟩
      rw [inducedSubfieldHom_spec, hx, RingEquiv.apply_symm_apply])

theorem inducedSubfieldEquiv_spec (th : As ≃+* As')
    (preservesFunctionField : ∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ th x ∈ Set.range (algebraMap Sf' As'))
    (x : Sf) : th (algebraMap Sf As x) = algebraMap Sf' As' (inducedSubfieldEquiv th preservesFunctionField x) :=
  (inducedSubfieldHom_spec th preservesFunctionField x).symm
end

theorem d2_of (h : PadicSections.G.FunctionFieldTransport₂.TransportAlongIsomorphisms) : PadicSections.G.LimitIsomorphismProperties.UnramifiedTowerFamilyProposition := by
  intro F _ U _ s t Θ j
  have key := inducedSubfieldEquiv_spec Θ.th Θ.preservesFunctionField
  refine h (UP U (kS F)) Θ.D.Sf Θ.D.As (UP U (kS F)) Θ.D'.Sf Θ.D'.As F.l F.m F.b j F.n Θ.n0 F.Q
    (fun c => Θ.D.pl (GeneralLabelSequence F _ c)) Θ.D.nuL _ (fun a => Θ.D.pl (PS F s Θ.hs a))
    (fun c => Θ.D'.pl (GeneralLabelSequence F _ c)) Θ.D'.nuL _ (fun a => Θ.D'.pl (PS F t Θ.ht a))
    Θ.thK (inducedSubfieldEquiv Θ.th Θ.preservesFunctionField) Θ.th ?_ key ?_ ?_ Θ.ze Θ.nu
  · intro c
    apply (algebraMap Θ.D'.Sf Θ.D'.As).injective
    rw [← key, Θ.ovK]
  · intro c x
    exact Θ.carriesPlaceGeneralLabelSequence c x _ (key x)
  · intro a x
    exact Θ.carriesMarkedPoints a x _ (key x)

end InducedSubfieldIso
end G
end PadicSections
