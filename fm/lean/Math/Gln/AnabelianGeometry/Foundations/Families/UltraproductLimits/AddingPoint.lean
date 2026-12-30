import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ExtensionIsSnoc

open B FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField

def New {F : Fam} (o : MarkedFamilyMember F) (Y : HPlace F.k (F.L o.i)) : Prop :=
  (∀ a, Y ≠ o.P a) ∧ ∀ c, Y ≠ F.S o.i c

def snocObject {F : Fam} (o : MarkedFamilyMember F) (Y : HPlace F.k (F.L o.i)) (hY : New o Y) : MarkedFamilyMember F where
  i := o.i
  s := o.s + 1
  P := Fin.snoc o.P Y
  inj := Fin.snoc_injective_of_injective o.inj (by rintro ⟨a, ha⟩; exact hY.1 a ha.symm)
  off := by
    intro a c
    induction a using Fin.lastCases with
    | cast a => simpa only [Fin.snoc_castSucc] using o.off a c
    | last => simpa only [Fin.snoc_last] using hY.2 c

theorem snocObject_ext {F : Fam} (o : MarkedFamilyMember F) (Y : HPlace F.k (F.L o.i)) (hY : New o Y) :
    Ext F o (snocObject o Y hY) :=
  ⟨rfl, rfl, fun a => by simp [snocObject]⟩

theorem eq_snocObject {F : Fam} {o x : MarkedFamilyMember F} (hx : Ext F o x) :
    ∃ (Y : HPlace F.k (F.L o.i)) (hY : New o Y), x = snocObject o Y hY := by
  obtain ⟨i0, n, P, inj, off⟩ := x
  obtain ⟨h, hs, hP⟩ := hx
  change i0 = o.i at h
  change n = o.s + 1 at hs
  subst h
  subst hs
  have hP' : ∀ a : Fin o.s, P a.castSucc = o.P a := fun a => by simpa using hP a
  refine ⟨P (Fin.last _), ⟨fun a h => ?_, fun c h => off _ c h⟩, ?_⟩
  · rw [← hP' a] at h
    exact (Fin.castSucc_lt_last a).ne' (inj h)
  · simp only [snocObject, MarkedFamilyMember.mk.injEq, heq_eq_eq, true_and]
    funext a
    induction a using Fin.lastCases with
    | cast a => simp [hP']
    | last => simp

theorem new_of_ext {F : Fam} {o x : MarkedFamilyMember F} (hx : Ext F o x) : ∃ Y, New o Y := by
  obtain ⟨Y, hY, -⟩ := eq_snocObject hx
  exact ⟨Y, hY⟩

end ExtensionIsSnoc
end G
end PadicSections
