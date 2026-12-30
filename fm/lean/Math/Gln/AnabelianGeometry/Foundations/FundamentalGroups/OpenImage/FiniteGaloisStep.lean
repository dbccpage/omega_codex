import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace OpenImageFiniteLevel

open ConstantFixingAutomorphisms

def imgGrp {p : ℕ} [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) :
    Subgroup (HE.Cl (RatFunc (ZMod p)) ≃ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p))) where
  carrier := {τ | ∃ g ∈ HE.barPart (K := K') p ⊤, ∀ x, τ x = th g x}
  one_mem' := ⟨1, ⟨Subgroup.mem_top _, fun _ _ => rfl⟩, fun x => by simp⟩
  mul_mem' := by
    rintro a b ⟨g, hg, ha⟩ ⟨h, hh, hb⟩
    refine ⟨g * h, ⟨Subgroup.mem_top _, fun c hc => ?_⟩, fun x => ?_⟩
    · rw [AlgEquiv.mul_apply, hh.2 c hc, hg.2 c hc]
    · rw [AlgEquiv.mul_apply, hb, ha, map_mul, AlgEquiv.mul_apply]
  inv_mem' := by
    rintro a ⟨g, hg, ha⟩
    refine ⟨g⁻¹, ⟨Subgroup.mem_top _, fun c hc => ?_⟩, fun x => ?_⟩
    · have h1 : g (g⁻¹ c) = c := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      have h2 : g (g⁻¹ c) = g⁻¹ c := hg.2 _ (by
        obtain ⟨n, hn, hx⟩ := hc
        refine ⟨n, hn, ?_⟩
        rw [← map_pow, hx])
      rw [← h2, h1]
    · have h1 : a (th g⁻¹ x) = x := by
        rw [ha, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
      rw [← h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, h1]

theorem finStep {p : ℕ} [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (hk : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c)
    (E : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))))
    [FiniteDimensional (HE.kz (F := ZMod p) p) E] [IsGalois (HE.kz (F := ZMod p) p) E]
    (s : HE.GK (RatFunc (ZMod p))) (hs : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, s c = c)
    (hE : ∀ y ∈ E, (∀ g ∈ HE.barPart (K := K') p ⊤, th g y = y) → s y = y) :
    ∃ g ∈ HE.barPart (K := K') p ⊤, ∀ y ∈ E, th g y = s y := by
  set Hf := (imgGrp th).map (AlgEquiv.restrictNormalHom E) with hHf
  have hmem : AlgEquiv.restrictNormalHom E (liftToConstantExtension s hs) ∈
      IntermediateField.fixingSubgroup (IntermediateField.fixedField Hf) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rw [IntermediateField.mem_fixedField_iff] at hy
    apply Subtype.ext
    show (AlgEquiv.restrictNormalHom E (liftToConstantExtension s hs) y : HE.Cl (RatFunc (ZMod p))) = y
    rw [AlgEquiv.restrictNormalHom_apply, liftToConstantExtension_apply]
    refine hE y y.2 (fun g hg => ?_)
    have hτ : liftToConstantExtension (th g) (hk g hg) ∈ imgGrp th := ⟨g, hg, fun x => rfl⟩
    have := hy _ ⟨_, hτ, rfl⟩
    have h2 := congrArg Subtype.val this
    rw [AlgEquiv.restrictNormalHom_apply, liftToConstantExtension_apply] at h2
    exact h2
  rw [IntermediateField.fixingSubgroup_fixedField] at hmem
  obtain ⟨τ, ⟨g, hg, hτ⟩, he⟩ := hmem
  refine ⟨g, hg, fun y hy => ?_⟩
  have h2 := congrArg (fun f => ((f ⟨y, hy⟩ : E) : HE.Cl (RatFunc (ZMod p)))) he
  simp only [AlgEquiv.restrictNormalHom_apply, liftToConstantExtension_apply] at h2
  rw [← hτ y]
  exact h2

end OpenImageFiniteLevel
end G
end PadicSections
