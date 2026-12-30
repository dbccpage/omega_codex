import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.ClosedConstants

namespace PadicSections
namespace G
namespace ConstantExtensionFunctionField

open IntermediateField

variable {ka E E₁ c k L : Type} [Field ka] [Field E] [Field E₁] [Field c] [Field k] [Field L]
  [Algebra ka E] [Algebra E E₁] [Algebra ka E₁] [IsScalarTower ka E E₁] [Algebra ka c]
  [Algebra c E₁] [IsScalarTower ka c E₁] [Algebra.IsAlgebraic ka c] [Algebra c k]
  [Algebra.IsAlgebraic c k] [Algebra k L] [Algebra c L] [IsScalarTower c k L]

theorem alg {t : E} (htA : Algebra.IsAlgebraic (IntermediateField.adjoin ka {t}) E)
    [FiniteDimensional E E₁] (f : E₁ →ₐ[c] L) (hgen : Algebra.adjoin k (Set.range f) = ⊤) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {f (algebraMap E E₁ t)}) L := by
  set x := f (algebraMap E E₁ t) with hx
  set K0 := IntermediateField.adjoin k {x}
  let g : E →+* L := f.toRingHom.comp (algebraMap E E₁)
  have hg : ∀ e, g e = f (algebraMap E E₁ e) := fun _ => rfl
  have hka : ∀ r : ka, g (algebraMap ka E r) ∈ K0 := fun r => by
    rw [hg, ← IsScalarTower.algebraMap_apply ka E E₁, IsScalarTower.algebraMap_apply ka c E₁,
      f.commutes, IsScalarTower.algebraMap_apply c k L]
    exact K0.algebraMap_mem _
  let S : IntermediateField ka E := Subfield.toIntermediateField (K0.toSubfield.comap g) hka
  have hmem : ∀ e, e ∈ S ↔ g e ∈ K0 := fun _ => Iff.rfl
  have hle : IntermediateField.adjoin ka {t} ≤ S :=
    adjoin_simple_le_iff.2 ((hmem t).2 (mem_adjoin_simple_self k x))
  let h0 : IntermediateField.adjoin ka {t} →+* K0 :=
    (g.comp (algebraMap (IntermediateField.adjoin ka {t}) E)).codRestrict K0
      (fun a => (hmem _).1 (hle a.2))
  have step1 : ∀ e : E, IsIntegral K0 (g e) := fun e =>
    ConstantExtensionClosed.tr_int g h0 (fun a => rfl) (htA.isAlgebraic e).isIntegral
  let R := integralClosure K0 L
  let h1 : E →+* R := g.codRestrict R (fun e => step1 e)
  have step2 : ∀ y : E₁, IsIntegral K0 (f y) := fun y =>
    isIntegral_trans (A := R) _
      (ConstantExtensionClosed.tr_int f.toRingHom h1 (fun e => rfl) (Algebra.IsIntegral.isIntegral (R := E) y))
  have hR : Algebra.adjoin k (Set.range f) ≤ R.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨y, rfl⟩; exact step2 y)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ Algebra.adjoin k (Set.range f) := by rw [hgen]; trivial
  exact (hR hz : IsIntegral K0 z).isAlgebraic

theorem funField [IsAlgClosed k] (hE : B.IsFunField ka E) [FiniteDimensional E E₁]
    (f : E₁ →ₐ[c] L) (hgen : Algebra.adjoin k (Set.range f) = ⊤) : B.IsFunField k L := by
  obtain ⟨t, ht, htA⟩ := hE.2.1
  exact ⟨ConstantExtensionClosed.fg hE f hgen, ⟨_, ConstantExtensionClosed.transc ht f, alg htA f hgen⟩, ConstantExtensionClosed.closed⟩

end ConstantExtensionFunctionField
end G
end PadicSections
