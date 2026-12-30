import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

abbrev Sec4RDefs_Res (P : HPlace K F) : Type u := P.ring ⧸ (P.max).comap P.ring.subtype

def Sec4RDefs_mulR (P : HPlace K F) (f : F) (hf : f ∈ P.1) : P.ring →ₗ[K] P.ring where
  toFun x := ⟨f * x, P.1.mul_mem _ _ hf x.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [Algebra.smul_def, mul_left_comm]

theorem Sec4RDefs_mulR_le (P : HPlace K F) (f : F) (hf : f ∈ P.1) :
    (P.max).comap P.ring.subtype ≤ ((P.max).comap P.ring.subtype).comap (Sec4RDefs_mulR P f hf) := by
  intro x hx
  have hv : P.1.valuation f ≤ 1 := (P.1.valuation_le_one_iff _).2 hf
  have hx' : P.1.valuation (x : F) < 1 := hx
  show P.1.valuation (f * x) < 1
  rw [map_mul]
  exact (mul_le_of_le_one_left' hv).trans_lt hx'

def Sec4RDefs_mulQ (P : HPlace K F) (f : F) (hf : f ∈ P.1) :
    Sec4RDefs_Res P →ₗ[K] Sec4RDefs_Res P :=
  Submodule.mapQ _ _ (Sec4RDefs_mulR P f hf) (Sec4RDefs_mulR_le P f hf)

open Classical in
def NormOfValueAtPlace (P : HPlace K F) (f : F) : K :=
  if h : f ∈ P.1 then LinearMap.det (Sec4RDefs_mulQ P f h) else 0

def WeilReciprocityWithNorms : Prop :=
  ∀ (K F : Type u) [Field K] [Field F] [Algebra K F], IsFunField K F →
    ∀ (f h : F) (D E : HDiv K F), f ≠ 0 → h ≠ 0 → IsDivOf K F f D → IsDivOf K F h E →
      Disjoint D.support E.support →
      ∏ P ∈ E.support, NormOfValueAtPlace P f ^ E P = ∏ P ∈ D.support, NormOfValueAtPlace P h ^ D P

def ExistsUniformizerAnyField : Prop :=
  ∀ (K F : Type u) [Field K] [Field F] [Algebra K F], IsFunField K F →
    ∀ P : HPlace K F, ∃ t : F, IsUnif P t

end V
end PadicSections
