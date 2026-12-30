import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.DegreeOneResidues

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace LocalConstantIdele

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def cK : kaˣ →* Kˣ := Units.map (algebraMap ka K : ka →* K)

theorem val_constUnit_eq_algebraMap (c : kaˣ) : ((cK c : Kˣ) : K) = algebraMap ka K c := rfl

theorem valuation_cK_eq_one (V : B.HPlace ka K) (c : kaˣ) : V.1.valuation ((cK c : Kˣ) : K) = 1 := by
  have hu : IsUnit (⟨algebraMap ka K c, V.2.1 _⟩ : V.1) :=
    ⟨⟨⟨_, V.2.1 c⟩, ⟨_, V.2.1 (c⁻¹ : kaˣ)⟩, by ext; simp, by ext; simp⟩, rfl⟩
  exact (V.1.valuation_eq_one_iff _).1 hu

def localConstantIdele₂ (v : B.HPlace ka K) (c : kaˣ) : Ide ka K :=
  ⟨fun w => if w = v then cK c else 1, (Set.finite_singleton v).subset fun w hw => by
    by_contra h
    rw [Set.mem_singleton_iff] at h
    exact hw (by simp [h])⟩

def diagonalConstantIdele₂ (c : kaˣ) : Ide ka K :=
  ⟨fun _ => cK c, Set.finite_empty.subset fun w hw => (hw (valuation_cK_eq_one w c)).elim⟩

def LocalConstantIdele₃ (T : Finset (B.HPlace ka K)) (c : B.HPlace ka K → kaˣ) : Ide ka K :=
  ⟨fun w => if w ∈ T then cK (c w) else 1, T.finite_toSet.subset fun w hw => by
    by_contra h
    simp only [Finset.mem_coe] at h
    exact hw (by simp [h])⟩

theorem Zc_empty_eq_one (c : B.HPlace ka K → kaˣ) : LocalConstantIdele₃ (∅ : Finset (B.HPlace ka K)) c = 1 := by
  apply Subtype.ext; funext w
  show (if w ∈ (∅ : Finset (B.HPlace ka K)) then cK (c w) else 1) = 1
  simp

theorem Zc_insert_eq_locC_mul {a : B.HPlace ka K} {T : Finset (B.HPlace ka K)} (ha : a ∉ T)
    (c : B.HPlace ka K → kaˣ) : LocalConstantIdele₃ (insert a T) c = localConstantIdele₂ a (c a) * LocalConstantIdele₃ T c := by
  apply Subtype.ext; funext w
  show (if w ∈ insert a T then cK (c w) else 1) =
    (if w = a then cK (c a) else 1) * (if w ∈ T then cK (c w) else 1)
  by_cases hw : w = a
  · subst hw; simp [ha]
  · simp [hw]

theorem localConstantIdele_zpow (v : B.HPlace ka K) (g : kaˣ) (k : ℤ) : localConstantIdele₂ v (g ^ k) = localConstantIdele₂ v g ^ k := by
  apply Subtype.ext; funext w
  rw [SubgroupClass.coe_zpow]
  show (if w = v then cK (g ^ k) else 1) = ((fun w => if w = v then cK g else 1) ^ k) w
  rw [Pi.pow_apply]
  split_ifs <;> simp [map_zpow]

end LocalConstantIdele
end FunctionFieldLFunctionRoots
end G
end PadicSections
