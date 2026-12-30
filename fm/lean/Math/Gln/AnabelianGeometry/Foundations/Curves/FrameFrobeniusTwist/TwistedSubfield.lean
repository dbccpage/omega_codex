import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Composition
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FunctionFields
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.TwistedLevelField

noncomputable section

open Classical

namespace PadicSections.G.TwistedSubfield

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def subfieldInTwist (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T) :
    IntermediateField k (𝒯.twL p).T where
  carrier := (Z : Set 𝒯.T)
  mul_mem' := Z.mul_mem
  add_mem' := Z.add_mem
  inv_mem' := fun _ hx => Z.inv_mem hx
  algebraMap_mem' c := by
    change (algebraMap k 𝒯.T) (frobenius k p c) ∈ Z
    exact Z.algebraMap_mem _

theorem mem_twistedSubfield (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T)
    (x : 𝒯.T) : x ∈ subfieldInTwist 𝒯 p Z ↔ x ∈ Z := Iff.rfl

def eZ (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T) :
    Z ≃+* subfieldInTwist 𝒯 p Z where
  toFun z := ⟨z.1, z.2⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def aZ (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T) :
    Z →ₐ[k] subfieldInTwist 𝒯 p Z where
  toFun z := ⟨(z.1 : 𝒯.T) ^ p, pow_mem z.2 p⟩
  map_one' := by apply Subtype.ext; simp; rfl
  map_mul' x y := by apply Subtype.ext; simp [mul_pow]; rfl
  map_zero' := by apply Subtype.ext; simp [(Fact.out : p.Prime).ne_zero]; rfl
  map_add' x y := by
    apply Subtype.ext
    change ((x.1 + y.1 : 𝒯.T)) ^ p = (x.1 : 𝒯.T) ^ p + (y.1 : 𝒯.T) ^ p
    have : CharP 𝒯.T p := charP_of_injective_algebraMap (algebraMap k 𝒯.T).injective p
    exact add_pow_char _ _ _
  commutes' c := by
    apply Subtype.ext
    change ((algebraMap k 𝒯.T c)) ^ p = (algebraMap k 𝒯.T) (frobenius k p c)
    rw [frobenius_def, map_pow]

theorem twistedSubfield_inclusion_eq_pow (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T)
    (x : Z) : aZ 𝒯 p Z x = eZ 𝒯 p Z (x ^ p) := rfl

end PadicSections.G.TwistedSubfield
