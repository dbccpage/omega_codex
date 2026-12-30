import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
variable {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k)
abbrev AdicGeneralLinear (m : ℕ) := GL (Fin m) (v.adicCompletion k)
def stab (x : Fin m → ℝ) : Set (AdicGeneralLinear v m) := {g | ‖g.val.det‖ = 1 ∧ ∀ a b, ‖g.val a b‖ ≤ q v ^ ((x a - x b) / m + b.val - a.val)}
def iwahoriSet₅ (m : ℕ) : Set (AdicGeneralLinear v m) := stab v fun a => a.val
def para (i : Fin m) : Set (AdicGeneralLinear v m) := stab v fun a => if (a.val + 1) % m = i.val then a.val + 1 else a.val
variable {H : Type} [Group H]
def Fix (j : AdicGeneralLinear v m →* H) (U : Set (AdicGeneralLinear v m)) (φ : H → ℂ) : Prop := ∀ x ∈ U, ∀ g, φ (g * j x) = φ g
def eP (j : AdicGeneralLinear v m →* H) (i : Fin m) (φ : H → ℂ) (g : H) : ℂ :=
  (∑ᶠ C ∈ (· • iwahoriSet₅ v m) '' para v i, φ (g * j (Classical.epsilon (· ∈ C)))) / (q v + 1)
end GeneralLinearForms.Steinberg

namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv)
variable (k : Type) [Field k] [NumberField k]

def Biquadratic : Prop := 2 < Module.finrank ℚ k ∧ ∃ (x y : k) (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ x ^ 2 = -a ∧ y ^ 2 = -b ∧ IntermediateField.adjoin ℚ {x, y} = ⊤
variable {k} in
def TestOn (Z : Set (Ad k)ˣ) (n ℓ : ℕ) (α : Pl k → Fin n → ℂ) : Prop := ∃ φ : G k n → ℂ, Arcs.InClass α φ ∧ φ ≠ 0 ∧ (∀ z ∈ Z, ∀ g, φ (blockScalarDiagonal n z * g) = φ g) ∧
  (∃ (u : Pl k) (δ ϖ : (u.adicCompletion k)ˣ), (ℓ : 𝓞 k) ∉ u.asIdeal ∧ HasAddCharConductorMaximalIdeal u δ ∧ Unif u ϖ ∧ Eqv u δ ϖ φ) ∧
  ∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v n) φ ∧ ∀ i, eP v (finitePlaceEmbedding v) i φ = 0
variable {k} in
abbrev Test (n ℓ : ℕ) (α : Pl k → Fin n → ℂ) : Prop := TestOn .univ n ℓ α
def Untwist : Prop := ∀ n ≥ 1, ∀ ℓ (α : Pl k → Fin n → ℂ), TestOn {z | ln z = 0} n ℓ α → ∃ s : ℂ, s.re = 0 ∧ Test n ℓ fun v i => Arcs.placeNormNegPow v s * α v i

end GeneralLinearForms.JacquetLanglandsSteinberg
