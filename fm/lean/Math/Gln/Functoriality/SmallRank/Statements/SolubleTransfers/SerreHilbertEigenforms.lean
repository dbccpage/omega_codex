import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Filter
noncomputable section
namespace SolubleSerreModularity
abbrev AbsoluteGaloisGroupOf₂ (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
abbrev PrimeFieldClosure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
abbrev AlgebraicIntegers₅ := integralClosure ℤ ℂ

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
def IsFrob (v : RamanujanSelberg.Pl F) (σ : AbsoluteGaloisGroupOf₂ F) : Prop := ∃ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime ∧
  P.under (𝓞 F) = v.asIdeal ∧ ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P
def Irred (r : AbsoluteGaloisGroupOf₂ F →* GL (Fin 2) (PrimeFieldClosure p)) : Prop :=
  ∀ W : Submodule (PrimeFieldClosure p) (Fin 2 → PrimeFieldClosure p), (∀ σ, ∀ y ∈ W, (r σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤
def OddRep (r : AbsoluteGaloisGroupOf₂ F →* GL (Fin 2) (PrimeFieldClosure p)) : Prop :=
  ∀ (c : AbsoluteGaloisGroupOf₂ F) (ι : AlgebraicClosure F →+* ℂ), (∀ z, ι (c z) = star (ι z)) → (r c).val.det = -1
def Modular (r : AbsoluteGaloisGroupOf₂ F →* GL (Fin 2) (PrimeFieldClosure p)) : Prop :=
  ∃ (k : ℕ) (f : RamanujanSelberg.Form F) (θ : AlgebraicIntegers₅ →+* PrimeFieldClosure p), 2 ≤ k ∧ f.n = 2 ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {((k : ℂ) - 1) / 2, -(((k : ℂ) - 1) / 2)}) ∧
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∃ (α β : ℂ) (a d : AlgebraicIntegers₅), RamanujanSelberg.Sat v f.φ {α, β} ∧
      (a : ℂ) = ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (k - 1) * (α + β) ∧
      (d : ℂ) = (RamanujanSelberg.q v : ℂ) ^ (k - 1) * (α * β) ∧
      ∀ σ, IsFrob v σ → (r σ).val.trace = θ a ∧ (r σ).val.det = θ d
def SerreSoluble : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : AbsoluteGaloisGroupOf₂ F →* GL (Fin 2) (PrimeFieldClosure p)), IsOpen (r.ker : Set (AbsoluteGaloisGroupOf₂ F)) → Irred r → Group.IsSolvable r.range → OddRep r → Modular r
end SolubleSerreModularity
