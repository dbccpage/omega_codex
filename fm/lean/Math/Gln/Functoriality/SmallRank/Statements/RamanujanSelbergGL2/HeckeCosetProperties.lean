import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.ModerateGrowth
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace GT
def ArchFiniteFactorInclusions : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : Fin 2),
  (∀ h, ((jArch (F := F) h).val a b).1 = h.val a b ∧ ((jArch h).val a b).2 = (1 : Matrix _ _ _) a b) ∧
  ∀ k, ((jAf (F := F) k).val a b).2 = k.val a b ∧ ((jAf k).val a b).1 = (1 : Matrix _ _ _) a b
def BoundedCuspFormsModerateGrowth : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ φ : G F → ℂ, IsCusp φ → IsOpen {k | ∀ g, φ (g * jAf k) = φ g} → IsCuspMod φ) ∧ ∃ φ : G F → ℂ, IsCusp φ ∧ IsCuspMod φ
def HeckeCosetRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)),
  (∃ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) ∧
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
    let K := (GeneralLinearGroup.map (n := Fin 2) (v.adicCompletionIntegers F).subtype).range
    let r : Option (𝓞 F ⧸ v.asIdeal) → GL (Fin 2) (v.adicCompletion F) := fun i =>
      i.elim (diag 1 ϖ) fun b => n (algebraMap (𝓞 F) _ b.out) * diag ϖ 1
    ∀ g, ((∃ k ∈ K, ∃ k' ∈ K, g = k * diag ϖ 1 * k') ↔ ∃ i, (r i)⁻¹ * g ∈ K) ∧
      ∀ i j, (r i)⁻¹ * r j ∈ K → i = j
def HeckeUNonzeroEigenvalues : Prop := ∀ (F : Type) [Field F] [NumberField F], ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → ∃ (φ : G F → ℂ) (a : ℂ), IsCusp φ ∧
    IsOpen {k | ∀ g, φ (g * jFin v k) = φ g} ∧ (∀ (x : v.adicCompletionIntegers F) g, φ (g * jFin v (n x.val)) = φ g) ∧
    (∀ g, heckeU v ϖ φ g = a * φ g) ∧ a ≠ 0
end GT
