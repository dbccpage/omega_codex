import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
open NumberField IsDedekindDomain Filter Complex Matrix
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def HasLevel (𝔫 : Ideal (𝓞 F)) (φ : G F n → ℂ) : Prop := ∀ (v : Pl F) (k : GL (Fin n) (v.adicCompletionIntegers F)),
  (∀ i j, (k.val - 1) i j ∈ 𝔫.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F))) →
  ∀ g, φ (g * finitePlaceEmbedding v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g
def size (𝔫 : Ideal (𝓞 F)) (l : (F →+* ℂ) → Multiset ℂ) : ℝ :=
  |(discr F : ℝ)| * Ideal.absNorm 𝔫 * ∏ τ, ((l τ).map fun z => 3 + ‖z‖).prod
def NoZeroNear (c : ℝ) (𝔫 : Ideal (𝓞 F)) (l : (F →+* ℂ) → Multiset ℂ) (a : Pl F → Multiset ℂ) : Prop :=
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re →
    HasProd (fun v : {v : Pl F // ¬ v.asIdeal ∣ 𝔫} => (inverseEulerFactor (a v.1) ((q v.1 : ℂ) ^ (-s)))⁻¹) (L s)) ∧
    ∀ β : ℝ, 1 - c / Real.log (size 𝔫 l) < β → L β ≠ 0
def HasLevelSatakeInfinitesimalData (f : Form F) (𝔫 : Ideal (𝓞 F)) (l : (F →+* ℂ) → Multiset ℂ) (a : Pl F → Multiset ℂ) : Prop :=
  𝔫 ≠ ⊥ ∧ HasLevel 𝔫 f.φ ∧ (∀ v : Pl F, ¬ v.asIdeal ∣ 𝔫 → Sat v f.φ (a v)) ∧ (∀ τ, HasInfinitesimalCharacter τ f.φ (l τ)) ∧ ∑ τ, (l τ).sum = 0
end
def NoSiegel : Prop := ∀ n, 2 ≤ n → ∃ c > 0, ForallTotallyRealOrCM fun F _ _ => ∀ (f : Form F) 𝔫 l a, f.n = n → HasLevelSatakeInfinitesimalData f 𝔫 l a →
  (∀ v : Pl F, ¬ v.asIdeal ∣ 𝔫 → ∀ z ∈ a v, ‖z‖ = 1) → NoZeroNear c 𝔫 l a
def NoSiegelZeroRankLeSix : Prop := ∃ c > 0, ForallTotallyRealOrCM fun F _ _ => ∀ (f : Form F) 𝔫 l a, 2 ≤ f.n → f.n ≤ 6 → HasLevelSatakeInfinitesimalData f 𝔫 l a →
  NoZeroNear c 𝔫 l a
end CyclicBaseChange
