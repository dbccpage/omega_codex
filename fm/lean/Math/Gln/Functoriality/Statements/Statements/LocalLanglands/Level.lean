import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
open NumberField LocalCorrespondence RamanujanSelberg AutomorphicRepresentation
noncomputable section
namespace WeilDeligneDictionary
def Level (rec : Rec) : Prop := ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n) (φ : Fam F n), π.Cuspidal → π.RecFin rec φ →
  (∀ v (σ : Irr (lf v) n), π.Loc v σ.π → σ.Generic) ∧ ∃ f : Pl F → ℕ, (∀ v, IsCond (φ.fin v) (f v)) ∧ (Function.support f).Finite ∧
    (∃ y ∈ π.V, y ≠ 0 ∧ ∀ v, ∀ k ∈ MirabolicCongruenceSubgroup (lf v) n (f v), rt (finitePlaceEmbedding v k) y = y) ∧
    ∀ y ∈ π.V, y ≠ 0 → ∀ v l, (∀ k ∈ MirabolicCongruenceSubgroup (lf v) n l, rt (finitePlaceEmbedding v k) y = y) → f v ≤ l
def Levels : Prop := ∀ a ε rec, IsLocalLanglandsData a ε rec → Level rec
end WeilDeligneDictionary
