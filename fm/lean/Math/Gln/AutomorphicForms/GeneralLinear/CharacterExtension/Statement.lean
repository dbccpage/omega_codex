import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Rx
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def St_gr : Prop := ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (g : G), g ≠ 1 →
  ∃ χ : G →* ℂ, Continuous χ ∧ (∀ x, ‖χ x‖ = 1) ∧ χ g ≠ 1
def CompactGroupCharacterExtension : Prop := ∀ (G H : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CommGroup H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] (f : H →* G) (χ : H →* ℂ), Continuous f → Function.Injective f →
  Continuous χ → (∀ x, ‖χ x‖ = 1) → ∃ μ : G →* ℂ, Continuous μ ∧ (∀ x, ‖μ x‖ = 1) ∧ μ.comp f = χ
def lat (k : Type) [Field k] [NumberField k] (T : ℝ) : Subgroup (Ad k)ˣ := (Units.map (algebraMap k (Ad k)).toMonoidHom).range ⊔ Subgroup.zpowers (zr k T)
def LatticeClosedCocompact : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : ℝ), 0 < T → IsClosed (lat k T : Set (Ad k)ˣ) ∧ CompactSpace ((Ad k)ˣ ⧸ lat k T)
def St_inj : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Dat k k'), (∀ (x : Ad k) (y : k'), X.ι x = algebraMap k' _ y → ∃ ξ : k, algebraMap k _ ξ = x) ∧
  ∀ t : ℝ, X.ιu (zr k t) = zr k' (Module.finrank k k' * t)
def IdeleCharacterExtension₂ : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Dat k k') χ, IsChar χ → ∃ μ, IsChar μ ∧ μ.comp X.ιu = χ
def CharacterCuspidalSystem : Prop := ∀ (k : Type) [Field k] [NumberField k] (χ : (Ad k)ˣ →* ℂ), IsChar χ → ∃ (S : Finset (Pl k)) (e : Pl k → ℂ), satakeSystemTheory.Cusp S (ch e) ∧
  ∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)

end GeneralLinearForms.Rx
