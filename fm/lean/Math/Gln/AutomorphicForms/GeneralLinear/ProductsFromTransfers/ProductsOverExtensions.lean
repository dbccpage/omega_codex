import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound

def St_7a : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N : ℕ) (S₀ : Finset (Pl F)) (S : Finset (Pl K)) (c : Sys K) (D₀ : Sys F), Tri F K → OvN N S₀ → OvN N S →
  Aut S c → Aut S₀ D₀ → IsAutomorphicAtDegreeOnePlaces F S (tn c (res K D₀))
def St_7b : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N : ℕ) (S : Finset (Pl K)) (c d : Sys K), Tri F K → OvN N S → Aut S c → Aut S d → IsAutomorphicAtDegreeOnePlaces F S (tn c d)
def St_8 : Prop := ∀ (F K F' K' : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [Field F'] [NumberField F'] [Field K'] [NumberField K'] [Algebra F F'] [Algebra K K'] [Algebra F' K'] [Algebra F K']
  (m N : ℕ) (S : Finset (Pl K)) (v : Pl K) (c d : Sys K) (B : Multiset (ℝ × Sys K)), IsCyclotomicSquare {m} F K F' K' → ProductsExactOffLevelPlaces F → Tri F' K' → StF K K' → StF F K' → OvN N S → v ∉ S → m + 1 = Ideal.absNorm v.asIdeal →
  Aut S c → Aut S d → IsSum satakeSystemTheory S B → (∀ u ∉ S, HasResidueDegreeOne F u → ev B u = tn c d u) → ev B v = tn c d v
def St_gen : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Tri F K →
  (∀ m : ℕ, m ≠ 0 → ∃ (F' : Type) (_ : Field F') (_ : NumberField F') (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra F F') (_ : Algebra K K') (_ : Algebra F' K') (_ : Algebra F K'),
    IsCyclotomicSquare {m} F K F' K' ∧ Tri F' K' ∧ StF K K' ∧ StF F K') → ProductsExactOffLevelPlaces K
def St_tri : Prop := ∀ d ≤ 4, TransfersAlongSteps d → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], IsSolubleOrLowDegreeStep d F K → ProductsExactOffLevelPlaces F → Tri F K
def CyP : NumberFieldClass := fun k _ _ => ∀ (T : Set ℕ) (k' : Type) [Field k'] [NumberField k'] [Algebra k k'], IsCyclotomicExtension T k k' → ProductsExactOffLevelPlaces k'
def St_9b : Prop := LiftsAndProducts → ∀ (k : Type) [Field k] [NumberField k], Reach k → CyP k
def St_9s : Prop := ∀ d ≤ 4, TransfersAlongSteps d → ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L], IsSolubleOrLowDegreeStep d k L → CyP k → CyP L
def St_evT : Prop := ∀ C : NumberFieldClass, IsClosedUnderSolubleSteps C → TransfersInClass C → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois ℚ F], ProductsExactOffLevelPlaces F → C K → Tri F K
def St_Wide : Prop := FieldsBelow.LastWide
def St_Ev : Prop := FieldsBelow.LastEv

end GeneralLinearForms.ProductsFromTransfers
