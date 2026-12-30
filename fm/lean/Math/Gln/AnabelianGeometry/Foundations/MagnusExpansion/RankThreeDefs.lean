import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoAdaptedLetters
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDigitSymbols

namespace PadicSections
namespace MagnusFiltration

open Classical

noncomputable def padicIntRepresentative (p N : ℕ) [Fact p.Prime] (z : ℤ_[p]) : ℤ :=
  ((PadicInt.toZModPow N z).val : ℤ)

def rankThreeLetter (g : ℕ) (hg : 3 ≤ g) : Fin 3 → SL g :=
  ![(⟨1, by omega⟩, true), (⟨1, by omega⟩, false), (⟨2, by omega⟩, true)]

noncomputable def rankThreeSymbolSubgroup (g : ℕ) (hg : 1 ≤ g) : AddSubgroup (IntWordComb (SL g)) :=
  (Finsupp.filterAddHom (fun l : List (SL g) => ¬ SNormal hg l)).ker ⊓
    (Finsupp.applyAddHom ([] : List (SL g))).ker ⊓
    ⨅ (d : ℕ) (_ : 2 ≤ d), ((Finsupp.mapDomain.addMonoidHom
      (fun l : List (SL g) => (l : Multiset (SL g)))).comp
      (Finsupp.filterAddHom (fun l : List (SL g) => l.length = d))).ker

noncomputable def adaptedSymplecticElement (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) : FreeAlgebra ℤ (SL g) :=
  FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false) -
    FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true) +
  ∑ a : SL g, ∑ b : SL g, (if a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩ then 0 else
    padicIntRepresentative p N (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
      κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b))) •
    (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b)

noncomputable def wordCombToFreeAlgebra {X : Type} (s : IntWordComb X) : FreeAlgebra ℤ X :=
  s.sum fun l c => c • freeAlgebraWord l

noncomputable def rankThreeNormalForm (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (e : List (SL g)) : IntWordComb (SL g) :=
  if h : ∃ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) ∧
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g hg κ ∧ b = 0) (freeAlgebraWord e) =
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g hg κ ∧ b = 0) (wordCombToFreeAlgebra s)
  then h.choose else 0

noncomputable def wordNormalFormHom (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) : IntWordComb (SL g) →+ IntWordComb (SL g) :=
  Finsupp.liftAddHom fun e => zmultiplesHom _ (rankThreeNormalForm p N g hg κ e)

noncomputable def s3mulN (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) :
    IntWordComb (SL g) →+ IntWordComb (SL g) →+ IntWordComb (SL g) :=
  Finsupp.liftAddHom fun e => zmultiplesHom _ ((wordNormalFormHom p N g hg κ).comp
    (Finsupp.liftAddHom fun e' => zmultiplesHom _ (Finsupp.single (e ++ e') 1)))

noncomputable def s3leib {X : Type} [Fintype X] (M : Matrix X X ℤ) : IntWordComb X →+ IntWordComb X :=
  Finsupp.liftAddHom fun e => zmultiplesHom _
    (∑ k : Fin e.length, ∑ b : X, Finsupp.single (e.set k b) (M b (e.get k)))

noncomputable def normalFormDerivation (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (M : Matrix (SL g) (SL g) ℤ) :
    IntWordComb (SL g) →+ IntWordComb (SL g) :=
  (wordNormalFormHom p N g hg κ).comp (s3leib M)

noncomputable def s3back (p N g : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) : FreeAlgebra ℤ (SL g) →ₐ[ℤ] FreeAlgebra ℤ (SL g) :=
  FreeAlgebra.lift ℤ fun a => ∑ i, padicIntRepresentative p N (κ.symm (Pi.single a 1) i) • FreeAlgebra.ι ℤ i

noncomputable def symbolModDigits (p g w r : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) {F : Type} [Group F] [TopologicalSpace F]
    (x : SL g → F) (m : ℕ) (f : F) : IntWordComb (SL g) :=
  if h : ∃ s : IntWordComb (SL g), s ∈ rankThreeSymbolSubgroup g hg ∧ s ∈ WordWeightFiltration p (fun _ => w) m ∧
      ∀ φ : F →* (SurfaceWordRing p g w (m + r))ˣ, IsOpen (φ.ker : Set F) →
        (∀ i, ((φ (x i) : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) =
          1 + SurfaceWordRing.mk p g w (m + r) (FreeAlgebra.ι ℤ i)) →
        ((φ f : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) =
          1 + SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra s))
  then h.choose else 0

end MagnusFiltration
end PadicSections
