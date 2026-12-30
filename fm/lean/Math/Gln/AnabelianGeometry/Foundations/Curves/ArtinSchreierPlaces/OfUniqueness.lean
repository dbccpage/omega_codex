import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Weight
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.AffineExistence
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.AffineCentre
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityUniqueness

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def ArtinSchreierAffinePlaceUnique : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (f : k[X]),
    0 < f.natDegree → ¬ p ∣ f.natDegree →
  ∀ (Y : Type) [Field Y] [Algebra k Y] (z y : Y), Transcendental k z →
    y ^ p - y = aeval z f →
    (∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y)) →
    ∀ a b : k, b ^ p - b = f.eval a → ∀ V W : B.HPlace k Y,
      (V.1.valuation (z - algebraMap k Y a) < 1 ∧ V.1.valuation (y - algebraMap k Y b) < 1) →
      (W.1.valuation (z - algebraMap k Y a) < 1 ∧ W.1.valuation (y - algebraMap k Y b) < 1) →
      V = W

theorem artinSchreier_places_of_affine_unique (hU : ArtinSchreierAffinePlaceUnique) : ArtinSchreierPlaces := by
  intro p hp k _ _ _ f hf hpd Y _ _ z y hz hrel hgen
  have hind : ∀ R : k[X][X], R.natDegree < p → BivariateAeval z y R = 0 → R = 0 := by
    obtain ⟨V, hV⟩ := exists_place_notMem_of_transcendental z hz
    exact fun R hR h0 => eq_zero_of_bivariateAeval_eq_zero_of_natDegree_lt p hp f hf hpd z y hz hrel V hV R hR h0
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨V, hV⟩ := exists_place_at_artinSchreier_affine_point p hp.two_le f z y hz hrel hind a b hab
    exact ⟨V, hV, fun W hW => hU p hp k f hf hpd Y z y hz hrel hgen a b hab W V hW hV⟩
  · intro V hzV
    exact exists_affine_centre_artinSchreier_place p hp.two_le f z y hrel hgen V hzV
  · obtain ⟨V, hV⟩ := exists_place_notMem_of_transcendental z hz
    exact ⟨V, hV, fun W hW => artinSchreier_place_at_infinity_unique p hp f hf hpd z y hrel hgen W V hW hV⟩

end G
end PadicSections
