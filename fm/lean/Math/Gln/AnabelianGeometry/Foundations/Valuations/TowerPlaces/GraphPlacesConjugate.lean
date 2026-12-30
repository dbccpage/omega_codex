import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.GaloisConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.GraphPlaceUnique
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem congruent_tower_places_conjugate {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA]
    [Algebra F AA] {l : ℕ} (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) {S : Set (HPlace k L)}
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (xi : twT k L A l S →+* A) (W W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S))
    (hW : ∀ y, W.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1)
    (hW' : ∀ y, W'.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1) :
    ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
      ∀ m, j m ∈ W'.1 ↔ m ∈ W.1 := by
  have : IsGalois F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := tower_isGalois A F AA l _
  have : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  set αA : A →+* twT A F AA l (ConstantAndGenericPlaces k L A F S) := (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).comp (algebraMap A F)
  have hF : ∀ f : F, algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) f ∈ W.1 ↔ algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) f ∈ W'.1 := by
    have hP : ∀ (V : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)),
        (∀ y, V.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1) →
        ∀ c : L, (V.1.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)))).valuation
          (algebraMap L F c - algebraMap A F ((xi.comp (algebraMap L (twT k L A l S))) c)) < 1 := by
      intro V hV c
      rw [← valuation_map_lt_one_iff_of_comap_eq₃ (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) rfl, map_sub, ← hio]
      exact hV _
    intro f
    exact places_eq_of_congruent_ringHom hB hAA (xi.comp (algebraMap L (twT k L A l S))) (W.1.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))))
      (W'.1.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)))) (fun a => W.2.2 a) (fun a => W'.2.2 a) (hP W hW) (hP W' hW') f
  exact exists_algEquiv_of_congruent_places io hio αA (fun a => ⟨_, rfl⟩) xi W.1 W'.1 (fun a => W.2.2 a)
    (fun a => W'.2.2 a) hW hW' hF

end G
end PadicSections
