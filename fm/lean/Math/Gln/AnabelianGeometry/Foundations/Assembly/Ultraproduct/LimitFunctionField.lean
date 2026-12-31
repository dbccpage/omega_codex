import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.BoundedDegreeSubfield
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Poles.Main
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.BoundedUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.Main
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.PoleBound
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.Main
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.RiemannRochHypothesis
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionBound

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem ultralimit_function_field (g : ℤ) : PartA (k := k) (L := L) U g := by
  intro hs
  have hF : ∀ i, ElementDegreeSubadditivity (k i) (L i) g := fun i =>
    fdegFacts_of_deg_poleDivisor (K := k i) (F := L i) g (fdeg_eq_deg_poleDivisor (K := k i) (F := L i) g)
  have hF' : ∀ i, _ := fun i => hF i (hs i).1 (hs i).2.1 (hs i).2.2
  obtain ⟨S, hS⟩ := bounded_degree_sequences_subfield (U := U) (g := g) (fun i => (hF' i).1) (fun i => (hF' i).2.1)
    (fun i => (hF' i).2.2.1) (fun i => (hF' i).2.2.2) hs
  obtain ⟨pl, hpl⟩ := limit_places_eq_ultraproduct_places U (places_hypothesis_holds g) (onePole_hypothesis_holds g) (poleBound_hypothesis_holds g)
    (poleCount_hypothesis_holds g) (relation_hypothesis_holds g) (combination_hypothesis_holds g) hs S hS
  have h4 : A4 S pl := limit_riemannRochSpace_eq_ultraproduct (fun i => hasBoundedDegreeUniformizers_of_isGenus (hs i).1 (hs i).2.1 (hs i).2.2)
    (fun i => riemannRochElementDegreeBound_of_isGenus (hs i).1 (hs i).2.1 (hs i).2.2) hs S hS pl hpl
  have : IsAlgClosed (UP U k) := ultraproductAlgClosed_U1 U k (fun i => (hs i).1)
  exact ⟨S, pl, hS, ultralimit_funField_genus_of_riemannRoch placeDegreeOne_holds riemannRochUpperBound_holds riemannRochLargeDegree_holds funFieldHasPlace_holds₂ boundedDegreeMemRiemannRochSpace_holds
    hs hS pl hpl h4, hpl, h4⟩

theorem ultralimit_function_field_picard (g : ℤ) (hs : Std (k := k) (L := L) g) :
    ∃ (S : IntermediateField (UP U k) (UP U L)) (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S),
      (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U ∧ A2 S g ∧ A3 S pl ∧ A4 S pl ∧ U5 g S pl ∧ U5h g S pl := by
  obtain ⟨S, pl, hS, h2, h3, h4⟩ := ultralimit_function_field U g hs
  have h5 : U5 g S pl := PicZeroUltraproduct.picZero_ultraproduct_of_riemannRoch g (riemann_roch_input_of_genus g) S pl h4
  exact ⟨S, pl, hS, h2, h3, h4, h5, torsionCount_U5h g S pl h5⟩

end UltralimitFunctionField
end G
end PadicSections
