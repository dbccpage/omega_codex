import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section
namespace PadicSections
namespace G
namespace MarkedPlacesReduction

open PadicSections.B PadicSections.V TowerReductionParts

theorem ncard_range {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ} (S : Fin n → HPlace K F)
    (h : Function.Injective S) : (Set.range S).ncard = n := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ h, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem c_holds : MarkedPlacesAuxiliaryStatement := by
  intro l n g E F A _ _ _ _ _ O S Fb _ _ R hH
  have hEc : IsAlgClosed E := hH.hE.1
  have hdeg : ∀ i, (S i).deg = 1 := fun i => PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hH.hC.1 (S i)
  choose Sb hSb using fun i => (R.h (S i) (hdeg i)).1
  have hred : ∀ i, R.Gr.RedAt (S i) (Sb i) := fun i => (hSb i).1
  have hinj : Function.Injective Sb := by
    intro i j hij
    apply hH.hC.2.2.1
    apply R.inj (S i) ⟨i, rfl⟩ (S j) ⟨j, rfl⟩ (Sb i) (hred i)
    rw [hij]; exact hred j
  refine ⟨Sb, hred, ?_, ?_⟩
  · ext W
    constructor
    · rintro ⟨P, ⟨i, rfl⟩, hP⟩
      exact ⟨i, ((R.h (S i) (hdeg i)).2 _ _ (hred i) hP)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨S i, ⟨i, rfl⟩, hred i⟩
  · have hgF : IsGenus E F (g : ℤ) := hH.hg ▸ R.Gr.genus_F
    have hgFb : IsGenus (IsLocalRing.ResidueField O) Fb (g : ℤ) := hH.hg ▸ R.Gr.isGenus_reduction
    refine ⟨R.Gr.isFunField_reduction, hgFb, hinj, ⟨Set.finite_range _, fun g' hg' => ?_⟩, inferInstance,
      inferInstance⟩
    have e1 : g' = g := isGenus_unique₁₁ hg' hgFb
    have h2 := hH.hC.2.2.2.1.2 g hgF
    rw [ncard_range S hH.hC.2.2.1] at h2
    rw [ncard_range Sb hinj, e1]
    exact h2

end MarkedPlacesReduction
end G
end PadicSections
