import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.Part05

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem below_eq_top_of_eq_top (w : ValuationSubring (Cl K)) (hw : w = ⊤) : below w = ⊤ := by
  subst hw; ext a; simp [below]

theorem frobeniusTranslateValuation_ne_top_and_below {ka : Type} [Field ka] [Algebra ka K] (ph : GK K) (x : B.HPlace ka K)
    (w0 : ValuationSubring (Cl K)) (hw0t : w0 ≠ ⊤) (hb0 : below w0 = x.1) (i : ℕ) :
    frobeniusTranslateValuation ph w0 i ≠ ⊤ ∧ below (frobeniusTranslateValuation ph w0 i) = x.1 :=
  comap_galois_ne_top_and_below_eq x (ph ^ i) w0 hw0t hb0

theorem frobeniusOrbitPlaces_prod {p : ℕ} (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (hK : B.IsFunField ka K) (ph : GK K)
    (hph : ∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka)
    (x : B.HPlace ka K) (w0 : ValuationSubring (Cl K)) (hw0t : w0 ≠ ⊤) (hb0 : below w0 = x.1)
    (hQ : Nat.card (IsLocalRing.ResidueField x.1) = Nat.card ka ^ x.deg)
    (T : Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)))
    (hT : ∀ P, P ∈ T ↔ constantExtensionPlaceOver x P.1)
    (c : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) → Cl K) :
    ∃ Pl : ℕ → (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
      (∀ i, (frobeniusTranslateValuation ph w0 i).comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = (Pl i).1) ∧
      (∀ i, Pl i ∈ T) ∧
      ∏ P ∈ T, c P = ∏ i ∈ Finset.range x.deg, c (Pl i) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have : Algebra.IsAlgebraic (constantExtensionSubfield p K) (Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have hW := frobeniusTranslateValuation_ne_top_and_below ph x w0 hw0t hb0
  let Pl : ℕ → B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) := fun i =>
    PlaceBelowValuation p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) (frobeniusTranslateValuation ph w0 i) (hW i).1
  have hPl : ∀ i, (frobeniusTranslateValuation ph w0 i).comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = (Pl i).1 := fun i =>
    placeBelowValuation_val p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) (frobeniusTranslateValuation ph w0 i) (hW i).1
  have hov : ∀ i, constantExtensionPlaceOver x (Pl i).1 := by
    intro i a
    rw [← hPl i, ValuationSubring.mem_comap, algebraMap_constantExtensionSubfield_apply]
    change algebraMap K (Cl K) a ∈ frobeniusTranslateValuation ph w0 i ↔ a ∈ x.1
    rw [← (hW i).2]
    rfl
  have hmem : ∀ i, Pl i ∈ T := fun i => (hT _).2 (hov i)
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have hfin : Finite (IsLocalRing.ResidueField x.1) :=
    Nat.finite_of_card_ne_zero (by rw [hQ]; positivity)
  have hinj : Set.InjOn Pl (Finset.range x.deg : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hj' : j < x.deg := Finset.mem_range.1 hj
    have heq : ∀ z ∈ constantExtensionSubfield p K, (frobeniusTranslateValuation ph w0 i).valuation z < 1 ↔
        (frobeniusTranslateValuation ph w0 (i + (j - i))).valuation z < 1 := by
      intro z hz
      rw [Nat.add_sub_cancel' hlt.le]
      have h1 := valuation_algebraMap_lt_one_iff_of_comap_eq₃ (hPl i) ⟨z, hz⟩
      have h2 := valuation_algebraMap_lt_one_iff_of_comap_eq₃ (hPl j) ⟨z, hz⟩
      rw [algebraMap_constantExtensionSubfield_apply] at h1 h2
      rw [h1, h2, hij]
    have hle := constantExtension_le hp hK ph hph x w0 i (j - i) (by omega) (hW i).2 (hW i).1 heq hfin
    rw [hQ] at hle
    have := (Nat.pow_le_pow_iff_right hq).1 hle
    omega
  have himg : (Finset.range x.deg).image Pl = T := by
    refine Finset.eq_of_subset_of_card_le (fun P hP => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP; exact hmem i
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have h1 := card_places_above_constantExtension hp hK x T hT
      unfold EigenvalueRatioUnit.placeDegreeLog at h1
      rwa [hQ, Nat.log_pow hq] at h1
  refine ⟨Pl, hPl, hmem, ?_⟩
  rw [← himg, Finset.prod_image hinj]

end FunctionFieldLFunctionRoots
end G
end PadicSections
