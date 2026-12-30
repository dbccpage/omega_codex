import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PrincipalUnits

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_of_isUnif₁₇ {V : B.HPlace ka K} {t s : K} (ht : B.IsUnif V t) (hs : B.IsUnif V s) :
    V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

theorem residue_eq_iff_valuation_sub_lt_one₅ (V : B.HPlace ka K) (x y : V.1) :
    IsLocalRing.residue V.1 x = IsLocalRing.residue V.1 y ↔
      V.1.valuation ((x : K) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem resLift_mem (V : B.HPlace ka K) (r : PlaceResidueField ka K V) : resLift V r ∈ V.1 :=
  ((IsLocalRing.residue_surjective r).choose).2

theorem residue_resLift (V : B.HPlace ka K) (r : PlaceResidueField ka K V) :
    IsLocalRing.residue V.1 ⟨resLift V r, resLift_mem V r⟩ = r :=
  (IsLocalRing.residue_surjective r).choose_spec

def residueUnit₂ (V : B.HPlace ka K) (x : K) : (PlaceResidueField ka K V)ˣ :=
  if h : x ∈ V.1 ∧ V.1.valuation x = 1 then
    Units.mk0 (IsLocalRing.residue V.1 ⟨x, h.1⟩) (by
      rw [Ne, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact fun h' => (ne_of_lt h') h.2)
  else 1

theorem valuation_resLift_unit₂ (V : B.HPlace ka K) (u : (PlaceResidueField ka K V)ˣ) :
    V.1.valuation (resLift V (u : PlaceResidueField ka K V)) = 1 := by
  rcases ValuationSubring.valuation_lt_one_or_eq_one V.1
    ⟨resLift V (u : PlaceResidueField ka K V), resLift_mem V _⟩ with h | h
  · exfalso
    have h2 := (ValuationSubring.valuation_lt_one_iff V.1 _).2 h
    rw [← IsLocalRing.residue_eq_zero_iff, residue_resLift] at h2
    exact u.ne_zero h2
  · exact h

theorem resU_of_close (V : B.HPlace ka K) {x : K} (u : (PlaceResidueField ka K V)ˣ)
    (h : V.1.valuation (x - resLift V (u : PlaceResidueField ka K V)) < 1) : residueUnit₂ V x = u := by
  have hl := valuation_resLift_unit₂ V u
  have hx1 : V.1.valuation x = 1 := by
    have : x = (x - resLift V (u : PlaceResidueField ka K V)) + resLift V (u : PlaceResidueField ka K V) := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hl]; exact h), hl]
  have hxm : x ∈ V.1 := (V.1.valuation_le_one_iff x).1 hx1.le
  unfold residueUnit₂
  rw [dif_pos ⟨hxm, hx1⟩]
  ext
  simp only [Units.val_mk0]
  rw [← residue_resLift V (u : PlaceResidueField ka K V), residue_eq_iff_valuation_sub_lt_one₅]
  exact h

theorem close_resU (V : B.HPlace ka K) {x : K} (hx : V.1.valuation x = 1) :
    V.1.valuation (x - resLift V (residueUnit₂ V x : PlaceResidueField ka K V)) < 1 := by
  have hxm : x ∈ V.1 := (V.1.valuation_le_one_iff x).1 hx.le
  have : (residueUnit₂ V x : PlaceResidueField ka K V) = IsLocalRing.residue V.1 ⟨x, hxm⟩ := by
    unfold residueUnit₂; rw [dif_pos ⟨hxm, hx⟩]; rfl
  rw [this]
  have h := residue_resLift V (IsLocalRing.residue V.1 ⟨x, hxm⟩)
  exact (residue_eq_iff_valuation_sub_lt_one₅ V ⟨x, hxm⟩ ⟨_, resLift_mem V _⟩).1 h.symm

theorem not_close (V : B.HPlace ka K) {x : K} (hx : V.1.valuation x < 1)
    (u : (PlaceResidueField ka K V)ˣ) : ¬ V.1.valuation (x - resLift V (u : PlaceResidueField ka K V)) < 1 := by
  have hl := valuation_resLift_unit₂ V u
  rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, hl]; exact hx),
    Valuation.map_neg, hl]
  exact lt_irrefl 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
