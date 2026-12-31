import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.PlaceDichotomy

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def LiesAtProjectivePoint (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) :
    Option (ClosureConstantField₂ p) → Prop
  | none => 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p))
  | some a => W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1

theorem zz_mem_pointsOfPlaces (p : ℕ) [Fact p.Prime] : HE.ratFuncVariableInClosure (F := ZMod p) ∈ HE.kz (F := ZMod p) p :=
  IntermediateField.algebraMap_mem _ _

theorem closureConstantField_mem_kz (p : ℕ) [Fact p.Prime] (a : ClosureConstantField₂ p) :
    (a : HE.Cl (RatFunc (ZMod p))) ∈ HE.kz (F := ZMod p) p :=
  IntermediateField.subset_adjoin _ _ ((mem_closureConstantField_iff_mem_kSet p a).1 a.2)

theorem mem_iff_mem_of_comap_kz_eq (p : ℕ) [Fact p.Prime] (W W' : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (h : W.comap (HE.kz (F := ZMod p) p).val.toRingHom = W'.comap (HE.kz (F := ZMod p) p).val.toRingHom)
    (y : HE.Cl (RatFunc (ZMod p))) (hy : y ∈ HE.kz (F := ZMod p) p) : y ∈ W ↔ y ∈ W' := by
  have := congrArg (fun U : ValuationSubring (HE.kz (F := ZMod p) p) => (⟨y, hy⟩ : HE.kz (F := ZMod p) p) ∈ U) h
  simpa [ValuationSubring.mem_comap] using this

theorem valuation_lt_one_of_comap_kz_eq (p : ℕ) [Fact p.Prime] (W W' : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (h : W.comap (HE.kz (F := ZMod p) p).val.toRingHom = W'.comap (HE.kz (F := ZMod p) p).val.toRingHom)
    (y : HE.Cl (RatFunc (ZMod p))) (hy : y ∈ HE.kz (F := ZMod p) p) :
    W.valuation y < 1 ↔ W'.valuation y < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    mem_iff_mem_of_comap_kz_eq p W W' h _ (inv_mem hy)]

theorem one_lt_valuation_of_comap_kz_eq (p : ℕ) [Fact p.Prime] (W W' : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (h : W.comap (HE.kz (F := ZMod p) p).val.toRingHom = W'.comap (HE.kz (F := ZMod p) p).val.toRingHom)
    (y : HE.Cl (RatFunc (ZMod p))) (hy : y ∈ HE.kz (F := ZMod p) p) :
    1 < W.valuation y ↔ 1 < W'.valuation y := by
  rw [one_lt_valuation_iff_inv_lt_one, one_lt_valuation_iff_inv_lt_one, valuation_lt_one_of_comap_kz_eq p W W' h _ (inv_mem hy)]

theorem liesAtProjectivePoint_of_comap_kz_eq (p : ℕ) [Fact p.Prime] (W W' : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (h : W.comap (HE.kz (F := ZMod p) p).val.toRingHom = W'.comap (HE.kz (F := ZMod p) p).val.toRingHom)
    (Q : Option (ClosureConstantField₂ p)) (hQ : LiesAtProjectivePoint p W Q) : LiesAtProjectivePoint p W' Q := by
  cases Q with
  | none => exact (one_lt_valuation_of_comap_kz_eq p W W' h _ (zz_mem_pointsOfPlaces p)).1 hQ
  | some a =>
    exact (valuation_lt_one_of_comap_kz_eq p W W' h _ (sub_mem (zz_mem_pointsOfPlaces p) (closureConstantField_mem_kz p a))).1 hQ

theorem exists_liesAtProjectivePoint (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hW : W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ ⊤) : ∃ Q, LiesAtProjectivePoint p W Q := by
  rcases place_dichotomy_of_comap_kz p W hW with h | ⟨a, ha⟩
  · exact ⟨none, h⟩
  · exact ⟨some a, ha⟩

theorem comap_kz_eq_of_liesAtProjectivePoint (p : ℕ) [Fact p.Prime] (W W' : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (Q : Option (ClosureConstantField₂ p)) (hQ : LiesAtProjectivePoint p W Q) (hQ' : LiesAtProjectivePoint p W' Q) :
    W.comap (HE.kz (F := ZMod p) p).val.toRingHom = W'.comap (HE.kz (F := ZMod p) p).val.toRingHom := by
  ext y
  simp only [ValuationSubring.mem_comap]
  refine valuationSubrings_agree_on_kz_of_same_point p W W' ?_ _ y.2
  cases Q with
  | none => exact Or.inr ⟨hQ, hQ'⟩
  | some a => exact Or.inl ⟨a, hQ, hQ'⟩

theorem exists_distinct_points_of_distinct_places (p : ℕ) [Fact p.Prime] (w₀ w₁ : ValuationSubring (HE.kz (F := ZMod p) p))
    (h0 : w₀ ≠ ⊤) (h1 : w₁ ≠ ⊤) (h01 : w₀ ≠ w₁) :
    ∃ Q₀ Q₁ : Option (ClosureConstantField₂ p), Q₀ ≠ Q₁ ∧
      (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₀ → LiesAtProjectivePoint p W Q₀) ∧
      (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₁ → LiesAtProjectivePoint p W Q₁) := by
  have other : ∀ Q : Option (ClosureConstantField₂ p), ∃ Q', Q' ≠ Q := fun Q => by
    cases Q with
    | none => exact ⟨some 0, by simp⟩
    | some a => exact ⟨none, by simp⟩
  by_cases e0 : ∃ W₀ : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W₀.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₀
  · obtain ⟨W₀, hW₀⟩ := e0
    obtain ⟨Q₀, hQ₀⟩ := exists_liesAtProjectivePoint p W₀ (hW₀ ▸ h0)
    have g0 : ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₀ → LiesAtProjectivePoint p W Q₀ :=
      fun W hW => liesAtProjectivePoint_of_comap_kz_eq p W₀ W (hW₀.trans hW.symm) Q₀ hQ₀
    by_cases e1 : ∃ W₁ : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W₁.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₁
    · obtain ⟨W₁, hW₁⟩ := e1
      obtain ⟨Q₁, hQ₁⟩ := exists_liesAtProjectivePoint p W₁ (hW₁ ▸ h1)
      refine ⟨Q₀, Q₁, ?_, g0, fun W hW => liesAtProjectivePoint_of_comap_kz_eq p W₁ W (hW₁.trans hW.symm) Q₁ hQ₁⟩
      rintro rfl
      exact h01 (hW₀.symm.trans ((comap_kz_eq_of_liesAtProjectivePoint p W₀ W₁ Q₀ hQ₀ hQ₁).trans hW₁))
    · obtain ⟨Q₁, hne⟩ := other Q₀
      exact ⟨Q₀, Q₁, hne.symm, g0, fun W hW => absurd ⟨W, hW⟩ e1⟩
  · by_cases e1 : ∃ W₁ : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W₁.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₁
    · obtain ⟨W₁, hW₁⟩ := e1
      obtain ⟨Q₁, hQ₁⟩ := exists_liesAtProjectivePoint p W₁ (hW₁ ▸ h1)
      obtain ⟨Q₀, hne⟩ := other Q₁
      exact ⟨Q₀, Q₁, hne, fun W hW => absurd ⟨W, hW⟩ e0,
        fun W hW => liesAtProjectivePoint_of_comap_kz_eq p W₁ W (hW₁.trans hW.symm) Q₁ hQ₁⟩
    · exact ⟨none, some 0, by simp, fun W hW => absurd ⟨W, hW⟩ e0, fun W hW => absurd ⟨W, hW⟩ e1⟩

end G
end PadicSections
