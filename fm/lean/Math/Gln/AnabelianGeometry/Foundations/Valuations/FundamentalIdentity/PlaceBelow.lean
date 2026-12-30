import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.Centre

noncomputable section

namespace PadicSections
namespace G
namespace PlaceRestriction₂

open B V IntegralClosureFractions IntegralClosureCenter

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

def res [Algebra.IsAlgebraic F E] (W : HPlace k E) : HPlace k F :=
  ⟨W.1.comap (algebraMap F E), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c,
    fun htop => W.2.2 (by
      rw [eq_top_iff]
      intro x _
      have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
      obtain ⟨p, hpm, hp⟩ := hx
      let e : F →+* (⊤ : ValuationSubring F) :=
        { toFun := fun a => ⟨a, trivial⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hxt : IsIntegral (⊤ : ValuationSubring F) x :=
        ⟨p.map e, hpm.map e, by rw [Polynomial.eval₂_map]; exact hp⟩
      exact int_mem ⊤ W.1 htop hxt)⟩

theorem res_over [Algebra.IsAlgebraic F E] (W : HPlace k E) : PlaceLiesOver₅ W (res (F := F) W) := rfl

omit [Algebra k E] [Algebra F E] [IsScalarTower k F E] in
theorem unif_eq {V : HPlace k F} {t t1 : F} (ht : IsUnif V t) (ht1 : IsUnif V t1) :
    V.1.valuation t = V.1.valuation t1 :=
  le_antisymm (ht1.2 t ht.1) (ht.2 t1 ht1.1)

omit [Algebra k E] [Algebra F E] [IsScalarTower k F E] in
theorem unif_pos {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

omit [Algebra k E] [Algebra F E] [IsScalarTower k F E] in
theorem exp_inj {V : HPlace k F} {t : F} (ht : IsUnif V t) {n n' : ℤ}
    (h : V.1.valuation t ^ n = V.1.valuation t ^ n') : n = n' :=
  zpow_right_injective₀ (unif_pos ht) (ne_of_lt ht.1) h

omit [Algebra k E] [Algebra F E] [IsScalarTower k F E] in
theorem exp_pos {V : HPlace k F} {t : F} (ht : IsUnif V t) {n : ℤ}
    (h : V.1.valuation t ^ n < 1) : 0 < n := by
  by_contra hn
  push Not at hn
  have := (zpow_right_strictAnti₀ (unif_pos ht) ht.1).antitone hn
  simp only [zpow_zero] at this
  exact absurd h (not_lt.2 this)

omit [Algebra k E] [Algebra F E] [IsScalarTower k F E] in
theorem exp_nonneg {V : HPlace k F} {t : F} (ht : IsUnif V t) {n : ℤ}
    (h : V.1.valuation t ^ n ≤ 1) : 0 ≤ n := by
  by_contra hn
  push Not at hn
  have := (zpow_right_strictAnti₀ (unif_pos ht) ht.1) hn
  simp only [zpow_zero] at this
  exact absurd h (not_le.2 this)

omit [Algebra k E] [Algebra F E] [IsScalarTower k F E] in
theorem le_one_of_nonneg {V : HPlace k F} {t : F} (ht : IsUnif V t) {n : ℤ}
    (h : 0 ≤ n) : V.1.valuation t ^ n ≤ 1 := by
  have := (zpow_right_strictAnti₀ (unif_pos ht) ht.1).antitone h
  simpa using this

end PlaceRestriction₂
end G
end PadicSections
