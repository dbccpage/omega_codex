import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.ConstantsRingHom

open Polynomial

noncomputable section

namespace PadicSections
namespace G
namespace LevelConstantRationalFunctions
open HE ConstantEmbeddingCoefficients

variable {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {D : Datum K} [CharP D.Om p]

def levelConstantsSubfield (m b : ℕ) : Subfield D.Om := LevelCompositumField l D m b ⊓ LevelConstantsFiniteness.constantsSubfield p D

theorem mem_levelConstantsSubfield {m b : ℕ} {c : D.Om} : c ∈ levelConstantsSubfield (p := p) (l := l) (D := D) m b ↔ c ∈ LevelConstants p l D m b :=
  Iff.rfl

theorem cast_mem (m b : ℕ) (a : ZMod p) : ZMod.castHom (dvd_refl p) D.Om a ∈ LevelConstants p l D m b := by
  rw [← mem_levelConstantsSubfield]
  have : ZMod.castHom (dvd_refl p) D.Om a = ((a.val : ℕ) : D.Om) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [this]
  exact natCast_mem _ _

theorem cast_coeff (m b : ℕ) (d : Polynomial (ZMod p)) :
    ∀ i, (d.map (ZMod.castHom (dvd_refl p) D.Om)).coeff i ∈ LevelConstants p l D m b := by
  intro i; rw [coeff_map]; exact cast_mem m b _

theorem cMapE1_C (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (c : D.Om) :
    cMapE1 p D e1 (C c) = C (e1 c) := by
  ext n
  rw [coeff_cMapE1 e1 he1, coeff_C, coeff_C]
  split_ifs <;> simp [e1_zero e1 he1]

omit hp [CharP D.Om p] in
theorem coeff_mem_constants_of_level {m b : ℕ} {f : Polynomial D.Om} (hf : ∀ i, f.coeff i ∈ LevelConstants p l D m b) :
    ∀ i, f.coeff i ∈ algebraicConstants p D := fun i => (hf i).2

theorem enc (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (m b : ℕ) (v : RatFuncZModClosure p)
    (hv : v ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' LevelConstants p l D m b)) :
    ∃ (f : Polynomial D.Om) (d : Polynomial (ZMod p)), d ≠ 0 ∧ (∀ i, f.coeff i ∈ LevelConstants p l D m b) ∧
      algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) d * v = (cMapE1 p D e1 f).eval (cX p) := by
  have halg : ∀ x ∈ e1 '' LevelConstants p l D m b, IsAlgebraic (RatFunc (ZMod p)) x :=
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hv
  induction hv using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    refine ⟨C c, 1, one_ne_zero, fun i => ?_, ?_⟩
    · rw [coeff_C]; split_ifs
      · exact hc
      · exact (levelConstantsSubfield (p := p) (l := l) (D := D) m b).zero_mem
    · rw [map_one, one_mul, cMapE1_C e1 he1, eval_C]
  | algebraMap r =>
    refine ⟨r.num.map (ZMod.castHom (dvd_refl p) D.Om), r.denom, r.denom_ne_zero,
      cast_coeff m b _, ?_⟩
    rw [eval_map_castHom_eq_algebraMap D e1 he1, IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p),
      IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p) r.num, ← map_mul]
    congr 1
    have h0 : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero r.denom_ne_zero
    rw [mul_comm]
    exact (eq_div_iff h0).1 (RatFunc.num_div_denom r).symm
  | add x y _ _ hx hy =>
    obtain ⟨f1, d1, hd1, hf1, h1⟩ := hx
    obtain ⟨f2, d2, hd2, hf2, h2⟩ := hy
    have hc1 := cast_coeff (l := l) (D := D) m b d1
    have hc2 := cast_coeff (l := l) (D := D) m b d2
    refine ⟨d2.map (ZMod.castHom (dvd_refl p) D.Om) * f1 + d1.map (ZMod.castHom (dvd_refl p) D.Om) * f2,
      d1 * d2, mul_ne_zero hd1 hd2, fun i => ?_, ?_⟩
    · rw [coeff_add]
      exact (levelConstantsSubfield (p := p) (l := l) (D := D) m b).add_mem (coeff_mul_mem _ _ _ hc2 hf1 i)
        (coeff_mul_mem _ _ _ hc1 hf2 i)
    · have ha := fun i => (coeff_mul_mem _ _ (levelConstantsSubfield (p := p) (l := l) (D := D) m b) hc2 hf1 i).2
      have hb := fun i => (coeff_mul_mem _ _ (levelConstantsSubfield (p := p) (l := l) (D := D) m b) hc1 hf2 i).2
      rw [cMapE1_add e1 he1 _ _ ha hb, cMapE1_mul_of_coeff_mem e1 he1 _ _ (coeff_mem_constants_of_level hc2) (coeff_mem_constants_of_level hf1),
        cMapE1_mul_of_coeff_mem e1 he1 _ _ (coeff_mem_constants_of_level hc1) (coeff_mem_constants_of_level hf2), eval_add, eval_mul, eval_mul,
        eval_map_castHom_eq_algebraMap D e1 he1, eval_map_castHom_eq_algebraMap D e1 he1, ← h1, ← h2, map_mul]
      ring
  | mul x y _ _ hx hy =>
    obtain ⟨f1, d1, hd1, hf1, h1⟩ := hx
    obtain ⟨f2, d2, hd2, hf2, h2⟩ := hy
    refine ⟨f1 * f2, d1 * d2, mul_ne_zero hd1 hd2, coeff_mul_mem _ _ (levelConstantsSubfield (p := p) (l := l) (D := D) m b) hf1 hf2, ?_⟩
    rw [cMapE1_mul_of_coeff_mem e1 he1 _ _ (coeff_mem_constants_of_level hf1) (coeff_mem_constants_of_level hf2), eval_mul, ← h1, ← h2, map_mul]
    ring

end LevelConstantRationalFunctions
end G
end PadicSections

end
