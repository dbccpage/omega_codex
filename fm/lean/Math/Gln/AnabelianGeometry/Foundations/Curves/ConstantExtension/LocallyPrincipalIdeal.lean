import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ResidueEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ValuationRingInclusion

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial

section gen
variable {F : Type} [Field F]

def MemMulLocalizationUnder (V : ValuationSubring F) (B : Subring F) (u x : F) : Prop :=
  ∃ s ∈ B, ¬ V.valuation s < 1 ∧ ∃ a ∈ B, s * x = u * a

variable {V : ValuationSubring F} {B : Subring F} {u : F}

theorem memMulLocalizationUnder_zero : MemMulLocalizationUnder V B u 0 := ⟨1, B.one_mem, by simp, 0, B.zero_mem, by simp⟩

theorem memMulLocalizationUnder_add {x y : F} (hx : MemMulLocalizationUnder V B u x) (hy : MemMulLocalizationUnder V B u y) :
    MemMulLocalizationUnder V B u (x + y) := by
  obtain ⟨s, hs, hsv, a, ha, h⟩ := hx
  obtain ⟨s', hs', hsv', a', ha', h'⟩ := hy
  refine ⟨s * s', B.mul_mem hs hs', ?_, s' * a + s * a',
    B.add_mem (B.mul_mem hs' ha) (B.mul_mem hs ha'), ?_⟩
  · rw [map_mul, not_lt]; exact one_le_mul (not_lt.1 hsv) (not_lt.1 hsv')
  · linear_combination s' * h + s * h'

theorem memMulLocalizationUnder_mul_left {x b : F} (hb : b ∈ B) (hx : MemMulLocalizationUnder V B u x) :
    MemMulLocalizationUnder V B u (b * x) := by
  obtain ⟨s, hs, hsv, a, ha, h⟩ := hx
  exact ⟨s, hs, hsv, b * a, B.mul_mem hb ha, by linear_combination b * h⟩

theorem memMulLocalizationUnder_sub {x y : F} (hx : MemMulLocalizationUnder V B u x) (hy : MemMulLocalizationUnder V B u y) :
    MemMulLocalizationUnder V B u (x - y) := by
  have := memMulLocalizationUnder_add hx (memMulLocalizationUnder_mul_left (B.neg_mem B.one_mem) hy)
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

theorem memMulLocalizationUnder_sum (s : Finset ℕ) (f : ℕ → F) (h : ∀ i ∈ s, MemMulLocalizationUnder V B u (f i)) :
    MemMulLocalizationUnder V B u (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memMulLocalizationUnder_zero : MemMulLocalizationUnder V B u 0)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact memMulLocalizationUnder_add (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_lt_one_of_memMulLocalizationUnder (hBV : ∀ b ∈ B, b ∈ V) (hu1 : V.valuation u < 1) {x : F}
    (hx : MemMulLocalizationUnder V B u x) : V.valuation x < 1 := by
  obtain ⟨s, hs, hsv, a, ha, h⟩ := hx
  have h1 : V.valuation s * V.valuation x = V.valuation u * V.valuation a := by
    rw [← map_mul, ← map_mul, h]
  have hs1 : V.valuation s = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).2 (hBV s hs)) (not_lt.1 hsv)
  rw [hs1, one_mul] at h1
  rw [h1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (hBV a ha))) hu1

end gen

def ConstantCompositumSubring (KK F1 F : Type) [Field KK] [Field F1] [Field F] [Algebra KK F] [Algebra F1 F] :
    Subring F :=
  (Algebra.adjoin KK (Set.range (algebraMap F1 F))).toSubring

section model
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem algebraMap_mem_constantCompositumSubring (a : F1) : algebraMap F1 F a ∈ ConstantCompositumSubring KK F1 F :=
  Algebra.subset_adjoin ⟨a, rfl⟩

theorem const_mem_constantCompositumSubring (c : KK) : algebraMap KK F c ∈ ConstantCompositumSubring KK F1 F :=
  Subalgebra.algebraMap_mem _ c

theorem aeval_mem_constantCompositumSubring (p : KK[X]) {x : F} (hx : x ∈ ConstantCompositumSubring KK F1 F) :
    aeval x p ∈ ConstantCompositumSubring KK F1 F := by
  have := aeval_subalgebra_coe p (Algebra.adjoin KK (Set.range (algebraMap F1 F))) ⟨x, hx⟩
  show aeval x p ∈ (Algebra.adjoin KK (Set.range (algebraMap F1 F)))
  rw [← this]; exact SetLike.coe_mem _

theorem compositumRingIdeal_unitF (V : HPlace KK F) (hV : Off (F1 := F1) V) {a : F1} (ha : a ≠ 0) :
    ¬ V.1.valuation (algebraMap F1 F a) < 1 :=
  not_valuation_lt_one_of_inv_mem V.1 ((_root_.map_ne_zero _).2 ha) (by rw [← map_inv₀]; exact hV _)

theorem compositumRingIdeal_K0 (V : HPlace KK F) (hV : Off (F1 := F1) V) (ι : F1 →ₐ[k1] KK) (t : F1)
    {g : F1} (hg : g ∈ IntermediateField.adjoin k1 ({t} : Set F1)) :
    MemMulLocalizationUnder V.1 (ConstantCompositumSubring KK F1 F) (algebraMap F1 F t - algebraMap KK F (ι t))
      (algebraMap F1 F g - algebraMap KK F (ι g)) := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k1) g).1 hg
  by_cases hQ : aeval t q = 0
  · rw [hQ, div_zero]; simp only [map_zero, sub_zero]; exact memMulLocalizationUnder_zero
  set g := aeval t p / aeval t q with hgd
  set h : KK[X] := p.map (algebraMap k1 KK) - C (ι g) * q.map (algebraMap k1 KK) with hh
  have hroot : h.IsRoot (ι t) := by
    rw [IsRoot, hh, eval_sub, eval_mul, eval_C, eval_map_algebraMap, eval_map_algebraMap,
      aeval_algHom_apply, aeval_algHom_apply, ← map_mul, ← map_sub, hgd,
      div_mul_cancel₀ _ hQ, sub_self, map_zero]
  have hfac := (mul_divByMonic_eq_iff_isRoot).2 hroot
  have hT : aeval (algebraMap F1 F t) h = algebraMap F1 F (aeval t p) -
      algebraMap KK F (ι g) * algebraMap F1 F (aeval t q) := by
    rw [hh, map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap,
      aeval_algebraMap_apply, aeval_algebraMap_apply]
  refine ⟨algebraMap F1 F (aeval t q), algebraMap_mem_constantCompositumSubring _, compositumRingIdeal_unitF V hV hQ,
    aeval (algebraMap F1 F t) (h /ₘ (X - C (ι t))), aeval_mem_constantCompositumSubring _ (algebraMap_mem_constantCompositumSubring _), ?_⟩
  have : algebraMap F1 F (aeval t q) * (algebraMap F1 F g - algebraMap KK F (ι g)) =
      aeval (algebraMap F1 F t) h := by
    rw [hT, hgd, map_div₀]; field_simp [(_root_.map_ne_zero (algebraMap F1 F)).2 hQ]
  rw [this]
  conv_lhs => rw [← hfac]
  rw [map_mul, map_sub, aeval_X, aeval_C]

end model

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial

section model2
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem offPlace_bv (V : HPlace KK F) (hV : Off (F1 := F1) V) {b : F}
    (hb : b ∈ ConstantCompositumSubring KK F1 F) : b ∈ V.1 := by
  have hb' : b ∈ Algebra.adjoin KK (Set.range (algebraMap F1 F)) := hb
  clear hb
  induction hb' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hV a
  | algebraMap r => exact V.2.1 r
  | add x y _ _ hx hy => exact V.1.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact V.1.mul_mem _ _ hx hy

theorem compositumRingIdeal_poly (V : HPlace KK F) (hV : Off (F1 := F1) V) (ι : F1 →ₐ[k1] KK) (t : F1)
    (P : F1[X]) (hP : ∀ n, P.coeff n ∈ IntermediateField.adjoin k1 ({t} : Set F1))
    {x : F} (hx : x ∈ ConstantCompositumSubring KK F1 F) :
    MemMulLocalizationUnder V.1 (ConstantCompositumSubring KK F1 F) (algebraMap F1 F t - algebraMap KK F (ι t))
      ((P.map (algebraMap F1 F)).eval x -
        (P.map ((algebraMap KK F).comp (ι : F1 →+* KK))).eval x) := by
  rw [eval_map, eval_map, eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  apply memMulLocalizationUnder_sum
  intro i _
  rw [← sub_mul, mul_comm]
  exact memMulLocalizationUnder_mul_left (Subring.pow_mem _ hx i) (compositumRingIdeal_K0 V hV ι t (hP i))

end model2

end UltralimitFunctionField
end G
end PadicSections
