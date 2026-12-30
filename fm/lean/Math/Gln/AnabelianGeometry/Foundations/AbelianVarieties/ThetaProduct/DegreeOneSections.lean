import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FirstSliceRegular

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductLocalRegularity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem Rg_of_locally_product (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (d g : T.M → Ω)
    (H : ∀ F : Finset T.M, ∃ d1 g1 d2 g2 : T.M → Ω, T.IsRationalPeriodicFunction L d1 g1 ∧ T.IsRationalPeriodicFunction L d2 g2 ∧
      ∀ X ∈ F, (d X ≠ 0 → d1 X ≠ 0 ∧ d2 X ≠ 0) ∧ g X = g1 X * g2 X) : T.IsRationalPeriodicFunction L d g := by
  refine ⟨fun X hX => ⟨?_, fun y hy => ?_, fun σ hσ => ?_⟩, fun s X hs hd => ?_⟩
  · obtain ⟨d1, g1, d2, g2, r1, r2, hF⟩ := H {X}
    obtain ⟨h1, e⟩ := hF X (by simp)
    rw [e]
    exact IntermediateField.mul_mem _ ((r1.1 X (h1 hX).1).1) ((r2.1 X (h1 hX).2).1)
  · obtain ⟨d1, g1, d2, g2, r1, r2, hF⟩ := H {X, X + y}
    obtain ⟨h1, e⟩ := hF X (by simp)
    obtain ⟨-, e'⟩ := hF (X + y) (by simp)
    rw [e, e', (r1.1 X (h1 hX).1).2.1 y hy, (r2.1 X (h1 hX).2).2.1 y hy]
  · obtain ⟨d1, g1, d2, g2, r1, r2, hF⟩ := H {X, σ • X}
    obtain ⟨h1, e⟩ := hF X (by simp)
    obtain ⟨-, e'⟩ := hF (σ • X) (by simp)
    rw [e, e', (r1.1 X (h1 hX).1).2.2 σ hσ, (r2.1 X (h1 hX).2).2.2 σ hσ, map_mul]
  · obtain ⟨d1, g1, d2, g2, r1, r2, hF⟩ := H {X, T.red s X}
    obtain ⟨-, e⟩ := hF X (by simp)
    obtain ⟨h1', e'⟩ := hF (T.red s X) (by simp)
    rw [e, e']
    exact SpecializationComposition.to_mul s (r1.2 s X hs (h1' hd).1) (r2.2 s X hs (h1' hd).2)

theorem dn3 (T : ThetaVarietyData K Ω) (a b c X : T.M) : T.ThetaTranslateProduct ![a, b, c] X = T.ϑ (X + a) * T.ϑ (X + b) * T.ϑ (X + c) := by
  simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_three]

theorem dn2 (T : ThetaVarietyData K Ω) (E : Fin 2 → T.M) (X : T.M) : T.ThetaTranslateProduct E X = T.ϑ (X + E 0) * T.ϑ (X + E 1) := by
  simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two]

theorem fx3 (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {a b c : T.M} (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b)
    (hc : T.IsFixedOverSubfield L c) : ∀ i, T.IsFixedOverSubfield L (![a, b, c] i) := by
  intro i; fin_cases i <;> simpa

theorem mem_degreeOneSections_of_regular (hS0a : S0a) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (L L' : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (hL' : IsAlgClosedFiniteTrdeg L') (hLL : L ≤ L')
    (u : T.M → Ω) (A1 : T.M) (hA1 : T.IsFixedOverSubfield L A1)
    (hyp : ∀ (B1 : T.M) (E1 : Fin 2 → T.M), T.IsFixedOverSubfield L B1 → (∀ i, T.IsFixedOverSubfield L (E1 i)) → ∑ i, E1 i = A1 + B1 →
      T.IsRationalPeriodicFunction L' (T.ThetaTranslateProduct E1) (fun X => u X * T.ϑ (X + B1) / T.ThetaTranslateProduct E1 X)) :
    u ∈ T.LevelOneThetaSections L' A1 := by
  have hk0 : k0 K k Ω ≤ L := ((c0_of p K k Ω hp hU).2.1 L hL).1
  intro B1 hB1 E hE hEs
  apply Rg_of_locally_product
  intro F
  have h1 : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
    intro n hn hd
    rw [Finset.mem_singleton] at hn
    subst hn
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)
  obtain ⟨Z, hZ, hZnz⟩ := hT.o11 F {1} h1
  simp only [Finset.mem_singleton, forall_eq, one_smul] at hZnz
  have hZL : T.IsFixedOverSubfield L Z := ThetaProductFreezeSecond.isRationalPoint_of_le T hk0 hZ
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT L hL
  obtain ⟨E1, hE1f, hE1s, hyp135⟩ := c4 2 (A1 + Z) F le_rfl (ThetaProductFreezeSecond.isRationalPoint_add_of_both T hA1 hZL)
  obtain ⟨-, -, -, cb⟩ := hS0b p K k Ω hp hU h T hT L' hL' 3 (B1 + (A1 + Z)) (T.ThetaTranslateProduct ![B1, E1 0, E1 1])
    (by norm_num) (ThetaProductFreezeSecond.isRationalPoint_add_of_both T hB1 (ThetaProductFreezeSecond.isRationalPoint_of_le T hLL (ThetaProductFreezeSecond.isRationalPoint_add_of_both T hA1 hZL)))
    (by
      obtain ⟨c1, -, -, -⟩ := hS0a p K k Ω hp hU h T hT L' hL'
      have := c1 3 ![B1, E1 0, E1 1] (by norm_num)
        (fx3 T hB1 (ThetaProductFreezeSecond.isRationalPoint_of_le T hLL (hE1f 0)) (ThetaProductFreezeSecond.isRationalPoint_of_le T hLL (hE1f 1)))
      rw [Fin.sum_univ_three] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at this
      rw [add_assoc, ← Fin.sum_univ_two (f := E1), hE1s] at this
      exact this)
  have iota_sec2_eq_coord_inv : T.ThetaTranslateProduct ![Z, E 0, E 1] ∈ T.Sec L' 3 (B1 + (A1 + Z)) := by
    obtain ⟨c1, -, -, -⟩ := hS0a p K k Ω hp hU h T hT L' hL'
    have := c1 3 ![Z, E 0, E 1] (by norm_num) (fx3 T (ThetaProductFreezeSecond.isRationalPoint_of_le T hLL hZL) (hE 0) (hE 1))
    rw [Fin.sum_univ_three] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    have e : Z + E 0 + E 1 = B1 + (A1 + Z) := by
      rw [add_assoc, ← Fin.sum_univ_two (f := E), hEs]; abel
    rw [e] at this
    exact this
  refine ⟨T.ThetaTranslateProduct E1, fun X => u X * T.ϑ (X + Z) / T.ThetaTranslateProduct E1 X, T.ThetaTranslateProduct ![Z, E 0, E 1],
    fun X => T.ThetaTranslateProduct ![B1, E1 0, E1 1] X / T.ThetaTranslateProduct ![Z, E 0, E 1] X,
    hyp Z E1 hZL hE1f hE1s, cb _ iota_sec2_eq_coord_inv, fun X hX => ⟨fun hd => ⟨hyp135 X hX, ?_⟩, ?_⟩⟩
  · rw [dn3]
    rw [dn2] at hd
    have := hZnz X hX
    exact mul_ne_zero (mul_ne_zero this (left_ne_zero_of_mul hd)) (right_ne_zero_of_mul hd)
  · have hz := hZnz X hX
    have he1 := hyp135 X hX
    rw [dn2] at he1
    simp only [dn3, dn2]
    by_cases hd : T.ϑ (X + E 0) * T.ϑ (X + E 1) = 0
    · rcases mul_eq_zero.1 hd with h0 | h0 <;> simp [h0]
    · have h0 := left_ne_zero_of_mul hd
      have h1' := right_ne_zero_of_mul hd
      have a0 := left_ne_zero_of_mul he1
      have a1 := right_ne_zero_of_mul he1
      field_simp

end ThetaProductLocalRegularity

end PadicSections.G.ThetaVarieties
