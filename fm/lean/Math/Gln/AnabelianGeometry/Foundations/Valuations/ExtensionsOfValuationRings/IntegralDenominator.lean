import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace IntegralClosureFractions

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
theorem tail_gen_mem (V : ValuationSubring F) (x : F') (n k j : ℕ) (hj : j < n) :
    x ^ ((j : ℤ) - k) ∈ Submodule.span V (Set.range fun j : Fin n => x ^ ((j : ℤ) - k)) :=
  Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem smul_mem_aux (V : ValuationSubring F) (N : Submodule V F') (b : F) (hb : b ∈ V) (y : F')
    (hy : y ∈ N) : algebraMap F F' b * y ∈ N := by
  have : algebraMap F F' b * y = (⟨b, hb⟩ : V) • y := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply V F F']; rfl
  rw [this]; exact N.smul_mem _ hy

theorem tail_int (V : ValuationSubring F) (x : F') (hx : x ≠ 0) (n : ℕ)
    (β : ℕ → F) (hβ : ∀ i, β i ∈ V)
    (hP : ∑ i ∈ Finset.range (n+1), algebraMap F F' (β i) * x ^ i = 0) (k : ℕ) (hk : k ≤ n) :
    IsIntegral V (∑ i ∈ Finset.Ico k (n+1), algebraMap F F' (β i) * x ^ ((i:ℤ) - k)) := by
  set c := ∑ i ∈ Finset.Ico k (n+1), algebraMap F F' (β i) * x ^ ((i:ℤ) - k) with hcdef
  have hc2 : c = - ∑ i ∈ Finset.range k, algebraMap F F' (β i) * x ^ ((i:ℤ) - k) := by
    have h0 : ∑ i ∈ Finset.range (n+1), algebraMap F F' (β i) * x ^ ((i:ℤ) - k) = 0 := by
      have : ∀ i, algebraMap F F' (β i) * x ^ ((i:ℤ) - k) =
          (algebraMap F F' (β i) * x ^ i) * x ^ (-(k:ℤ)) := by
        intro i
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hx, sub_eq_add_neg]
      simp_rw [this, ← Finset.sum_mul, hP, zero_mul]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ n + 1)] at h0
    rw [hcdef]; linear_combination h0
  rcases Nat.lt_or_ge k n with hkn | hkn
  · set N := Submodule.span V (Set.range fun j : Fin n => x ^ ((j : ℤ) - k)) with hN
    have hmem : ∀ j : ℕ, j < n → c * x ^ ((j : ℤ) - k) ∈ N := by
      intro j hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [hcdef, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [mul_assoc, ← zpow_add₀ hx]
        have : ((i:ℤ) - k) + ((j:ℤ) - k) = ((i + j - k : ℕ) : ℤ) - k := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]
        exact smul_mem_aux V N _ (hβ i) _ (tail_gen_mem V x n k _ (by omega))
      · rw [hc2, neg_mul, Finset.sum_mul]
        refine N.neg_mem (Submodule.sum_mem _ fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [mul_assoc, ← zpow_add₀ hx]
        have : ((i:ℤ) - k) + ((j:ℤ) - k) = ((i + j - k : ℕ) : ℤ) - k := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]
        exact smul_mem_aux V N _ (hβ i) _ (tail_gen_mem V x n k _ (by omega))
    have key : N ≤ N.comap (LinearMap.mulLeft V c) := by
      rw [hN, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hmem j j.2
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) c
      (fun y hy => key hy)
    intro hbot
    have h1 : x ^ ((k : ℤ) - k) ∈ N := tail_gen_mem V x n k k hkn
    rw [hbot, sub_self, zpow_zero, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · have hkn' : k = n := le_antisymm hk hkn
    subst hkn'
    have : c = algebraMap V F' ⟨β k, hβ k⟩ := by
      rw [hcdef, Nat.Ico_succ_singleton, Finset.sum_singleton, sub_self, zpow_zero, mul_one,
        IsScalarTower.algebraMap_apply V F F']; rfl
    rw [this]; exact isIntegral_algebraMap

theorem cmp_le (V : ValuationSubring F) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (b : F) :
    W.valuation (algebraMap F F' b) ≤ 1 ↔ V.valuation b ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hW,
    ValuationSubring.mem_comap]

theorem cmp_lt (V : ValuationSubring F) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (b : F) :
    W.valuation (algebraMap F F' b) < 1 ↔ V.valuation b < 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hb' : algebraMap F F' b ≠ 0 := (map_ne_zero _).2 hb
  have e1 : V.valuation b < 1 ↔ ¬ V.valuation b⁻¹ ≤ 1 := by
    rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hb), inv_inv]
  have e2 : W.valuation (algebraMap F F' b) < 1 ↔ ¬ W.valuation (algebraMap F F' b⁻¹) ≤ 1 := by
    rw [map_inv₀ (algebraMap F F'), not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hb'), inv_inv]
  rw [e1, e2, cmp_le V W hW]

theorem cmp_eq (V : ValuationSubring F) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (b : F) :
    W.valuation (algebraMap F F' b) = 1 ↔ V.valuation b = 1 := by
  have h1 := cmp_le V W hW b
  have h2 := cmp_lt V W hW b
  refine ⟨fun h => le_antisymm (h1.1 h.le) (not_lt.1 fun h' => ?_),
    fun h => le_antisymm (h1.2 h.le) (not_lt.1 fun h' => ?_)⟩
  · exact (lt_irrefl (1 : _)) (h ▸ h2.2 h')
  · exact (lt_irrefl (1 : _)) (h ▸ h2.1 h')


theorem frac (V : ValuationSubring F) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (x : F') (halg : IsAlgebraic F x) (hx : x ∈ W) :
    ∃ s : F', IsIntegral V s ∧ IsIntegral V (s * x) ∧ W.valuation s = 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨1, isIntegral_one, by simpa using isIntegral_zero, by simp⟩
  obtain ⟨p, hp0, hpx⟩ := halg
  set n := p.natDegree
  have hP0 : ∑ i ∈ Finset.range (n+1), algebraMap F F' (p.coeff i) * x ^ i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpx
    simpa [Algebra.smul_def] using hpx
  obtain ⟨j, hjmem, hjmax⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => V.valuation (p.coeff i)) ⟨n, Finset.self_mem_range_succ n⟩
  set a := p.coeff j
  have ha : a ≠ 0 := by
    intro h0
    have := hjmax n (Finset.self_mem_range_succ n)
    rw [show V.valuation a = 0 by simp [h0]] at this
    have hlc : p.coeff n ≠ 0 := by simpa [n] using hp0
    exact hlc ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hva : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  set β : ℕ → F := fun i => p.coeff i / a with hβdef
  have hβ : ∀ i, β i ∈ V := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff]
    by_cases hi : i ∈ Finset.range (n+1)
    · rw [hβdef, map_div₀]
      exact div_le_one_of_le₀ (hjmax i hi) zero_le
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)
      simp [hβdef, this]
  have hP : ∑ i ∈ Finset.range (n+1), algebraMap F F' (β i) * x ^ i = 0 := by
    have : ∀ i, algebraMap F F' (β i) * x ^ i =
        (algebraMap F F' a)⁻¹ * (algebraMap F F' (p.coeff i) * x ^ i) := by
      intro i; rw [hβdef]; simp only [map_div₀]; ring
    simp_rw [this, ← Finset.mul_sum, hP0, mul_zero]
  set S := (Finset.range (n+1)).filter (fun i => V.valuation (β i) = 1)
  have hjS : j ∈ S := by
    rw [Finset.mem_filter]; refine ⟨hjmem, ?_⟩
    simp [hβdef, a, div_self ha]
  set m := S.max' ⟨j, hjS⟩
  have hmS : m ∈ S := S.max'_mem _
  have hmn : m ≤ n := by
    have := (Finset.mem_filter.1 hmS).1; simp at this; omega
  have hm1 : V.valuation (β m) = 1 := (Finset.mem_filter.1 hmS).2
  have hgt : ∀ i, m < i → V.valuation (β i) < 1 := by
    intro i hi
    refine lt_of_le_of_ne ((ValuationSubring.valuation_le_one_iff _ _).2 (hβ i)) fun h => ?_
    by_cases hin : i ∈ Finset.range (n+1)
    · have := S.le_max' i (Finset.mem_filter.2 ⟨hin, h⟩); omega
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hin; omega)
      simp [hβdef, this] at h
  set A := ∑ i ∈ Finset.Ico m (n+1), algebraMap F F' (β i) * x ^ ((i:ℤ) - m) with hAdef
  have hAint : IsIntegral V A := tail_int V x hx0 n β hβ hP m hmn
  have hAv : W.valuation A = 1 := by
    rw [hAdef, Finset.sum_eq_sum_Ico_succ_bot (by omega), sub_self, zpow_zero, mul_one]
    have hu : W.valuation (algebraMap F F' (β m)) = 1 := (cmp_eq V W hW _).2 hm1
    rw [Valuation.map_add_eq_of_lt_left, hu]
    rw [hu]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have : ((i:ℤ) - m) = ((i - m : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]
    rw [this, zpow_natCast, map_mul]
    have h1 : W.valuation (algebraMap F F' (β i)) < 1 := (cmp_lt V W hW _).2 (hgt i (by omega))
    have h2 : W.valuation (x ^ (i - m)) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (W.pow_mem hx _)
    exact mul_lt_one_of_lt_of_le h1 h2
  refine ⟨A, hAint, ?_, hAv⟩
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exfalso
      have : A = 0 := by
        rw [hAdef, h0, ← Finset.range_eq_Ico, ← hP]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_zero, sub_zero, zpow_natCast]
      rw [this, map_zero] at hAv; exact zero_ne_one hAv
    · exact ⟨m - 1, by omega⟩
  have hc := tail_int V x hx0 n β hβ hP m' (by omega)
  have hsplit : ∑ i ∈ Finset.Ico m' (n+1), algebraMap F F' (β i) * x ^ ((i:ℤ) - m') =
      algebraMap F F' (β m') + A * x := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), sub_self, zpow_zero, mul_one, hAdef,
      Finset.sum_mul, ← hm']
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, ← zpow_add_one₀ hx0]
    congr 2; rw [hm']; push_cast; ring
  rw [hsplit] at hc
  have hb : IsIntegral V (algebraMap F F' (β m')) := by
    have : algebraMap F F' (β m') = algebraMap V F' ⟨β m', hβ m'⟩ := by
      rw [IsScalarTower.algebraMap_apply V F F']; rfl
    rw [this]; exact isIntegral_algebraMap
  have := hc.sub hb
  simpa using this

end IntegralClosureFractions
end G
end PadicSections
