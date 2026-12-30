import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.InducedSystemPowerSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem psum_nth (f m : ℕ) (hf : 0 < f) (hm : 0 < m) (z : ℂ) :
    ((Polynomial.nthRoots f z).map (· ^ m)).sum = if f ∣ m then (f : ℂ) * z ^ (m / f) else 0 := by
  by_cases hz : z = 0
  · subst hz
    rw [Polynomial.nthRoots_zero_right, Multiset.map_replicate, Multiset.sum_replicate, zero_pow hm.ne', smul_zero]
    split_ifs with hd
    · have : 0 < m / f := Nat.div_pos (Nat.le_of_dvd hm hd) hf
      rw [zero_pow this.ne', mul_zero]
    · rfl
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z hf
    have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
    set ζ := Complex.exp (2 * Real.pi * Complex.I / f)
    rw [hζ.nthRoots_eq hy, Multiset.map_map]
    change ∑ i ∈ Finset.range f, (ζ ^ i * y) ^ m = _
    have e1 : ∀ i, (ζ ^ i * y) ^ m = (ζ ^ m) ^ i * y ^ m := fun i => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i m]
    simp only [e1, ← Finset.sum_mul]
    split_ifs with hd
    · have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).2 hd
      obtain ⟨r, rfl⟩ := hd
      rw [h1, Nat.mul_div_cancel_left r hf, ← hy, ← pow_mul]
      simp
    · have h1 : ζ ^ m ≠ 1 := fun h => hd ((hζ.pow_eq_one_iff_dvd m).1 h)
      rw [geom_sum_eq h1, ← pow_mul, mul_comm m f, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div, zero_mul]

theorem psum_bind (f m : ℕ) (hf : 0 < f) (hm : 0 < m) (a : Multiset ℂ) :
    ((a.bind (Polynomial.nthRoots f)).map (· ^ m)).sum = if f ∣ m then (f : ℂ) * (a.map (· ^ (m / f))).sum else 0 := by
  induction a using Multiset.induction_on with
  | empty => split_ifs <;> simp
  | cons z a ih =>
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, psum_nth f m hf hm]
    split_ifs <;> simp [mul_add]

theorem sum_map_pow_finset_sum {ι : Type*} (T : Finset ι) (M : ι → Multiset ℂ) (m : ℕ) :
    ((∑ w ∈ T, M w).map (· ^ m)).sum = ∑ w ∈ T, ((M w).map (· ^ m)).sum := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert w T hw ih => rw [Finset.sum_insert hw, Finset.sum_insert hw, Multiset.map_add, Multiset.sum_add, ih]

theorem norm_prod_nth (f : ℕ) (hf : 0 < f) (z : ℂ) : ‖(Polynomial.nthRoots f z).prod‖ = ‖z‖ := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / f)
  rw [hζ.nthRoots_eq hy]
  change ‖∏ i ∈ Finset.range f, ζ ^ i * y‖ = _
  rw [norm_prod]
  simp only [norm_mul, norm_pow, hζ.norm'_eq_one hf.ne', one_pow, one_mul, Finset.prod_const, Finset.card_range]
  rw [← hy, norm_pow]

theorem norm_bind_nth (f : ℕ) (hf : 0 < f) (s : Multiset ℂ) :
    ‖(s.bind (Polynomial.nthRoots f)).prod‖ = ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => rw [Multiset.cons_bind, Multiset.prod_add, Multiset.prod_cons, norm_mul, norm_mul, ih, norm_prod_nth f hf]

theorem summable_of_le_sum_pairwise_disjoint {α β : Type*} (g : α → ℝ) (h : β → ℝ) (F : β → Finset α)
    (hg : ∀ p, 0 ≤ g p) (hs : Summable g) (hF : ∀ b b' p, p ∈ F b → p ∈ F b' → b = b') (h0 : ∀ b, 0 ≤ h b)
    (hle : ∀ b, h b ≤ ∑ p ∈ F b, g p) : Summable h := by
  refine summable_of_sum_le (c := ∑' p, g p) (fun b => h0 b) fun B => ?_
  calc ∑ b ∈ B, h b ≤ ∑ b ∈ B, ∑ p ∈ F b, g p := Finset.sum_le_sum fun b _ => hle b
    _ = ∑ p ∈ B.biUnion F, g p := by
        rw [Finset.sum_biUnion]
        intro b _ b' _ hbb'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp hp'
        exact hbb' (hF b b' p hp hp')
    _ ≤ _ := hs.sum_le_tsum _ (fun p _ => hg p)

theorem cs_bound {ι : Type*} (F : Finset ι) (c x : ι → ℂ) (n : ℕ) (hF : F.card ≤ n) (hc : ∀ i ∈ F, ‖c i‖ ≤ n) :
    ‖∑ i ∈ F, c i * x i‖ ^ 2 ≤ (n : ℝ) ^ 3 * ∑ i ∈ F, ‖x i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ F, c i * x i‖ ≤ ∑ i ∈ F, (n : ℝ) * ‖x i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _))
  have h2 := sq_sum_le_card_mul_sum_sq (s := F) (f := fun i => (n : ℝ) * ‖x i‖)
  have e : ∑ i ∈ F, ((n : ℝ) * ‖x i‖) ^ 2 = (n : ℝ) ^ 2 * ∑ i ∈ F, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ∑ i ∈ F, ‖x i‖ ^ 2 := by positivity
  calc ‖∑ i ∈ F, c i * x i‖ ^ 2 ≤ (∑ i ∈ F, (n : ℝ) * ‖x i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (F.card : ℝ) * ∑ i ∈ F, ((n : ℝ) * ‖x i‖) ^ 2 := h2
    _ = (F.card : ℝ) * ((n : ℝ) ^ 2 * ∑ i ∈ F, ‖x i‖ ^ 2) := by rw [e]
    _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 * ∑ i ∈ F, ‖x i‖ ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hF) h3
    _ = _ := by ring

theorem norm_mul_conj_mul_ofReal (z : ℂ) (r : ℝ) (hr : 0 ≤ r) : ‖z * conj z * (r : ℂ)‖ = ‖z‖ ^ 2 * r := by
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hr, sq]

theorem coe_toPNat_div {f : ℕ} (j : ℕ+) (hf : 0 < f) (hd : f ∣ (j : ℕ)) : ((Nat.toPNat' ((j : ℕ) / f) : ℕ+) : ℕ) = j / f :=
  PNat.toPNat'_coe (Nat.div_pos (Nat.le_of_dvd j.pos hd) hf)

end GeneralLinearForms.GodementJacquet.InducedSystemPowerSums
