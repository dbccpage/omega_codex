import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.Statement
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.ZetaSeriesStatement
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
section
open Complex NumberField
namespace DedekindConjecture.SixExponentials₂

theorem schwarz (r : ℝ) (hr : 0 < r) (w : ℂ) (hw : ‖w‖ ≤ r) (S : Finset ℂ) :
    ∀ (f : ℂ → ℂ) (B : ℝ), Differentiable ℂ f → (∀ s ∈ S, ‖s‖ ≤ r) → (∀ s ∈ S, f s = 0) →
      (∀ z, ‖z‖ = 5 * r → ‖f z‖ ≤ B) → ‖f w‖ * 2 ^ S.card ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro f B hf _ _ hB
    simp only [Finset.card_empty, pow_zero, mul_one]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 (5 * r))
      Metric.isBounded_ball hf.diffContOnCl ?_ ?_
    · intro z hz
      rw [frontier_ball _ (by positivity)] at hz
      exact hB z (by simpa using hz)
    · apply subset_closure
      simp only [Metric.mem_ball, dist_zero_right]
      linarith
  | insert s S hs ih =>
    intro f B hf hS h0 hB
    have hs0 : f s = 0 := h0 s (by simp)
    have hsr : ‖s‖ ≤ r := hS s (by simp)
    have key : ∀ z, f z = (z - s) * dslope f s z := fun z => by
      have := sub_smul_dslope f s z
      rw [hs0, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hg : Differentiable ℂ (dslope f s) := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn
    have h1 := ih (dslope f s) (B / (4 * r)) hg (fun t ht => hS t (by simp [ht]))
      (fun t ht => by
        have h := key t
        rw [h0 t (by simp [ht])] at h
        have : t - s ≠ 0 := sub_ne_zero.2 (fun e => hs (e ▸ ht))
        exact (mul_eq_zero.1 h.symm).resolve_left this)
      (fun z hz => by
        rw [le_div_iff₀ (by positivity)]
        have h := hB z hz
        rw [key z, norm_mul] at h
        have : 4 * r ≤ ‖z - s‖ := by linarith [norm_sub_norm_le z s]
        nlinarith [norm_nonneg (dslope f s z)])
    rw [le_div_iff₀ (by positivity)] at h1
    rw [Finset.card_insert_of_notMem hs, key w, norm_mul, pow_succ]
    have h2 : ‖w - s‖ ≤ 2 * r := by linarith [norm_sub_le w s]
    have h3 : 0 ≤ ‖dslope f s w‖ * 2 ^ S.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]

noncomputable def chr (y : Fin 2 → ℂ) (t : ℂ) : Multiplicative (Fin 2 → ℕ) →* ℂ where
  toFun m := exp (t * ∑ j, ((Multiplicative.toAdd m) j : ℂ) * y j)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, mul_add,
      Complex.exp_add]

theorem chr_inj (y : Fin 2 → ℂ) (hy : LinearIndependent ℚ y) : Function.Injective (chr y) := by
  intro t u h
  have h0 := DFunLike.congr_fun h (Multiplicative.ofAdd ![1, 0])
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd ![0, 1])
  simp only [chr, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
    add_zero, zero_add] at h0 h1
  obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  by_contra hne
  have hd : t - u ≠ 0 := sub_ne_zero.2 hne
  have e : (b : ℂ) * y 0 - a * y 1 = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination (b : ℂ) * ha - (a : ℂ) * hb
  have := Fintype.linearIndependent_iff.1 hy ![(b : ℚ), -(a : ℚ)] (by
    simp [Fin.sum_univ_two, Rat.smul_def]; linear_combination e) 1
  have ha0 : a = 0 := by simpa using this
  have : y 0 = 0 := by
    apply mul_left_cancel₀ hd
    rw [ha0] at ha
    push_cast at ha
    linear_combination ha
  exact hy.ne_zero 0 this

theorem exists_exponentialSum_ne_zero {ι : Type*} [Fintype ι] (y : Fin 2 → ℂ) (hy : LinearIndependent ℚ y)
    (t : ι → ℂ) (ht : Function.Injective t) (c : ι → ℂ) (hc : c ≠ 0) :
    ∃ m : Fin 2 → ℕ, ∑ l, c l * exp (t l * ∑ j, (m j : ℂ) * y j) ≠ 0 := by
  by_contra! h
  have li := (linearIndependent_monoidHom (Multiplicative (Fin 2 → ℕ)) ℂ).comp
    (fun l => chr y (t l)) ((chr_inj y hy).comp ht)
  apply hc
  funext l
  refine Fintype.linearIndependent_iff.1 li c ?_ l
  funext m
  simpa [chr, Finset.sum_apply] using h (Multiplicative.toAdd m)

theorem natComb_inj {n : ℕ} (x : Fin n → ℂ) (hx : LinearIndependent ℚ x) :
    Function.Injective (fun l : Fin n → ℕ => ∑ i, (l i : ℂ) * x i) := by
  intro l l' h
  funext i
  have := Fintype.linearIndependent_iff.1 hx (fun i => (l i : ℚ) - l' i) (by
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h) i
  exact_mod_cast sub_eq_zero.1 this

variable {K : Type} [Field K] [NumberField K]

theorem siegel (K : Type) [Field K] [NumberField K] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (α β : Type) [Fintype α] [Fintype β] (a : α → β → K) (A : ℝ), 1 ≤ A →
      0 < Fintype.card α → 2 * Fintype.card α ≤ Fintype.card β →
      (∀ k l, IsIntegral ℤ (a k l)) → (∀ k l, house (a k l) ≤ A) →
      ∃ ξ : β → K, ξ ≠ 0 ∧ (∀ l, IsIntegral ℤ (ξ l)) ∧ (∀ k, ∑ l, a k l * ξ l = 0) ∧
        ∀ l, house (ξ l) ≤ C * (C * Fintype.card β * A) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K))
      (A : ℝ), a ≠ 0 → 0 < Fintype.card α → Fintype.card α < Fintype.card β →
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l).1 ≤
        c * ((c * (Fintype.card β : ℕ) * A) ^ (((Fintype.card α : ℕ) : ℝ) /
          ((Fintype.card β : ℕ) - (Fintype.card α : ℕ)))) :=
    ⟨_, fun α β _ _ a A ha h0 h1 h2 =>
      NumberField.house.exists_ne_zero_int_vec_house_le K a ha h0 h1 rfl h2 rfl⟩
  refine ⟨max 1 |c|, le_max_left _ _, ?_⟩
  intro α β _ _ a A hA h0 h2 hi hh
  have hC1 : 1 ≤ max 1 |c| := le_max_left _ _
  have hC2 : |c| ≤ max 1 |c| := le_max_right _ _
  set C := max 1 |c|
  have hq : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast (by omega : 1 ≤ Fintype.card β)
  have hb : 1 ≤ C * Fintype.card β * A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hq) hA
  let a' : Matrix α β (𝓞 K) := fun k l => ⟨a k l, hi k l⟩
  by_cases ha : a' = 0
  · have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
    refine ⟨1, one_ne_zero, fun l => isIntegral_one, fun k => ?_, fun l => ?_⟩
    · apply Finset.sum_eq_zero
      intro l _
      have : a k l = 0 := congrArg Subtype.val (congrFun (congrFun ha k) l)
      simp [this]
    · have := house_intCast (K := K) 1
      simp only [Int.cast_one, abs_one] at this
      rw [Pi.one_apply, this]
      exact one_le_mul_of_one_le_of_one_le hC1 hb
  obtain ⟨ξ, h1, h3, h4⟩ := hc α β a' A ha h0 (by omega) hh
  refine ⟨fun l => (ξ l).1, fun e => h1 ?_, fun l => (ξ l).2, fun k => ?_, fun l => ?_⟩
  · funext l
    exact Subtype.ext (congrFun e l)
  · have := congrArg (algebraMap (𝓞 K) K) (congrFun h3 k)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at this
    exact this
  · refine (h4 l).trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast h0
    have hpq : 2 * (Fintype.card α : ℝ) ≤ Fintype.card β := by exact_mod_cast h2
    refine mul_le_mul hC2 ((Real.abs_rpow_le_abs_rpow _ _).trans ?_) (abs_nonneg _) (by linarith)
    calc _ ≤ (C * Fintype.card β * A) ^ (((Fintype.card α : ℕ) : ℝ) /
          ((Fintype.card β : ℕ) - (Fintype.card α : ℕ))) := by
          apply Real.rpow_le_rpow (abs_nonneg _) _ (div_nonneg hp.le (by linarith))
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A), Nat.abs_cast]
          gcongr
      _ ≤ (C * Fintype.card β * A) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hb
          rw [div_le_one (by linarith)]; linarith
      _ = _ := Real.rpow_one _

def Good (d : K) (H : ℝ) (n : ℕ) (α : K) : Prop :=
  IsIntegral ℤ (d ^ n * α) ∧ house (d ^ n * α) ≤ H ^ n

theorem good_zero (d : K) (H : ℝ) : Good d H 0 1 := by
  have := house_intCast (K := K) 1
  simp only [Int.cast_one, abs_one] at this
  simp [Good, this, isIntegral_one]

theorem Good.mul {d : K} {H : ℝ} {n m : ℕ} {α β : K} (h : Good d H n α) (h' : Good d H m β) :
    Good d H (n + m) (α * β) := by
  have e : d ^ (n + m) * (α * β) = (d ^ n * α) * (d ^ m * β) := by ring
  rw [Good, e, pow_add]
  exact ⟨h.1.mul h'.1, (house_mul_le _ _).trans
    (mul_le_mul h.2 h'.2 (house_nonneg _) ((house_nonneg _).trans h.2))⟩

theorem Good.pow {d : K} {H : ℝ} {α : K} (h : Good d H 1 α) (k : ℕ) : Good d H k (α ^ k) := by
  induction k with
  | zero => simpa using good_zero d H
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem Good.mono {d : K} {H : ℝ} (h1 : Good d H 1 1) {n m : ℕ} {α : K} (h : Good d H n α)
    (hm : n ≤ m) : Good d H m α := by
  have := h.mul (h1.pow (m - n))
  rwa [Nat.add_sub_cancel' hm, one_pow, mul_one] at this

theorem good_prod {ι : Type*} {d : K} {H : ℝ} (s : Finset ι) (n : ι → ℕ) (α : ι → K)
    (h : ∀ i, Good d H (n i) (α i)) : Good d H (∑ i ∈ s, n i) (∏ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero d H
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi]; exact (h i).mul ih

theorem exists_good {ι : Type*} [Fintype ι] (a : ι → K) :
    ∃ (d : K) (H : ℝ), d ≠ 0 ∧ 1 ≤ H ∧ Good d H 1 1 ∧ ∀ i, Good d H 1 (a i) := by
  classical
  obtain ⟨d, hd, hi⟩ := exists_integral_multiples ℤ ℚ (L := K) (Finset.univ.image a)
  refine ⟨(d : K), 1 + house (d : K) + ∑ i, house ((d : K) * a i), by exact_mod_cast hd, ?_, ?_,
    fun i => ?_⟩
  · have := Finset.sum_nonneg (s := Finset.univ) fun i _ => house_nonneg ((d : K) * a i)
    linarith [house_nonneg (d : K)]
  · have := Finset.sum_nonneg (s := Finset.univ) fun i _ => house_nonneg ((d : K) * a i)
    simp only [Good, pow_one, mul_one]
    exact ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := d), by linarith⟩
  · have := Finset.single_le_sum (s := Finset.univ)
      (fun i _ => house_nonneg ((d : K) * a i)) (Finset.mem_univ i)
    simp only [Good, pow_one]
    exact ⟨by simpa [zsmul_eq_mul] using hi (a i) (by simp), by linarith [house_nonneg (d : K)]⟩

theorem liouville (σ : K →+* ℂ) (β : K) (hβ : IsIntegral ℤ β) (h0 : β ≠ 0) :
    1 ≤ ‖σ β‖ * house β ^ (Module.finrank ℚ K - 1) := by
  refine le_trans ?_ (norm_norm_le_norm_mul_house_pow β σ)
  have h := Algebra.coe_norm_int (⟨β, hβ⟩ : 𝓞 K)
  have hn : Algebra.norm ℚ β ≠ 0 := Algebra.norm_ne_zero_iff.2 h0
  change _ = Algebra.norm ℚ β at h
  rw [← h] at hn ⊢
  have hz : Algebra.norm ℤ (⟨β, hβ⟩ : 𝓞 K) ≠ 0 := by exact_mod_cast hn
  rw [← Rat.norm_cast_real, Real.norm_eq_abs]
  have := Int.one_le_abs hz
  push_cast
  exact_mod_cast this

end DedekindConjecture.SixExponentials₂
end
section
open Complex
namespace DedekindConjecture
def SixExp : Prop := ∀ (x : Fin 3 → ℂ) (y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
  ∃ i j, ¬ IsAlgebraic ℚ (exp (x i * y j))
def PrimePow : Prop := ∀ s : ℂ, s.im ≠ 0 → ∀ P : Set ℕ, P.Infinite → (∀ p ∈ P, p.Prime) →
  ∃ p ∈ P, ¬ IsAlgebraic ℚ ((p : ℂ) ^ (-s))
end DedekindConjecture
end
section
open Complex NumberField
namespace DedekindConjecture.SixExponentials₂

theorem norm_comb_le {n : ℕ} (x : Fin n → ℂ) (l : Fin n → ℕ) (L : ℕ) (h : ∀ i, l i ≤ L) :
    ‖∑ i, (l i : ℂ) * x i‖ ≤ L * (1 + ∑ i, ‖x i‖) := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  have : ∑ i, ‖(l i : ℂ) * x i‖ ≤ ∑ i, (L : ℝ) * ‖x i‖ := Finset.sum_le_sum fun i _ => by
    rw [norm_mul, Complex.norm_natCast]
    have : (l i : ℝ) ≤ L := by exact_mod_cast h i
    gcongr
  have h2 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  linarith

theorem upper {ι : Type*} [Fintype ι] (y : Fin 2 → ℂ) (hy : LinearIndependent ℚ y)
    (t c : ι → ℂ) (U P : ℝ) (ht : ∀ l, ‖t l‖ ≤ U) (hc : ∀ l, ‖c l‖ ≤ P) (T : ℕ) (hT : 0 < T)
    (hz : ∀ m : Fin 2 → ℕ, (∀ j, m j < T) → ∑ l, c l * exp (t l * ∑ j, (m j : ℂ) * y j) = 0)
    (m : Fin 2 → ℕ) (hm : ∀ j, m j ≤ T) :
    ‖∑ l, c l * exp (t l * ∑ j, (m j : ℂ) * y j)‖ * 2 ^ (T ^ 2) ≤
      Fintype.card ι * (P * Real.exp (U * (5 * (T * (1 + ∑ j, ‖y j‖))))) := by
  classical
  have hY : 0 ≤ ∑ j, ‖y j‖ := by positivity
  have hr : (0 : ℝ) < T * (1 + ∑ j, ‖y j‖) := by positivity
  let g : (Fin 2 → Fin T) → ℂ := fun m => ∑ j, ((m j : ℕ) : ℂ) * y j
  have hg : Function.Injective g := fun a b h =>
    funext fun j => Fin.ext (congrFun (natComb_inj y hy (a₁ := fun j => a j)
      (a₂ := fun j => b j) h) j)
  have hcard : (Finset.univ.image g).card = T ^ 2 := by
    rw [Finset.card_image_of_injective _ hg]; simp
  rw [← hcard]
  refine schwarz _ hr _ (norm_comb_le y m T hm) (Finset.univ.image g)
    (fun z => ∑ l, c l * exp (t l * z)) _ (by fun_prop) ?_ ?_ ?_
  · intro s hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
    exact norm_comb_le y (fun j => a j) T fun j => (a j).2.le
  · intro s hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
    exact hz (fun j => a j) fun j => (a j).2
  · intro z hz
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
    rw [norm_mul]
    refine mul_le_mul (hc l) ((Complex.norm_exp_le_exp_norm _).trans ?_) (norm_nonneg _)
      ((norm_nonneg _).trans (hc l))
    rw [Real.exp_le_exp, norm_mul, hz]
    exact mul_le_mul_of_nonneg_right (ht l) (by positivity)

variable {K : Type} [Field K] [NumberField K]

def mon (a : Fin 3 × Fin 2 → K) (l : Fin 3 → ℕ) (m : Fin 2 → ℕ) : K :=
  ∏ p : Fin 3 × Fin 2, a p ^ (l p.1 * m p.2)

theorem good_mon {d : K} {H : ℝ} (h1 : Good d H 1 1) {a : Fin 3 × Fin 2 → K}
    (ha : ∀ p, Good d H 1 (a p)) {l : Fin 3 → ℕ} {m : Fin 2 → ℕ} {L T : ℕ} (hl : ∀ i, l i ≤ L)
    (hm : ∀ j, m j ≤ T) : Good d H (6 * (L * T)) (mon a l m) := by
  refine Good.mono h1 (good_prod _ (fun p : Fin 3 × Fin 2 => l p.1 * m p.2) _
    fun p => (ha p).pow _) ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin 3 × Fin 2 => l p.1 * m p.2) (L * T)
    fun p _ => Nat.mul_le_mul (hl _) (hm _)
  simpa using this

omit [NumberField K] in
theorem map_mon (σ : K →+* ℂ) (a : Fin 3 × Fin 2 → K) (x : Fin 3 → ℂ) (y : Fin 2 → ℂ)
    (h : ∀ p, σ (a p) = exp (x p.1 * y p.2)) (l : Fin 3 → ℕ) (m : Fin 2 → ℕ) :
    σ (mon a l m) = exp ((∑ i, (l i : ℂ) * x i) * ∑ j, (m j : ℂ) * y j) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Complex.exp_sum, mon, map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow, h, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem least (Z : (Fin 2 → ℕ) → Prop) (M : ℕ) (h : ∀ m, (∀ j, m j < M) → Z m)
    (h' : ∃ m, ¬ Z m) :
    ∃ T, M ≤ T ∧ (∀ m, (∀ j, m j < T) → Z m) ∧ ∃ m, (∀ j, m j ≤ T) ∧ ¬ Z m := by
  classical
  have ex : ∃ T, ∃ m, (∀ j, m j ≤ T) ∧ ¬ Z m := by
    obtain ⟨m, hm⟩ := h'
    exact ⟨m 0 + m 1, m, fun j => by fin_cases j <;> simp, hm⟩
  refine ⟨Nat.find ex, ?_, ?_, Nat.find_spec ex⟩
  · by_contra! hlt
    obtain ⟨m, h1, h2⟩ := Nat.find_spec ex
    exact h2 (h m fun j => (h1 j).trans_lt hlt)
  · intro m hm
    by_contra hZ
    have h0 := hm 0
    exact Nat.find_min ex (m := Nat.find ex - 1) (by omega)
      ⟨m, fun j => by have := hm j; omega, hZ⟩

theorem round (σ : K →+* ℂ) (a : Fin 3 × Fin 2 → K) (x : Fin 3 → ℂ) (y : Fin 2 → ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (h : ∀ p, σ (a p) = exp (x p.1 * y p.2)) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ L M : ℕ, 0 < L → 0 < M → 2 * M ^ 2 ≤ L ^ 3 → (2 : ℝ) ^ M ≤ G ^ L := by
  classical
  obtain ⟨C, hC, hS⟩ := siegel K
  obtain ⟨d, H, hd, hH, g1, ga⟩ := exists_good a
  set X := 1 + ∑ i, ‖x i‖ with hX
  set Y := 1 + ∑ j, ‖y j‖ with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set D := Module.finrank ℚ K - 1
  set E := Real.exp (5 * X * Y)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  set W := 8 * (C * (C * 8 * H ^ 6)) * H ^ 6 with hW
  have hH6 : 1 ≤ H ^ 6 := one_le_pow₀ hH
  have hW1 : 1 ≤ W := by
    have h1 : 1 ≤ C * 8 * H ^ 6 := by nlinarith
    have h2 : 1 ≤ C * (C * 8 * H ^ 6) := by nlinarith
    nlinarith
  refine ⟨W * E * W ^ D, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hW1 hE)
    (one_le_pow₀ hW1), fun L M hL hM hLM => ?_⟩
  have gM := fun (m : Fin 2 → Fin M) (l : Fin 3 → Fin L) =>
    good_mon g1 ga (l := fun i => l i) (m := fun j => m j) (fun i => (l i).2.le)
      fun j => (m j).2.le
  obtain ⟨ξ, ξ0, ξi, ξz, ξh⟩ := hS (Fin 2 → Fin M) (Fin 3 → Fin L)
    (fun m l => d ^ (6 * (L * M)) * mon a (fun i => l i) (fun j => m j)) (H ^ (6 * (L * M)))
    (one_le_pow₀ hH) (by simp [hM]) (by simpa using hLM) (fun m l => (gM m l).1)
    (fun m l => (gM m l).2)
  let t : (Fin 3 → Fin L) → ℂ := fun l => ∑ i, ((l i : ℕ) : ℂ) * x i
  have tinj : Function.Injective t := fun a b h =>
    funext fun j => Fin.ext (congrFun (natComb_inj x hx (a₁ := fun j => a j)
      (a₂ := fun j => b j) h) j)
  have val : ∀ (n : ℕ) (m : Fin 2 → ℕ),
      σ (∑ l : Fin 3 → Fin L, d ^ n * mon a (fun i => l i) m * ξ l) =
      σ d ^ n * ∑ l, σ (ξ l) * exp (t l * ∑ j, (m j : ℂ) * y j) := fun n m => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, map_pow, map_mon σ a x y h]
    ring
  have hσd : σ d ≠ 0 := by simpa using hd
  obtain ⟨T, hMT, hz, m, hm, hne⟩ := least
    (fun m => ∑ l, σ (ξ l) * exp (t l * ∑ j, (m j : ℂ) * y j) = 0) M
    (fun m hm => by
      have h1 := val (6 * (L * M)) m
      have h2 := ξz fun j => ⟨m j, hm j⟩
      rw [h2, map_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hσd))
    (exists_exponentialSum_ne_zero y hy t tinj (fun l => σ (ξ l)) fun e => ξ0 (funext fun l => by
      simpa using congrFun e l))
  have hT : 0 < T := by omega
  set n := L * T with hn
  have hn0 : n ≠ 0 := by positivity
  have hq : ((Fintype.card (Fin 3 → Fin L) : ℕ) : ℝ) ≤ 8 ^ n := by
    have h1 : L ≤ 2 ^ n := (Nat.le_mul_of_pos_right L hT).trans Nat.lt_two_pow_self.le
    have h2 : L ^ 3 ≤ 8 ^ n := by
      calc L ^ 3 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 8 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have : Fintype.card (Fin 3 → Fin L) = L ^ 3 := by simp
    rw [this]
    exact_mod_cast h2
  set P := (C * (C * 8 * H ^ 6)) ^ n with hP
  have hP0 : 0 ≤ P := by positivity
  have ξP : ∀ l, house (ξ l) ≤ P := fun l => (ξh l).trans (by
    have h1 : C ≤ C ^ n := le_self_pow₀ hC hn0
    have h2 : H ^ (6 * (L * M)) ≤ (H ^ 6) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hH (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMT))
    rw [hP, mul_pow, mul_pow, mul_pow]
    gcongr)
  have up := upper y hy t (fun l => σ (ξ l)) (L * X) P
    (fun l => norm_comb_le x (fun i => l i) L fun i => (l i).2.le)
    (fun l => (norm_embedding_le_house _ σ).trans (ξP l)) T hT hz m hm
  have gT := fun l : Fin 3 → Fin L =>
    good_mon g1 ga (l := fun i => l i) (m := m) (fun i => (l i).2.le) hm
  rw [← hn] at gT
  have hv := val (6 * n) m
  set β := ∑ l : Fin 3 → Fin L, d ^ (6 * n) * mon a (fun i => l i) m * ξ l with hβ
  set F := ∑ l, σ (ξ l) * exp (t l * ∑ j, (m j : ℂ) * y j)
  have β0 : β ≠ 0 := fun e => by
    rw [e, map_zero] at hv
    exact mul_ne_zero (pow_ne_zero _ hσd) hne hv.symm
  have βi : IsIntegral ℤ β := IsIntegral.sum _ fun l _ => (gT l).1.mul (ξi l)
  have hWn : W ^ n = 8 ^ n * P * H ^ (6 * n) := by rw [hW, mul_pow, mul_pow, pow_mul H 6 n]
  have βh : house β ≤ W ^ n := by
    refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_card_nsmul _ _
      (H ^ (6 * n) * P) fun l _ => (house_mul_le _ _).trans
        (mul_le_mul (gT l).2 (ξP l) (house_nonneg _) (by positivity))).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ, hWn, mul_assoc, mul_comm P]
    gcongr
  have hdH : ‖σ d‖ ≤ H := by
    have := g1.2
    simp only [pow_one, mul_one] at this
    exact (norm_embedding_le_house _ σ).trans this
  have lo := liouville σ β βi β0
  have hEn : Real.exp (L * X * (5 * (T * Y))) = E ^ n := by
    rw [← Real.exp_nat_mul, hn]; congr 1; push_cast; ring
  rw [← hY, hEn] at up
  have lo2 : 1 ≤ H ^ (6 * n) * ‖F‖ * (W ^ n) ^ D := by
    refine lo.trans ?_
    rw [hv, norm_mul, norm_pow]
    have := house_nonneg β
    gcongr
  have fin : (2 : ℝ) ^ (T ^ 2) ≤ (W * E * W ^ D) ^ n := by
    calc (2 : ℝ) ^ (T ^ 2) ≤ 2 ^ (T ^ 2) * (H ^ (6 * n) * ‖F‖ * (W ^ n) ^ D) :=
          le_mul_of_one_le_right (by positivity) lo2
      _ = H ^ (6 * n) * (‖F‖ * 2 ^ (T ^ 2)) * (W ^ n) ^ D := by ring
      _ ≤ H ^ (6 * n) * (8 ^ n * (P * E ^ n)) * (W ^ n) ^ D := by
          have : ‖F‖ * 2 ^ (T ^ 2) ≤ 8 ^ n * (P * E ^ n) := up.trans (by gcongr)
          gcongr
      _ = W ^ n * E ^ n * (W ^ n) ^ D := by
          congr 1
          rw [hWn]; ring
      _ = _ := by rw [mul_pow (W * E), mul_pow W E, ← pow_mul W n, ← pow_mul W D, mul_comm n D]
  rw [sq, pow_mul, hn, pow_mul] at fin
  exact (pow_le_pow_right₀ one_le_two hMT).trans
    (le_of_pow_le_pow_left₀ hT.ne' (by positivity) fin)

end DedekindConjecture.SixExponentials₂

namespace DedekindConjecture
open SixExponentials₂

theorem sixExp : SixExp := by
  intro x y hx hy
  by_contra! hal
  let s : Set ℂ := Set.range fun p : Fin 3 × Fin 2 => exp (x p.1 * y p.2)
  have : Finite s := (Set.finite_range _).to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ s) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨p, rfl⟩
      exact (hal p.1 p.2).isIntegral)
  have : NumberField (IntermediateField.adjoin ℚ s) := NumberField.mk
  obtain ⟨G, hG, hb⟩ := round (algebraMap (IntermediateField.adjoin ℚ s) ℂ)
    (fun p => ⟨exp (x p.1 * y p.2), IntermediateField.subset_adjoin ℚ s ⟨p, rfl⟩⟩) x y hx hy
    (fun p => rfl)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (G ^ 2) (one_lt_two (α := ℝ))
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := one_le_pow₀ (n := 2) hG
    simp only [pow_zero] at hk
    linarith
  have h := hb (2 * k ^ 2) (k ^ 3) (by positivity) (by positivity) (by
    have : (2 * k ^ 2) ^ 3 = 4 * (2 * (k ^ 3) ^ 2) := by ring
    omega)
  rw [show k ^ 3 = k * k ^ 2 by ring, pow_mul, pow_mul] at h
  exact absurd (le_of_pow_le_pow_left₀ (by positivity) (by positivity) h) (not_le.2 hk)

theorem SixExponentials₂.log_indep (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) :
    LinearIndependent ℚ fun i => Complex.log (p i) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : ((∏ j, (p j : ℚ) ^ g j : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by
    have := congrArg exp hg
    rw [Complex.exp_sum, Complex.exp_zero] at this
    push_cast
    rw [← this]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul, Complex.exp_int_mul, Complex.exp_log (by exact_mod_cast (hp j).ne_zero)]
  have h2 : ∏ j, (p j : ℚ) ^ g j = 1 := by exact_mod_cast h1
  have : Fact (p i).Prime := ⟨hp i⟩
  have hne : ∀ j, (p j : ℚ) ≠ 0 := fun j => by exact_mod_cast (hp j).ne_zero
  have hv : ∀ j, padicValRat (p i) ((p j : ℚ) ^ g j) = if j = i then g i else 0 := fun j => by
    rw [padicValRat.zpow, padicValRat.of_nat]
    split_ifs with e
    · subst e; simp
    · have : Fact (p j).Prime := ⟨hp j⟩
      rw [padicValNat_primes (fun h => e (hi h).symm)]; simp
  have h3 := congrArg (padicValRat (p i)) h2
  rw [Fin.prod_univ_three, padicValRat.mul (mul_ne_zero (zpow_ne_zero _ (hne _))
    (zpow_ne_zero _ (hne _))) (zpow_ne_zero _ (hne _)),
    padicValRat.mul (zpow_ne_zero _ (hne _)) (zpow_ne_zero _ (hne _)), hv, hv, hv] at h3
  fin_cases i <;> simpa using h3

theorem primePow : PrimePow := by
  intro s hs P hP hpr
  let p : Fin 3 → ℕ := fun i => hP.natEmbedding P i
  have hm : ∀ i, p i ∈ P := fun i => (hP.natEmbedding P i).2
  have hi : Function.Injective p := fun a b h =>
    Fin.ext ((hP.natEmbedding P).injective (Subtype.ext h))
  have hy : LinearIndependent ℚ ![(1 : ℂ), -s] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 := congrArg Complex.im h
    simp [hs] at h1
    subst h1
    simpa using h
  have hne : ∀ i, (p i : ℂ) ≠ 0 := fun i => by exact_mod_cast (hpr _ (hm i)).ne_zero
  obtain ⟨i, j, hij⟩ := sixExp _ _ (log_indep p (fun i => hpr _ (hm i)) hi) hy
  refine ⟨p i, hm i, fun hal => hij ?_⟩
  fin_cases j
  · simpa [Complex.exp_log (hne i)] using isAlgebraic_natCast (R := ℚ) (A := ℂ) (p i)
  · rw [Complex.cpow_def_of_ne_zero (hne i)] at hal
    exact hal

end DedekindConjecture
end
section
open NumberField

namespace DedekindConjecture
namespace bridge

theorem zetaQ_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) : DedekindStatement.riemannZetaSeries s = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, DedekindStatement.riemannZetaSeries]
  refine tsum_congr fun n => ?_
  push_cast
  rfl

theorem zetaK_eq_dedekindZeta (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    DedekindStatement.dedekindZetaSeries K s = dedekindZeta K s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hsup : Function.support (ArtinSatoTate.FormalEulerProduct.hI K s) ⊆ {I : Ideal (𝓞 K) | I ≠ ⊥} := by
    intro I hI hb
    apply hI
    have hb' : I = ⊥ := hb
    simp [ArtinSatoTate.FormalEulerProduct.hI, hb', h0, Complex.zero_cpow]
  rw [ArtinSatoTate.FormalEulerProduct.zeta_eq K hs, ← tsum_subtype_eq_of_support_subset hsup, DedekindStatement.dedekindZetaSeries]
  refine tsum_congr fun I => ?_
  have hc : Nat.card (𝓞 K ⧸ I.1) = Ideal.absNorm I.1 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [ArtinSatoTate.FormalEulerProduct.hI, Complex.cpow_neg, one_div, hc]

end bridge

theorem dedekindStatement_of_dedekind (h : DedekindConjecture.Dedekind) : DedekindStatement.Dedekind := by
  intro K _ _
  obtain ⟨g, hg, he⟩ := h K
  refine ⟨g, hg, fun s hs => ?_⟩
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [bridge.zetaK_eq_dedekindZeta K hs, bridge.zetaQ_eq_riemannZeta hs, he s hs, mul_div_cancel_right₀ _ hz]

end DedekindConjecture

end
