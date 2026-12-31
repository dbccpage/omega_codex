import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.RingOfIntegers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

theorem coeff_X_pow_divByMonic_eq_zero (k : FinitePadicSubfield l) (P : Polynomial (FiniteExtIntegers k)) (hP : P.Monic) (n m : ℕ)
    (h : n < m + P.natDegree) : ((Polynomial.X ^ n /ₘ P).map (FiniteExtIntegers k).subtype).coeff m = 0 := by
  rw [Polynomial.coeff_map]
  by_cases hnd : n < P.natDegree
  · have hz : Polynomial.X ^ n /ₘ P = 0 := (Polynomial.divByMonic_eq_zero_iff hP).2
      (Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_X_pow]; exact hnd))
    rw [hz]; simp
  · have : (Polynomial.X ^ n /ₘ P).coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Polynomial.natDegree_divByMonic _ hP, Polynomial.natDegree_X_pow]; omega)
    rw [this]; simp

theorem coeff_X_pow_modByMonic_eq_zero (k : FinitePadicSubfield l) (P : Polynomial (FiniteExtIntegers k)) (hP : P.Monic) (n m : ℕ)
    (h : P.natDegree ≤ m) : ((Polynomial.X ^ n %ₘ P).map (FiniteExtIntegers k).subtype).coeff m = 0 := by
  rw [Polynomial.coeff_map]
  have hd := Polynomial.degree_modByMonic_lt (Polynomial.X ^ n) hP
  have : (Polynomial.X ^ n %ₘ P).coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le hd (by rw [Polynomial.degree_eq_natDegree hP.ne_zero]; exact_mod_cast h))
  rw [this]; simp

theorem map_divByMonic_mul_add_modByMonic_X_pow (k : FinitePadicSubfield l) (P : Polynomial (FiniteExtIntegers k)) (n : ℕ) :
    (Polynomial.X ^ n /ₘ P).map (FiniteExtIntegers k).subtype * P.map (FiniteExtIntegers k).subtype +
      (Polynomial.X ^ n %ₘ P).map (FiniteExtIntegers k).subtype = Polynomial.X ^ n := by
  rw [← Polynomial.map_mul, ← Polynomial.map_add, mul_comm, add_comm, Polynomial.modByMonic_add_div,
    Polynomial.map_pow, Polynomial.map_X]

theorem norm_coeff_divByMonic_mul_le_one (k : FinitePadicSubfield l) (P : Polynomial (FiniteExtIntegers k)) (n m : ℕ) :
    ‖((Polynomial.X ^ n /ₘ P).map (FiniteExtIntegers k).subtype * P.map (FiniteExtIntegers k).subtype).coeff m‖ ≤ 1 := by
  rw [← Polynomial.map_mul]; exact (finiteExtIntegers_coeff_map_mem k _ m).2

theorem tate_division_by_monic (k : FinitePadicSubfield l) (P : Polynomial (FiniteExtIntegers k)) (hP : P.Monic) (g : PowerSeries ℂ_[l])
    (hgk : ∀ n, PowerSeries.coeff n g ∈ k.1) (hg0 : Tendsto (fun n => PowerSeries.coeff n g) atTop (nhds 0))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) :
    ∃ (q : PowerSeries ℂ_[l]) (r : Polynomial ℂ_[l]),
      (∀ n, PowerSeries.coeff n q ∈ k.1) ∧ Tendsto (fun n => PowerSeries.coeff n q) atTop (nhds 0) ∧
      (∀ n, ‖PowerSeries.coeff n q‖ ≤ B) ∧ (∀ n, r.coeff n ∈ k.1) ∧ (∀ n, ‖r.coeff n‖ ≤ B) ∧
      (∀ n, P.natDegree ≤ n → r.coeff n = 0) ∧
      g = q * (P.map (FiniteExtIntegers k).subtype : PowerSeries ℂ_[l]) + (r : PowerSeries ℂ_[l]) := by
  obtain ⟨ι, hι⟩ : ∃ ι, ι = (FiniteExtIntegers k).subtype := ⟨_, rfl⟩
  obtain ⟨Qn, hQn⟩ : ∃ Qn : ℕ → Polynomial ℂ_[l], Qn = fun n => (Polynomial.X ^ n /ₘ P).map ι := ⟨_, rfl⟩
  obtain ⟨Rn, hRn⟩ : ∃ Rn : ℕ → Polynomial ℂ_[l], Rn = fun n => (Polynomial.X ^ n %ₘ P).map ι := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ Pc : Polynomial ℂ_[l], Pc = P.map ι := ⟨_, rfl⟩
  rw [← hι, ← hPc]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ_[l], a = fun n => PowerSeries.coeff n g := ⟨_, rfl⟩
  have ha' : ∀ n, PowerSeries.coeff n g = a n := fun n => by rw [ha]
  simp only [ha'] at hgk hB ⊢
  have hg1 : Tendsto a atTop (nhds 0) := by rw [ha]; exact hg0
  set d := P.natDegree with hd
  have hQb : ∀ n m, (Qn n).coeff m ∈ k.1 ∧ ‖(Qn n).coeff m‖ ≤ 1 := fun n m => by
    rw [hQn, hι]; exact finiteExtIntegers_coeff_map_mem k _ m
  have hRb : ∀ n m, (Rn n).coeff m ∈ k.1 ∧ ‖(Rn n).coeff m‖ ≤ 1 := fun n m => by
    rw [hRn, hι]; exact finiteExtIntegers_coeff_map_mem k _ m
  have hQz : ∀ n m, n < m + d → (Qn n).coeff m = 0 := fun n m h => by
    rw [hQn, hι]; exact coeff_X_pow_divByMonic_eq_zero k P hP n m h
  have hRz : ∀ n m, d ≤ m → (Rn n).coeff m = 0 := fun n m h => by
    rw [hRn, hι]; exact coeff_X_pow_modByMonic_eq_zero k P hP n m h
  have hsum : ∀ n, Qn n * Pc + Rn n = Polynomial.X ^ n := fun n => by
    rw [hQn, hRn, hPc, hι]; exact map_divByMonic_mul_add_modByMonic_X_pow k P n
  have hQP : ∀ n m, ‖(Qn n * Pc).coeff m‖ ≤ 1 := fun n m => by
    rw [hQn, hPc, hι]; exact norm_coeff_divByMonic_mul_le_one k P n m
  obtain ⟨qc, hqc⟩ : ∃ qc : ℕ → ℂ_[l], qc = fun m => ∑' n, a n * (Qn n).coeff m := ⟨_, rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ rc : ℕ → ℂ_[l], rc = fun m => ∑' n, a n * (Rn n).coeff m := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Polynomial ℂ_[l], r = ∑ m ∈ Finset.range d, Polynomial.C (rc m) * Polynomial.X ^ m :=
    ⟨_, rfl⟩
  have hrcoeff : ∀ m, r.coeff m = if m < d then rc m else 0 := by
    intro m
    rw [hr, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range d) m (fun x => rc x)]
    simp [Finset.mem_range]
  refine ⟨PowerSeries.mk qc, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; rw [PowerSeries.coeff_mk, hqc]
    exact tsum_mem_finite_extension k (fun n => k.1.mul_mem (hgk n) (hQb n m).1)
  · simp only [PowerSeries.coeff_mk]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hg1 (ε / 2) (by linarith)
    refine ⟨N0, fun m hm => ?_⟩
    rw [dist_zero_right, hqc]
    have : ‖∑' n, a n * (Qn n).coeff m‖ ≤ ε / 2 := padicComplex_norm_tsum_le (by linarith) (fun n => by
      by_cases hn : n < m + d
      · rw [hQz n m hn, mul_zero, norm_zero]; linarith
      · have h1 := hN0 n (by omega)
        rw [dist_zero_right] at h1
        rw [norm_mul]
        calc ‖a n‖ * ‖(Qn n).coeff m‖ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left (hQb n m).2 (norm_nonneg _)
          _ ≤ ε / 2 := by rw [mul_one]; exact h1.le)
    linarith
  · intro m; rw [PowerSeries.coeff_mk, hqc]
    exact padicComplex_norm_tsum_le hB0 (fun n => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hQb n m).2).trans (hB n))
  · intro m; rw [hrcoeff]; split_ifs
    · rw [hrc]; exact tsum_mem_finite_extension k (fun n => k.1.mul_mem (hgk n) (hRb n m).1)
    · exact k.1.zero_mem
  · intro m; rw [hrcoeff]; split_ifs
    · rw [hrc]; exact padicComplex_norm_tsum_le hB0 (fun n => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hRb n m).2).trans (hB n))
    · rw [norm_zero]; exact hB0
  · intro m hm; rw [hrcoeff, if_neg (by omega)]
  · ext k0
    have sm1 : Summable fun n => a n * (Qn n * Pc).coeff k0 := summable_mul_of_norm_le_one hg1 (fun n => hQP n k0)
    have sm2 : Summable fun n => a n * (Rn n).coeff k0 := summable_mul_of_norm_le_one hg1 (fun n => (hRb n k0).2)
    have hsm : ∀ p : ℕ × ℕ, Summable fun n => a n * (Qn n).coeff p.1 * Pc.coeff p.2 :=
      fun p => (summable_mul_of_norm_le_one hg1 (fun n => (hQb n p.1).2)).mul_right _
    have h1 : ∀ p : ℕ × ℕ, qc p.1 * Pc.coeff p.2 = ∑' n, a n * (Qn n).coeff p.1 * Pc.coeff p.2 := fun p => by
      rw [hqc]; exact (tsum_mul_right).symm
    have e1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k0, qc p.1 * Pc.coeff p.2 =
        ∑' n, a n * (Qn n * Pc).coeff k0 := by
      rw [Finset.sum_congr rfl (fun p _ => h1 p), ← Summable.tsum_finsetSum (fun p _ => hsm p)]
      congr 1
      funext n
      rw [Polynomial.coeff_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    have e2 : r.coeff k0 = ∑' n, a n * (Rn n).coeff k0 := by
      rw [hrcoeff]
      split_ifs with h
      · rw [hrc]
      · have : (fun n => a n * (Rn n).coeff k0) = fun _ => 0 := by
          funext n; rw [hRz n k0 (by omega), mul_zero]
        rw [this, tsum_zero]
    have e3 : (fun n => a n * (Qn n * Pc).coeff k0 + a n * (Rn n).coeff k0) =
        fun n => if n = k0 then a n else 0 := by
      funext n
      rw [← mul_add, ← Polynomial.coeff_add, hsum, Polynomial.coeff_X_pow]
      by_cases h : n = k0
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
    rw [ha', map_add, PowerSeries.coeff_mul, Polynomial.coeff_coe]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    rw [e1, e2, ← Summable.tsum_add sm1 sm2, e3, tsum_ite_eq]
end
end PadicSections.G.LocalCurveModels
