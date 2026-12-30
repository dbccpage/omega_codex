import Mathlib
set_option autoImplicit false
open Polynomial Filter Topology

namespace ArtinGaloisProofs.LimitPointExistence

section
variable {𝕜 : Type*} [NormedField 𝕜] [IsUltrametricDist 𝕜]

theorem norm_root_le_one {P : 𝕜[X]} (hP : P.Monic) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {x : 𝕜}
    (hx : P.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  set R := P.natDegree with hR
  have hsum : ∀ m, m ≤ R → ‖∑ i ∈ Finset.range m, P.coeff i * x ^ i‖ < ‖x‖ ^ R := by
    intro m
    induction m with
    | zero => intro _; simp; positivity
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (ih (by omega)) ?_)
      rw [norm_mul, norm_pow]
      calc ‖P.coeff m‖ * ‖x‖ ^ m ≤ 1 * ‖x‖ ^ m := by
            gcongr; exact hc m
        _ < ‖x‖ ^ R := by rw [one_mul]; exact pow_lt_pow_right₀ h (by omega)
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← hR] at hx
  have hl : P.coeff R = 1 := hP
  rw [hl, one_mul] at hx
  have h1 : x ^ R = -∑ i ∈ Finset.range R, P.coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
  have h2 := hsum R le_rfl
  rw [← norm_neg, ← h1, norm_pow] at h2
  exact lt_irrefl _ h2
end

section
variable {𝕜 : Type*} [NormedField 𝕜] [IsUltrametricDist 𝕜] [IsAlgClosed 𝕜]

omit [IsUltrametricDist 𝕜] [IsAlgClosed 𝕜] in
theorem pad {K : Set 𝕜} (hK0 : (0 : 𝕜) ∈ K) {R : ℕ} {P : 𝕜[X]} (hP : P.Monic) (hd : P.natDegree ≤ R)
    (hc : ∀ i, P.coeff i ∈ K) {x : 𝕜} (hx : P.eval x = 0) :
    ∃ Q : 𝕜[X], Q.Monic ∧ Q.natDegree = R ∧ (∀ i, Q.coeff i ∈ K) ∧ Q.eval x = 0 := by
  refine ⟨X ^ (R - P.natDegree) * P, (monic_X_pow _).mul hP, ?_, ?_, ?_⟩
  · rw [(monic_X_pow _).natDegree_mul hP, natDegree_X_pow]; omega
  · intro i
    rw [coeff_X_pow_mul']
    split_ifs
    · exact hc _
    · exact hK0
  · simp [hx]

theorem tendsto_root {x : ℕ → 𝕜} {K : Set 𝕜} (hK : IsCompact K) (hK1 : ∀ z ∈ K, ‖z‖ ≤ 1)
    (hK0 : (0 : 𝕜) ∈ K) (R : ℕ) (U : Ultrafilter ℕ)
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ P : 𝕜[X], P.Monic ∧ P.natDegree ≤ R ∧ (∀ i, P.coeff i ∈ K) ∧ P.eval (x n) = 0) :
    ∃ a, Tendsto x (U : Filter ℕ) (𝓝 a) := by
  classical
  let good : ℕ → Prop := fun n => ∃ Q : 𝕜[X], Q.Monic ∧ Q.natDegree = R ∧ (∀ i, Q.coeff i ∈ K) ∧ Q.eval (x n) = 0
  have hg : ∀ᶠ n in (U : Filter ℕ), good n := h.mono fun n ⟨P, hP, hd, hc, hx⟩ => pad hK0 hP hd hc hx
  let Qf : ℕ → 𝕜[X] := fun n => if hn : good n then Classical.choose hn else X ^ R
  have hQ : ∀ n, (Qf n).Monic ∧ (Qf n).natDegree = R ∧ ∀ i, i < R → (Qf n).coeff i ∈ K := by
    intro n
    by_cases hn : good n
    · have := Classical.choose_spec hn
      simp only [Qf, dif_pos hn]
      exact ⟨this.1, this.2.1, fun i _ => this.2.2.1 i⟩
    · simp only [Qf, dif_neg hn]
      refine ⟨monic_X_pow R, natDegree_X_pow R, fun i hi => ?_⟩
      rw [coeff_X_pow, if_neg (by omega)]; exact hK0
  have hQe : ∀ᶠ n in (U : Filter ℕ), (Qf n).eval (x n) = 0 := hg.mono fun n hn => by
    simp only [Qf, dif_pos hn]; exact (Classical.choose_spec hn).2.2.2
  have hlim : ∀ i : Fin R, ∃ a ∈ K, Tendsto (fun n => (Qf n).coeff i) (U : Filter ℕ) (𝓝 a) := by
    intro i
    obtain ⟨a, ha, hle⟩ := hK.ultrafilter_le_nhds (U.map fun n => (Qf n).coeff i) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun n => (hQ n).2.2 i i.2)
    exact ⟨a, ha, by rw [Ultrafilter.coe_map] at hle; exact hle⟩
  choose a haK ha using hlim
  let P : 𝕜[X] := X ^ R + ∑ i : Fin R, C (a i) * X ^ (i : ℕ)
  have hPm : P.Monic := monic_X_pow_add (degree_sum_fin_lt a)
  have hxb : ∀ᶠ n in (U : Filter ℕ), ‖x n‖ ≤ 1 := hQe.mono fun n hn => by
    refine norm_root_le_one (hQ n).1 (fun i => ?_) hn
    rcases lt_trichotomy i R with hi | hi | hi
    · exact hK1 _ ((hQ n).2.2 i hi)
    · have : (Qf n).coeff i = 1 := by rw [hi, ← (hQ n).2.1]; exact (hQ n).1
      rw [this, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [(hQ n).2.1]; exact hi), norm_zero]; exact zero_le_one
  have hev : ∀ n, P.eval (x n) - (Qf n).eval (x n) = ∑ i : Fin R, (a i - (Qf n).coeff i) * x n ^ (i : ℕ) := by
    intro n
    conv_lhs => rw [(hQ n).1.as_sum, (hQ n).2.1]
    simp only [P, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (Qf n).coeff i * x n ^ i) R]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hP0 : Tendsto (fun n => P.eval (x n)) (U : Filter ℕ) (𝓝 0) := by
    have ht : Tendsto (fun n => ∑ i : Fin R, ‖a i - (Qf n).coeff i‖) (U : Filter ℕ) (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ i : Fin R, ‖a i - a i‖ by simp]
      exact tendsto_finsetSum _ fun i _ => ((tendsto_const_nhds.sub (ha i)).norm)
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hQe, hxb] with n hn hb
    rw [← sub_zero (P.eval (x n)), ← hn, hev n]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    calc ‖a i - (Qf n).coeff i‖ * ‖x n‖ ^ (i : ℕ) ≤ ‖a i - (Qf n).coeff i‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hb
      _ = _ := mul_one _
  by_contra hno
  push Not at hno
  have hε : ∀ α : 𝕜, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in (U : Filter ℕ), ε ≤ ‖x n - α‖ := by
    intro α
    have h1 := hno α
    rw [Metric.tendsto_nhds] at h1
    push Not at h1
    obtain ⟨ε, hε, hne⟩ := h1
    refine ⟨ε, hε, ?_⟩
    exact hne.mono fun n hn => by rwa [dist_eq_norm] at hn
  choose ε hε0 hεe using hε
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ α ∈ P.roots.toFinset, ε α ≤ ‖x n - α‖ :=
    (Filter.eventually_all_finset _).2 fun α _ => hεe α
  have hpos : ∀ m : Multiset 𝕜, 0 < (m.map ε).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b m ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact mul_pos (hε0 b) ih
  have hprod : ∀ (m : Multiset 𝕜) (z : 𝕜), (∀ α ∈ m, ε α ≤ ‖z - α‖) →
      (m.map ε).prod ≤ ‖(m.map (z - ·)).prod‖ := by
    intro m z
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons b m ih =>
      intro hm
      have h2 := ih fun α hα => hm α (Multiset.mem_cons_of_mem hα)
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have hb := hm b (Multiset.mem_cons_self _ _)
      exact mul_le_mul hb h2 (hpos m).le (norm_nonneg _)
  have hsmall := Metric.tendsto_nhds.1 hP0 _ (hpos P.roots)
  obtain ⟨n, hn1, hn2⟩ := (hall.and hsmall).exists
  have h3 := hprod P.roots (x n) fun α hα => hn1 α (Multiset.mem_toFinset.2 hα)
  rw [dist_zero_right, (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hPm] at hn2
  linarith
end

theorem exists_lim_hom {A : ℕ → Type*} [∀ n, CommRing (A n)] {L : Type*} [Field L] [TopologicalSpace L]
    [IsTopologicalRing L] [T2Space L] (U : Ultrafilter ℕ) (f : ∀ n, A n →+* L)
    (h : ∀ t : ∀ n, A n, ∃ a, Tendsto (fun n => f n (t n)) (U : Filter ℕ) (𝓝 a)) :
    ∃ y : (∀ n, A n) →+* L, ∀ t, Tendsto (fun n => f n (t n)) (U : Filter ℕ) (𝓝 (y t)) := by
  choose y hy using h
  refine ⟨{ toFun := y, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hy⟩
  · exact tendsto_nhds_unique (hy 1) (by simp only [Pi.one_apply, map_one]; exact tendsto_const_nhds)
  · intro s t
    exact tendsto_nhds_unique (hy (s * t)) (by simp only [Pi.mul_apply, map_mul]; exact (hy s).mul (hy t))
  · exact tendsto_nhds_unique (hy 0) (by simp only [Pi.zero_apply, map_zero]; exact tendsto_const_nhds)
  · intro s t
    exact tendsto_nhds_unique (hy (s + t)) (by simp only [Pi.add_apply, map_add]; exact (hy s).add (hy t))
end ArtinGaloisProofs.LimitPointExistence
