import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.MeanInvariance
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero MeasureTheory
open ArtinAllFieldsProofs.Z (mean nrm shell)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
open ArtinAllFieldsLemmas.TateLocalFunctionalEquation
open scoped Classical
namespace ArtinAllFieldsLemmas.GLOneTateZetaIntegral

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

theorem eq_one_of_small {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 / 2) : z = 1 := by
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ 2 ^ k - 1‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : z ^ 2 ^ (k + 1) - 1 = (z ^ 2 ^ k - 1) * (2 + (z ^ 2 ^ k - 1)) := by rw [pow_succ, pow_mul]; ring
      have h1 : 2 - ‖z ^ 2 ^ k - 1‖ ≤ ‖2 + (z ^ 2 ^ k - 1)‖ := by
        simpa using norm_sub_norm_le (2 : ℂ) (-(z ^ 2 ^ k - 1))
      rw [e, norm_mul, pow_succ]
      nlinarith [h (2 ^ k), norm_nonneg (z ^ 2 ^ k - 1)]
  by_contra hz
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ hp] at hk
  linarith [key k, h (2 ^ k)]

theorem mem_shell {n : ℤ} {x : (w.adicCompletion K)} : x ∈ shell w n ↔ Valued.v x = exp (-n) := Iff.rfl

theorem shell_ne {n : ℤ} {x : (w.adicCompletion K)} (h : x ∈ shell w n) : x ≠ 0 := by
  rintro rfl
  simp [mem_shell] at h
  exact exp_ne_zero h.symm

theorem shell_add {n m : ℤ} (hm : n < m) (x : (w.adicCompletion K)) {y : (w.adicCompletion K)} (hy : y ∈ B w m) :
    x + y ∈ shell w n ↔ x ∈ shell w n := by
  have key : ∀ a b : (w.adicCompletion K), b ∈ B w m → a ∈ shell w n → a + b ∈ shell w n := fun a b hb ha => by
    rw [mem_shell] at ha ⊢
    rw [Valuation.map_add_eq_of_lt_left]
    · exact ha
    · rw [ha]; exact lt_of_le_of_lt (mem_B.1 hb) (exp_lt_exp.2 (by omega))
  exact ⟨fun h => by simpa using key _ _ (neg_mem hy) h, key x y hy⟩

theorem sc_shell (n : ℤ) : IsSchwartzWithLevels ((shell w n).indicator (1 : (w.adicCompletion K) → ℂ)) := by
  refine ⟨⟨n + 1, fun x y hy => ?_⟩, n, fun x hx => ?_⟩
  · simp only [Set.indicator_apply, shell_add (lt_add_one n) x hy, Pi.one_apply]
  · exact mem_B.2 (mem_shell.1 (Set.mem_of_indicator_ne_zero hx)).le

theorem exists_ker (c : (w.adicCompletion K)ˣ →* ℂˣ) (hc : Continuous c) :
    ∃ n : ℤ, 1 ≤ n ∧ ∀ u : (w.adicCompletion K)ˣ, (u : (w.adicCompletion K)) - 1 ∈ B w n → c u = 1 := by
  have h : ∀ᶠ u : (w.adicCompletion K)ˣ in 𝓝 1, ‖(c u : ℂ) - 1‖ < 1 / 2 := by
    have t : Tendsto (fun u : (w.adicCompletion K)ˣ => ‖(c u : ℂ) - 1‖) (𝓝 1) (𝓝 0) :=
      ((Units.continuous_val.comp hc).sub continuous_const).norm.tendsto' _ _ (by simp)
    exact t.eventually (gt_mem_nhds (by norm_num))
  rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at h
  obtain ⟨n, hn⟩ := exists_B_subset (((continuous_add_const (1 : (w.adicCompletion K))).tendsto' 0 _ (by simp)) h)
  refine ⟨max n 1, le_max_right _ _, fun u hu => Units.ext (eq_one_of_small fun k => ?_)⟩
  have u1 : (u : (w.adicCompletion K)) ∈ B w 0 := by
    have := add_mem (B_mono (show (0 : ℤ) ≤ max n 1 from zero_le_one.trans (le_max_right _ _)) hu)
      (mem_B.2 (show Valued.v (1 : (w.adicCompletion K)) ≤ exp (-0) by simp))
    simpa using this
  have p : ∀ j : ℕ, ((u ^ j : (w.adicCompletion K)ˣ) : (w.adicCompletion K)) - 1 ∈ B w (max n 1) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have := add_mem (B_mul ih u1) (show (u : (w.adicCompletion K)) - 1 ∈ B w (max n 1 + 0) by rwa [add_zero])
      rw [add_zero] at this
      convert this using 1
      rw [pow_succ, Units.val_mul]
      ring
  have := hn (B_mono (le_max_left n 1) (p k)) (u ^ k) (by simp)
  simpa using this

theorem sc_part {c : (w.adicCompletion K)ˣ →* ℂˣ} (hc : Continuous c) {f : (w.adicCompletion K) → ℂ} (hf : ArtinAllFieldsProofs.Z.IsLocalSchwartz w f) (n : ℤ) :
    IsSchwartzWithLevels ((shell w n).indicator fun x => f x * quasiCharacterFun c x) := by
  obtain ⟨m, m1, hm⟩ := exists_ker c hc
  have i : Inv (n + m) ((shell w n).indicator (quasiCharacterFun c)) := fun x y hy => by
    have hl : n < n + m := by omega
    simp only [Set.indicator_apply, shell_add hl x hy]
    split_ifs with hx
    · have x0 := shell_ne hx
      have xy0 := shell_ne ((shell_add hl x hy).2 hx)
      simp only [quasiCharacterFun, dif_neg x0, dif_neg xy0]
      have e : Units.mk0 (x + y) xy0 = Units.mk0 x x0 * Units.mk0 ((x + y) / x) (div_ne_zero xy0 x0) :=
        Units.ext (by simp [mul_div_cancel₀, x0])
      rw [e, map_mul, hm (Units.mk0 ((x + y) / x) (div_ne_zero xy0 x0)) ?_, mul_one]
      rw [Units.val_mk0, show (x + y) / x - 1 = x⁻¹ * y by field_simp; ring,
        mem_B_iff_mul (v := -n) (by rw [map_inv₀, mem_shell.1 hx, ← exp_neg]), sub_neg_eq_add, add_comm]
      exact hy
    · rfl
  have e : ((shell w n).indicator fun x => f x * quasiCharacterFun c x) = fun x => f x * (shell w n).indicator (quasiCharacterFun c) x := by
    funext x
    simp [Set.indicator_apply]
  exact e ▸ (IsSchwartzWithLevels.isSchwartzWithLevels_of_schwartz hf).mul_inv_fun i

theorem exists_count : ∀ F : (w.adicCompletion K) → ℂ, IsSchwartzWithLevels F → ∃ n : ℤ, ∃ T : Finset ((w.adicCompletion K) ⧸ B w n), T.Nonempty ∧
    (∀ q ∈ T, q.out ∈ shell w 0) ∧ idx w n * mean w ((shell w 0).indicator 1) = T.card ∧
    ∀ u ∈ shell w 0, idx w n * mean w ((shell w 0).indicator F) = ∑ q ∈ T, F (u * q.out) := fun F hF => by
  obtain ⟨m, hm⟩ := hF.1
  set n := max m 1
  have i1 : Inv n ((shell w 0).indicator (1 : (w.adicCompletion K) → ℂ)) := fun x y hy => by
    simp only [Set.indicator_apply, shell_add (lt_of_lt_of_le zero_lt_one (le_max_right m 1)) x hy, Pi.one_apply]
  have n0 : 0 ≤ n := zero_le_one.trans (le_max_right _ _)
  have fin := finite_sum (sc_shell (w := w) 0) i1
  have memT : ∀ q : (w.adicCompletion K) ⧸ B w n, q ∈ fin.toFinset ↔ q.out ∈ shell w 0 := fun q => by
    simp
  refine ⟨n, fin.toFinset, ⟨((1 : (w.adicCompletion K)) : (w.adicCompletion K) ⧸ B w n), (memT _).2 ?_⟩, fun q hq => (memT q).1 hq, ?_, fun u hu => ?_⟩
  · obtain ⟨y, e⟩ := QuotientAddGroup.mk_out_eq_add (B w n) (1 : (w.adicCompletion K))
    rw [e, shell_add (lt_of_lt_of_le zero_lt_one (le_max_right m 1)) _ y.2]
    simp [mem_shell]
  · rw [mean_sum (sc_shell 0) n0 i1, finsum_eq_sum _ fin]
    exact (Finset.sum_congr rfl fun q hq => Set.indicator_of_mem ((memT q).1 hq) _).trans (by simp)
  have u0 := shell_ne hu
  have sh : ∀ x, u * x ∈ shell w 0 ↔ x ∈ shell w 0 := fun x => by simp [mem_shell, mem_shell.1 hu]
  have sF : IsSchwartzWithLevels ((shell w 0).indicator F) := by
    have : (shell w 0).indicator F = fun x => F x * (shell w 0).indicator (1 : (w.adicCompletion K) → ℂ) x := by
      funext x; simp [Set.indicator_apply]
    exact this ▸ hF.mul_inv_fun i1
  have iF : Inv n (fun x => (shell w 0).indicator F (u * x)) := fun x y hy => by
    have hy' : u * y ∈ B w n := (mem_B_iff_mul (v := 0) (mem_shell.1 hu)).2 (by simpa using hy)
    simp only [mul_add, Set.indicator_apply, shell_add (lt_of_lt_of_le zero_lt_one (le_max_right m 1)) _ hy',
      hm.mono (le_max_left m 1) _ _ hy']
  have e := mean_mul (v := 0) (mem_shell.1 hu) sF
  rw [neg_zero, vol_zero, one_mul] at e
  rw [← e, mean_sum (sF.comp_mul u0) n0 iF,
    finsum_eq_sum_of_support_subset _ (s := fin.toFinset) fun q hq =>
      (memT q).2 ((sh _).1 (Set.mem_of_indicator_ne_zero hq))]
  exact Finset.sum_congr rfl fun q hq => Set.indicator_of_mem ((sh _).2 ((memT q).1 hq)) _

end ArtinAllFieldsLemmas.GLOneTateZetaIntegral
