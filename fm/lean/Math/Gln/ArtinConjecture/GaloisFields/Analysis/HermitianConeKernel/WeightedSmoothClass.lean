import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SegmentHomotopy
set_option autoImplicit false
open Set Filter Topology Complex
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.z6ker

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Pm : Type}

def IsWeightedSmooth (U B : Set E) (S : Set Pm) (wt : Pm → ℝ) (h : E → Pm → ℂ) : Prop :=
  (∀ p ∈ S, ContDiffOn ℝ ∞ (fun y => h y p) U) ∧
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ B, ∀ p ∈ S, ‖iteratedFDeriv ℝ k (fun y => h y p) y‖ ≤ C * wt p

variable {U B : Set E} {S : Set Pm}

theorem le_inf (k : ℕ) : ((k : ℕ∞ω)) ≤ ∞ := by exact_mod_cast le_top

theorem cl_mono {wt wt' : Pm → ℝ} {h : E → Pm → ℂ} (hc : IsWeightedSmooth U B S wt h) (hw : ∀ p ∈ S, wt p ≤ wt' p) :
    IsWeightedSmooth U B S wt' h :=
  ⟨hc.1, fun k => by
    obtain ⟨C, hC, hb⟩ := hc.2 k
    exact ⟨C, hC, fun y hy p hp => (hb y hy p hp).trans (mul_le_mul_of_nonneg_left (hw p hp) hC)⟩⟩

theorem cl_par {wt : Pm → ℝ} (hwt : ∀ p ∈ S, 0 ≤ wt p) (f : Pm → ℂ) (A : ℝ) (hf : ∀ p ∈ S, ‖f p‖ ≤ A * wt p) :
    IsWeightedSmooth U B S wt (fun _ p => f p) := by
  refine ⟨fun p _ => contDiffOn_const, fun k => ⟨max A 0, le_max_right _ _, fun y _ p hp => ?_⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero]
    exact (hf p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hwt p hp))
  · rw [iteratedFDeriv_const_of_ne hk.ne' (f p)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (le_max_right _ _) (hwt p hp)

theorem cl_smooth (hU : IsOpen U) (hB : IsCompact B) (hBU : B ⊆ U) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    IsWeightedSmooth U B S (fun _ => 1) (fun y _ => g y) := by
  refine ⟨fun _ _ => hg, fun k => ?_⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ k g) U := by
    have := hg.continuousOn_iteratedFDerivWithin (m := k) (le_inf k) hU.uniqueDiffOn
    exact this.congr (fun y hy => (iteratedFDerivWithin_of_isOpen k hU hy).symm)
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (hc.mono hBU)
  exact ⟨max C 0, le_max_right _ _, fun y hy _ _ => by rw [mul_one]; exact (hC y hy).trans (le_max_left _ _)⟩

theorem cl_add (hU : IsOpen U) (hBU : B ⊆ U) {wt : Pm → ℝ} {h g : E → Pm → ℂ}
    (hh : IsWeightedSmooth U B S wt h) (hg : IsWeightedSmooth U B S wt g) : IsWeightedSmooth U B S wt (fun y p => h y p + g y p) := by
  refine ⟨fun p hp => (hh.1 p hp).add (hg.1 p hp), fun k => ?_⟩
  obtain ⟨C1, h1, b1⟩ := hh.2 k
  obtain ⟨C2, h2, b2⟩ := hg.2 k
  refine ⟨C1 + C2, add_nonneg h1 h2, fun y hy p hp => ?_⟩
  have ha := ((hh.1 p hp).contDiffAt (hU.mem_nhds (hBU hy))).of_le (le_inf k)
  have hb := ((hg.1 p hp).contDiffAt (hU.mem_nhds (hBU hy))).of_le (le_inf k)
  have e : (fun y => h y p + g y p) = (fun y => h y p) + (fun y => g y p) := rfl
  rw [e, iteratedFDeriv_add_apply ha hb]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ C1 * wt p + C2 * wt p := add_le_add (b1 y hy p hp) (b2 y hy p hp)
    _ = _ := by ring

theorem cl_mul (hU : IsOpen U) (hBU : B ⊆ U) {wt wt' : Pm → ℝ} (hwt : ∀ p ∈ S, 0 ≤ wt p)
    {h g : E → Pm → ℂ} (hh : IsWeightedSmooth U B S wt h) (hg : IsWeightedSmooth U B S wt' g) :
    IsWeightedSmooth U B S (fun p => wt p * wt' p) (fun y p => h y p * g y p) := by
  refine ⟨fun p hp => (hh.1 p hp).mul (hg.1 p hp), fun k => ?_⟩
  choose C1 h1 b1 using hh.2
  choose C2 h2 b2 using hg.2
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C1 i * C2 (k - i), ?_, fun y hy p hp => ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h1 i)) (h2 _)
  have hyU := hBU hy
  have key := norm_iteratedFDerivWithin_mul_le (hh.1 p hp) (hg.1 p hp) hU.uniqueDiffOn hyU (le_inf k)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hyU] at key
  refine key.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have a1 := b1 i y hy p hp
  have a2 := b2 (k - i) y hy p hp
  have := mul_le_mul a1 a2 (norm_nonneg _) (mul_nonneg (h1 i) (hwt p hp))
  have hc : (0:ℝ) ≤ k.choose i := Nat.cast_nonneg _
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => h y p) y‖ * ‖iteratedFDeriv ℝ (k - i) (fun y => g y p) y‖
      ≤ (k.choose i : ℝ) * (C1 i * wt p * (C2 (k - i) * wt' p)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hc
    _ = (k.choose i : ℝ) * C1 i * C2 (k - i) * (wt p * wt' p) := by ring

theorem cl_zero {wt : Pm → ℝ} (hwt : ∀ p ∈ S, 0 ≤ wt p) : IsWeightedSmooth U B S wt (fun _ _ => 0) :=
  cl_par hwt (fun _ => 0) 0 (fun p _ => by simp)

theorem cl_sum (hU : IsOpen U) (hBU : B ⊆ U) {wt : Pm → ℝ} (hwt : ∀ p ∈ S, 0 ≤ wt p) {ι : Type} (s : Finset ι)
    {h : ι → E → Pm → ℂ} (hh : ∀ i ∈ s, IsWeightedSmooth U B S wt (h i)) : IsWeightedSmooth U B S wt (fun y p => ∑ i ∈ s, h i y p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cl_zero (U := U) (B := B) hwt
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact cl_add hU hBU (hh a (Finset.mem_insert_self a s)) (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

theorem cl_eval (hU : IsOpen U) (hBU : B ⊆ U) {wt : Pm → ℝ} (hwt : ∀ p ∈ S, 1 ≤ wt p) {σ : Type}
    {v : σ → E → Pm → ℂ} (hv : ∀ i, IsWeightedSmooth U B S wt (v i)) (P : MvPolynomial σ ℂ) :
    ∃ D : ℕ, IsWeightedSmooth U B S (fun p => wt p ^ D) (fun y p => MvPolynomial.eval (fun i => v i y p) P) := by
  have h0 : ∀ p ∈ S, 0 ≤ wt p := fun p hp => zero_le_one.trans (hwt p hp)
  have hmono : ∀ {D D' : ℕ}, D ≤ D' → ∀ p ∈ S, wt p ^ D ≤ wt p ^ D' :=
    fun hD p hp => pow_le_pow_right₀ (hwt p hp) hD
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    simp only [MvPolynomial.eval_C]
    exact cl_par (fun p hp => by positivity) (fun _ => a) ‖a‖ (fun p _ => by simp)
  | add P Q hP hQ =>
    obtain ⟨D1, h1⟩ := hP
    obtain ⟨D2, h2⟩ := hQ
    refine ⟨max D1 D2, ?_⟩
    simp only [map_add]
    exact cl_add hU hBU (cl_mono h1 (hmono (le_max_left _ _))) (cl_mono h2 (hmono (le_max_right _ _)))
  | mul_X P i hP =>
    obtain ⟨D, h1⟩ := hP
    refine ⟨D + 1, ?_⟩
    simp only [map_mul, MvPolynomial.eval_X]
    have := cl_mul hU hBU (fun p hp => pow_nonneg (h0 p hp) D) h1 (hv i)
    exact cl_mono this (fun p _ => by rw [pow_succ])

theorem norm_iter_cexp (n : ℕ) (z : ℂ) : ‖iteratedFDeriv ℝ n cexp z‖ = ‖cexp z‖ := by
  have h1 : ContDiffAt ℂ n Complex.exp z := Complex.contDiff_exp.contDiffAt
  rw [← h1.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h2 := iteratedDeriv_cexp_const_mul n 1
  simp only [one_mul, one_pow] at h2
  rw [h2]

theorem cl_exp (hU : IsOpen U) (hBU : B ⊆ U) {wt : Pm → ℝ} (hwt : ∀ p ∈ S, 1 ≤ wt p) {φ : E → Pm → ℂ}
    (hφ : IsWeightedSmooth U B S wt φ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ B, ∀ p ∈ S,
      ‖iteratedFDeriv ℝ k (fun y => cexp (φ y p)) y‖ ≤ C * ‖cexp (φ y p)‖ * wt p ^ k := by
  choose C hC0 hb using hφ.2
  set A : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), C i with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), C i := Finset.sum_nonneg fun i _ => hC0 i
    linarith
  refine ⟨k.factorial * A ^ k, by positivity, fun y hy p hp => ?_⟩
  have hyU := hBU hy
  have hD1 : 1 ≤ A * wt p := one_le_mul_of_one_le_of_one_le hA1 (hwt p hp)
  have key := norm_iteratedFDerivWithin_comp_le (g := cexp) (f := fun y => φ y p) (n := k) (N := ∞)
    (t := univ) (Complex.contDiff_exp.contDiffOn) (hφ.1 p hp) (le_inf k) uniqueDiffOn_univ hU.uniqueDiffOn
    (mapsTo_univ _ _) hyU (C := ‖cexp (φ y p)‖) (D := A * wt p)
    (fun i _ => by rw [iteratedFDerivWithin_univ, norm_iter_cexp])
    (fun i hi1 hik => by
      rw [iteratedFDerivWithin_of_isOpen _ hU hyU]
      calc _ ≤ C i * wt p := hb i y hy p hp
        _ ≤ A * wt p := by
          refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (hwt p hp))
          have : C i ≤ ∑ j ∈ Finset.range (k + 1), C j :=
            Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
          linarith
        _ ≤ (A * wt p) ^ i := le_self_pow₀ hD1 (by omega))
  rw [iteratedFDerivWithin_of_isOpen _ hU hyU] at key
  calc _ ≤ _ := key
    _ = k.factorial * A ^ k * ‖cexp (φ y p)‖ * wt p ^ k := by rw [mul_pow]; ring

end ArtinGaloisProofs.z6ker
