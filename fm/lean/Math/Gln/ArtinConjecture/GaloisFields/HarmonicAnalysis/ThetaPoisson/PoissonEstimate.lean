import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.LatticeSummability
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex MeasureTheory
open scoped Nat
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_norm_tsum_sub_integral_le_pow [Nonempty J] (Λ : Submodule ℤ (J → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b₀ : Module.Basis ι ℤ Λ) (x : J → ℂ) (d : J →₀ ℕ) (C : Set (J → J → ℂ)) (hC : C ⊆ ArtinGalois.Z.Dom J)
    (hCc : IsCompact C) :
    ∃ κ : ℂ, ∀ M : ℕ, ∃ c : ℝ, ∀ H ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖(∑' y : Λ, ga d H r (x + y)) - κ * ∫ l : J → ℂ, ga d H r l‖ ≤ c * r ^ M := by
  set b := b₀.ofZLatticeBasis ℝ Λ
  have := Module.Finite.of_basis b
  set V := (volume : Measure (J → ℂ)).real (ZSpan.fundamentalDomain b)
  have V0 : 0 < V := by
    have h1 : V ≠ 0 := (measureReal_ne_zero_iff (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne).2
      (ZSpan.measure_fundamentalDomain_ne_zero b)
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm h1)
  refine ⟨((V : ℂ))⁻¹, fun M => ?_⟩
  set n := Module.finrank ℝ (J → ℂ)
  set q := Fintype.card ι
  set D := ∑ j ∈ d.support, d j
  set T := n + q + 1
  set N := 2 * M + 2 * q + D + n
  set W := ∑ i, ‖b i‖
  obtain ⟨K, hK⟩ := Phi_bound d C hC hCc (2 * N) W (by positivity) (by positivity) T
  have hKi : ∀ H ∈ C, ∀ i, ∀ v : J → ℂ, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 * N → ‖Phi d H 1 v (b i) ζ‖ * (1 + ‖v‖) ^ T ≤ K :=
    fun H hH i v ζ hζ => hK H hH v (b i) ζ
      (Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) hζ
  set I := ∫ l : J → ℂ, 1 / (1 + ‖l‖) ^ T
  have I0 : 0 ≤ I := integral_nonneg fun l => by positivity
  set P := ∑' k : ι → ℤ, ∏ j, 1 / (1 + |(k j : ℝ)|) ^ 2
  have hq : Module.finrank ℤ Λ = q := Module.finrank_eq_card_basis b₀
  have hTn : n < T := by omega
  have hTq : Module.finrank ℤ Λ < T := by omega
  refine ⟨V⁻¹ * (K * I * 4 ^ q) * P, fun H hH r hr0 hr1 => ?_⟩
  have hW : (0 : ℝ) ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hK00 : ∀ v : J → ℂ, ‖Phi d H 1 v 0 0‖ * (1 + ‖v‖) ^ T ≤ K := fun v =>
    hK H hH v 0 0 (by rw [norm_zero]; exact hW) (by rw [norm_zero]; positivity)
  have K0 : 0 ≤ K := le_trans (by positivity) (hK00 0)
  set s := Real.sqrt r with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hr0
  have s1 : s ≤ 1 := Real.sqrt_le_one.2 hr1
  have ss : s ^ 2 = r := Real.sq_sqrt hr0.le
  set f : (J → ℂ) → ℂ := fun l => ga d H r (x + l) with hf
  have key : ∀ k : ι → ℤ, k ≠ 0 →
      ‖cf b volume k f‖ ≤ (K * I * 4 ^ q) * r ^ M * ∏ j, 1 / (1 + |(k j : ℝ)|) ^ 2 := by
    intro k hk
    obtain ⟨i, hki, hmax⟩ := max_coord k hk N (by omega)
    refine (fourierCoeff_bound b d H x r hr0 hr1 k i hki N T hTn K (hKi H hH i)).trans ?_
    have es : s ^ N * (s ^ D)⁻¹ * (s ^ n)⁻¹ = r ^ M * s ^ (2 * q) := by
      have : s ^ N = s ^ (2 * M) * s ^ (2 * q) * s ^ D * s ^ n := by
        rw [← pow_add, ← pow_add, ← pow_add]
      rw [this, pow_mul, ss]
      field_simp
    have hsq : s ^ (2 * q) ≤ 1 := pow_le_one₀ s0.le s1
    have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    set A := (1 / (2 * |(k i : ℝ)|)) ^ N
    set Pk := ∏ j, 1 / (1 + |(k j : ℝ)|) ^ 2
    have A0 : 0 ≤ A := by positivity
    have KI : 0 ≤ K * I := mul_nonneg K0 I0
    calc A * s ^ N * ((s ^ D)⁻¹ * K) * ((s ^ n)⁻¹ * I) / 2 ^ N
        = A * (s ^ N * (s ^ D)⁻¹ * (s ^ n)⁻¹) * (K * I) / 2 ^ N := by ring
      _ = A * (r ^ M * s ^ (2 * q)) * (K * I) / 2 ^ N := by rw [es]
      _ ≤ A * (r ^ M * 1) * (K * I) := by
          rw [div_le_iff₀ (by positivity)]
          have : A * (r ^ M * s ^ (2 * q)) * (K * I) ≤ A * (r ^ M * 1) * (K * I) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq (by positivity)) A0) KI
          have h0 : 0 ≤ A * (r ^ M * 1) * (K * I) := by positivity
          nlinarith
      _ ≤ (4 ^ q * Pk) * (r ^ M * 1) * (K * I) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (by positivity)) KI
      _ = _ := by ring
  have fi : Integrable f := f_int d H x 0 r hr0 hr1 T hTn K hK00
  have fc : Continuous f := (continuous_monomial_gaussian d H r).comp (continuous_const.add continuous_id)
  have hPs := prod_sum ι
  have fs : Summable fun k => cf b volume k f := by
    refine Summable.of_norm_bounded_eventually (hPs.mul_left ((K * I * 4 ^ q) * r ^ M)) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ι → ℤ)).subset fun k hk => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hk
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact absurd (key k hne) (not_le.2 hk)
  have fb : ∀ Kc : Set (J → ℂ), IsCompact Kc → ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ y ∈ Kc, ∀ k,
      ‖f (y + b.equivFun.symm fun i => (k i : ℝ))‖ ≤ u k := by
    intro Kc hKc
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    refine ⟨fun k => (s ^ D)⁻¹ * K * ((s ^ T)⁻¹ * ((1 + ‖x‖ + |R|) ^ T *
      (1 / (1 + ‖b.equivFun.symm fun i => (k i : ℝ)‖) ^ T))), ?_, fun y hy k => ?_⟩
    · exact (((lat_sum b₀ T hTq).mul_left ((1 + ‖x‖ + |R|) ^ T)).mul_left _).mul_left _
    set z := b.equivFun.symm fun i => (k i : ℝ)
    have h1 := f_bound d H x 0 r hr0 hr1 T K hK00 (y + z)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) K0))
    set a := ‖x + (y + z)‖
    have hsa : s * (1 + a) ≤ 1 + ‖s • (x + (y + z))‖ := by
      rw [norm_smul, Real.norm_of_nonneg s0.le]; nlinarith [norm_nonneg (x + (y + z))]
    have hy' : ‖y‖ ≤ |R| := (hR y hy).trans (le_abs_self R)
    have hz0 : ‖z‖ ≤ a + ‖x‖ + ‖y‖ := by
      calc ‖z‖ = ‖(x + (y + z)) - x - y‖ := by congr 1; abel
        _ ≤ ‖(x + (y + z)) - x‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ a + ‖x‖ + ‖y‖ := by linarith [norm_sub_le (x + (y + z)) x]
    have hz : 1 + ‖z‖ ≤ (1 + a) * (1 + ‖x‖ + |R|) := by
      nlinarith [norm_nonneg x, abs_nonneg R, norm_nonneg (x + (y + z)), norm_nonneg y]
    calc 1 / (1 + ‖s • (x + (y + z))‖) ^ T ≤ 1 / (s * (1 + a)) ^ T :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hsa T)
      _ = (s ^ T)⁻¹ * (1 / (1 + a) ^ T) := by rw [mul_pow]; field_simp
      _ ≤ (s ^ T)⁻¹ * ((1 + ‖x‖ + |R|) ^ T * (1 / (1 + ‖z‖) ^ T)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          calc (1 + ‖z‖) ^ T ≤ ((1 + a) * (1 + ‖x‖ + |R|)) ^ T := pow_le_pow_left₀ (by positivity) hz T
            _ = (1 + ‖x‖ + |R|) ^ T * (1 + a) ^ T := by rw [mul_pow, mul_comm]
  have hp := ClassFieldsTheory.Th.poisson b volume fc fi fb fs
  have hS : ∑' y : Λ, ga d H r (x + y) = ∑' k : ι → ℤ, f (b.equivFun.symm fun i => (k i : ℝ)) := by
    rw [← (b₀.equivFun.symm.toEquiv).tsum_eq (fun y : Λ => ga d H r (x + y))]
    refine tsum_congr fun k => ?_
    show ga d H r (x + ((b₀.equivFun.symm k : Λ) : J → ℂ)) = ga d H r (x + _)
    rw [ofZLatticeBasis_equivFun_symm_intCast]
  have hc0 : cf b volume 0 f = ∫ l, ga d H r l := by
    unfold cf
    simp only [ClassFieldsTheory.Th.ch, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    exact integral_add_left_eq_self (fun l => ga d H r l) x
  have hsplit := fs.tsum_eq_add_tsum_ite 0
  have hbound : ‖∑' k, ite (k = 0) 0 (cf b volume k f)‖ ≤ (K * I * 4 ^ q) * r ^ M * P :=
    tsum_of_norm_bounded (hPs.hasSum.mul_left ((K * I * 4 ^ q) * r ^ M)) fun k => by
      split_ifs with hk
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg K0 I0) (by positivity)) (by positivity))
          (Finset.prod_nonneg fun _ _ => by positivity)
      · exact key k hk
  have hV : (V : ℂ) ≠ 0 := by exact_mod_cast V0.ne'
  have h1 : (V : ℂ) * (∑' y : Λ, ga d H r (x + y)) = cf b volume 0 f + ∑' k, ite (k = 0) 0 (cf b volume k f) := by
    rw [hS, hp, ← hsplit]
    try rfl
  have e : (∑' y : Λ, ga d H r (x + y)) - (V : ℂ)⁻¹ * ∫ l, ga d H r l =
      (V : ℂ)⁻¹ * ∑' k, ite (k = 0) 0 (cf b volume k f) := by
    rw [← hc0]
    calc (∑' y : Λ, ga d H r (x + y)) - (V : ℂ)⁻¹ * cf b volume 0 f
        = (V : ℂ)⁻¹ * ((V : ℂ) * ∑' y : Λ, ga d H r (x + y)) - (V : ℂ)⁻¹ * cf b volume 0 f := by
          rw [← mul_assoc, inv_mul_cancel₀ hV, one_mul]
      _ = _ := by rw [h1]; ring
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg V0.le]
  calc V⁻¹ * ‖∑' k, ite (k = 0) 0 (cf b volume k f)‖ ≤ V⁻¹ * ((K * I * 4 ^ q) * r ^ M * P) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

theorem monoPois : MonomialPoisson := by
  intro J _ _ _ Λ _ _ x d C hC hCc
  classical
  exact exists_norm_tsum_sub_integral_le_pow Λ (Module.Free.chooseBasis ℤ Λ) x d C hC hCc

end ArtinGaloisProofs.ThetaPoissonAsymptotics
