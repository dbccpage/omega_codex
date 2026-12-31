import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.RealAngle
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj

section ser
variable {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k))

def Z2 : ℝ := ∑' p : PS Tw, RamanujanSelberg.q p.1.1 ^ (-(2 * ((p.2 : ℝ) + 1)))

theorem summable_residue_card_pow_neg_two : Summable fun p : PS Tw => RamanujanSelberg.q p.1.1 ^ (-(2 * ((p.2 : ℝ) + 1))) :=
  summable_residue_card_pow_off_bad_places Tw (by norm_num : (1 : ℝ) < 2)

theorem Z2_nn : 0 ≤ Z2 Tw := tsum_nonneg fun p => by have := qpos p.1.1; positivity

theorem q_re_le {w : RamanujanSelberg.Pl k} {m : ℕ} {x : ℝ} (hx : 2 ≤ x) :
    RamanujanSelberg.q w ^ (-(x * ((m : ℝ) + 1))) ≤ RamanujanSelberg.q w ^ (-(2 * ((m : ℝ) + 1))) := by
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₁₈ w).le ?_
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

variable {Tw Sig}
variable (a : Dat k) (t : Tw.Dat) {N : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb) (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1)
  (hN : ∀ w, (t w).card = N) (ha : ∀ w m, 0 < m → ‖a w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2))
include hCb ht hN ha

theorem summable_series_of_two_le_re {u : ℂ} (hu : 2 ≤ u.re) : Summable (ser Tw Sig a t u) := by
  refine Summable.of_norm_bounded ((summable_residue_card_pow_neg_two Tw).mul_left (N * Cb)) fun p => ?_
  exact (ser_bd Tw Sig a t hCb ht hN ha u p).trans (mul_le_mul_of_nonneg_left (q_re_le hu) (by positivity))

theorem ser_tsum_bd {u : ℂ} (hu : 2 ≤ u.re) : ‖∑' p, ser Tw Sig a t u p‖ ≤ N * Cb * Z2 Tw := by
  rw [Z2, ← tsum_mul_left]
  refine tsum_of_norm_bounded ((summable_residue_card_pow_neg_two Tw).mul_left (N * Cb)).hasSum fun p => ?_
  exact (ser_bd Tw Sig a t hCb ht hN ha u p).trans (mul_le_mul_of_nonneg_left (q_re_le hu) (by positivity))

theorem twistedPartialEulerProduct_lower {u : ℂ} (hu : 2 ≤ u.re) : Real.exp (-(N * Cb * Z2 Tw)) ≤ ‖TwistedPartialEulerProduct Tw Sig a t u‖ := by
  rw [twistedPartialEulerProduct_eq, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have := ser_tsum_bd (Sig := Sig) a t hCb ht hN ha hu
  have := Complex.abs_re_le_norm (∑' p, ser Tw Sig a t u p)
  rw [abs_le] at this
  linarith

theorem twistedPartialEulerProduct_upper {u : ℂ} (hu : 2 ≤ u.re) : ‖TwistedPartialEulerProduct Tw Sig a t u‖ ≤ Real.exp (N * Cb * Z2 Tw) := by
  rw [twistedPartialEulerProduct_eq, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have := ser_tsum_bd (Sig := Sig) a t hCb ht hN ha hu
  exact (Complex.re_le_norm _).trans this

end ser

section diff
variable {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower k} {Sig : Finset (RamanujanSelberg.Pl k)}

def hterm (Tw : Tower k) (Δ : Dat k) (t t' : Tw.Dat) (u : ℂ) (p : PS Tw) : ℂ :=
  co Tw Δ t t' p.1 (p.2 + 1) * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(((p.2 + 1 : ℕ) : ℂ) * u))

theorem ser_diff {r : ℕ} (dat : Option (Fin r) → Dat k) (Δ : Dat k)
    (hΔ : ∀ w, w ∉ Sig → ∀ m, 0 < m → Δ w m = dat none w m - ∑ i, dat (some i) w m)
    (hΔS : ∀ w ∈ Sig, ∀ m, Δ w m = 0) (t t' : Tw.Dat) (u : ℂ) (p : PS Tw) :
    (ser Tw Sig (dat none) t u p - ser Tw Sig (dat none) t' u p) -
      ∑ i, (ser Tw Sig (dat (some i)) t u p - ser Tw Sig (dat (some i)) t' u p) = hterm Tw Δ t t' u p := by
  have hq := qpos p.1.1
  have hqc : ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold ser hterm co
  by_cases hs : p.1.1 ∈ Sig
  · simp [hs, hΔS _ hs]
  · simp only [hs, if_false]
    rw [hΔ _ hs _ (Nat.succ_pos _)]
    have e1 : ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (((p.2 : ℂ) + 1) * (1 / 2 + u)) =
        (((RamanujanSelberg.q p.1.1 ^ ((((p.2 + 1 : ℕ) : ℝ)) / 2) : ℝ)) : ℂ) *
          ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (((p.2 + 1 : ℕ) : ℂ) * u) := by
      rw [Complex.ofReal_cpow hq.le, ← Complex.cpow_add _ _ hqc]
      congr 1; push_cast; ring
    have e2 : ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(((p.2 + 1 : ℕ) : ℂ) * u)) =
        (((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (((p.2 + 1 : ℕ) : ℂ) * u))⁻¹ := Complex.cpow_neg _ _
    have h3 : ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (((p.2 + 1 : ℕ) : ℂ) * u) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    have h4 : (((RamanujanSelberg.q p.1.1 ^ ((((p.2 + 1 : ℕ) : ℝ)) / 2) : ℝ)) : ℂ) ≠ 0 := by
      have : 0 < RamanujanSelberg.q p.1.1 ^ ((((p.2 + 1 : ℕ) : ℝ)) / 2) := Real.rpow_pos_of_pos hq _
      exact_mod_cast this.ne'
    have h5 : ((p.2 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p.2
    rw [e1, e2]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    push_cast
    field_simp

end diff

section trunc
variable {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower k}

theorem trunc_eq (Δ : Dat k) (Y : ℝ) (t t' : Tw.Dat) (u : ℂ) :
    hd Tw Δ Y t t' u = ∑' p : PS Tw, if RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y then hterm Tw Δ t t' u p else 0 := by
  set A : Set (PS Tw) := {p | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y} with hA
  set f : PS Tw → ℂ := A.indicator fun p => co Tw Δ t t' p.1 p.2 * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(p.2 * u)) with hf
  set e : PS Tw → PS Tw := fun p => (p.1, p.2 + 1) with he
  have hinj : Function.Injective e := fun p q h => by
    simp only [he, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have hsupp : Function.support f ⊆ Set.range e := by
    intro p hp
    have hpA : p ∈ A := by
      by_contra h; exact hp (by rw [hf]; exact Set.indicator_of_notMem h _)
    refine ⟨(p.1, p.2 - 1), ?_⟩
    simp only [he]
    exact Prod.ext rfl (by have := hpA.1; omega)
  have hfin : (Function.support f).Finite := (finite_primePowers_le Tw Y).subset fun p hp => by
    by_contra h; exact hp (by rw [hf]; exact Set.indicator_of_notMem h _)
  have h1 : ∀ p : PS Tw, (if RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y then hterm Tw Δ t t' u p else 0) = f (e p) := by
    intro p
    have hmem : e p ∈ A ↔ RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y := by
      simp only [hA, he, Set.mem_setOf_eq]; exact ⟨fun h => h.2, fun h => ⟨Nat.succ_pos _, h⟩⟩
    rw [hf, Set.indicator_apply]
    by_cases h : RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y
    · rw [if_pos h, if_pos (hmem.2 h)]; rfl
    · rw [if_neg h, if_neg (mt hmem.1 h)]
  rw [tsum_congr h1, hinj.tsum_eq hsupp, tsum_eq_finsum hfin, hf, ← finsum_mem_def]
  rfl

variable (Δ : Dat k) (t t' : Tw.Dat) {N : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb)
  (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1) (ht' : ∀ w, ∀ z ∈ t' w, ‖z‖ = 1) (hN : ∀ w, (t w).card = N)
  (hN' : ∀ w, (t' w).card = N) (hΔb : ∀ w m, 0 < m → ‖Δ w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2))
include hCb ht ht' hN hN' hΔb

theorem norm_differenceTerm_le (u : ℂ) (p : PS Tw) :
    ‖hterm Tw Δ t t' u p‖ ≤ 2 * N * Cb * RamanujanSelberg.q p.1.1 ^ (-(u.re * ((p.2 : ℝ) + 1))) := by
  unfold hterm
  rw [norm_mul, norm_residueCard_cpow₃]
  refine mul_le_mul (co_bd Tw Δ t t' hCb ht ht' hN hN' hΔb p.1 (p.2 + 1) (Nat.succ_pos _)) (le_of_eq ?_)
    (Real.rpow_nonneg (qpos _).le _) (by positivity)
  congr 1; simp; ring

theorem summable_hterm {u : ℂ} (hu : 2 ≤ u.re) : Summable (hterm Tw Δ t t' u) :=
  Summable.of_norm_bounded ((summable_residue_card_pow_neg_two Tw).mul_left (2 * N * Cb)) fun p =>
    (norm_differenceTerm_le Δ t t' hCb ht ht' hN hN' hΔb u p).trans (mul_le_mul_of_nonneg_left (q_re_le hu) (by positivity))

theorem tail_bd {Y : ℝ} (hY : 0 < Y) {u : ℂ} (hu : 3 ≤ u.re) :
    ‖(∑' p, hterm Tw Δ t t' u p) - hd Tw Δ Y t t' u‖ ≤ 2 * N * Cb * Z2 Tw / Y := by
  have hs := summable_hterm Δ t t' hCb ht ht' hN hN' hΔb (by linarith : 2 ≤ u.re)
  have hbd : ∀ p : PS Tw, ‖(if RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y then hterm Tw Δ t t' u p else 0)‖ ≤
      ‖hterm Tw Δ t t' u p‖ := fun p => by split_ifs <;> simp
  have hs2 : Summable fun p : PS Tw => if RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y then hterm Tw Δ t t' u p else 0 :=
    Summable.of_norm_bounded hs.norm hbd
  rw [trunc_eq, ← Summable.tsum_sub hs hs2]
  have key : ∀ p : PS Tw, ‖hterm Tw Δ t t' u p - (if RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y then hterm Tw Δ t t' u p else 0)‖ ≤
      2 * N * Cb / Y * RamanujanSelberg.q p.1.1 ^ (-(2 * ((p.2 : ℝ) + 1))) := by
    intro p
    have hq := qpos p.1.1
    split_ifs with h
    · simp only [sub_self, norm_zero]; positivity
    · rw [sub_zero]
      refine (norm_differenceTerm_le Δ t t' hCb ht ht' hN hN' hΔb u p).trans ?_
      push_neg at h
      have e1 : RamanujanSelberg.q p.1.1 ^ (-(u.re * ((p.2 : ℝ) + 1))) ≤
          RamanujanSelberg.q p.1.1 ^ (-(2 * ((p.2 : ℝ) + 1))) * (RamanujanSelberg.q p.1.1 ^ (p.2 + 1))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
        refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₁₈ p.1.1).le ?_
        have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
        push_cast; nlinarith
      have e2 : (RamanujanSelberg.q p.1.1 ^ (p.2 + 1))⁻¹ ≤ Y⁻¹ := inv_anti₀ hY h.le
      calc 2 * N * Cb * RamanujanSelberg.q p.1.1 ^ (-(u.re * ((p.2 : ℝ) + 1)))
          ≤ 2 * N * Cb * (RamanujanSelberg.q p.1.1 ^ (-(2 * ((p.2 : ℝ) + 1))) * Y⁻¹) := by
            refine mul_le_mul_of_nonneg_left (e1.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = _ := by ring
  calc ‖∑' p, (hterm Tw Δ t t' u p - if RamanujanSelberg.q p.1.1 ^ (p.2 + 1) ≤ Y then hterm Tw Δ t t' u p else 0)‖
      ≤ ∑' p : PS Tw, 2 * N * Cb / Y * RamanujanSelberg.q p.1.1 ^ (-(2 * ((p.2 : ℝ) + 1))) :=
        tsum_of_norm_bounded ((summable_residue_card_pow_neg_two Tw).mul_left _).hasSum key
    _ = _ := by rw [tsum_mul_left, Z2]; ring

end trunc

end ArtinGaloisProofs.TowerRankinSelbergBounds
