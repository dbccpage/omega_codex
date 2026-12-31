import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Different
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocity

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat.IsCompl
open Rec Rec.LF Filter Topology WithZero
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime] {F K : Type} [Field F] [NumberField F] [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [FiniteDimensional ℚ_[p] K]

section
variable {v : Pl F} {j : F →+* K} (h : IsCompl p v j) (ι : ℂ →+* ℂ_[p]) (z : P.Roots p) (U : Unif p K)
include h

theorem eq_iff {x y} : ‖j x‖ = ‖j y‖ ↔ v.valuation F x = v.valuation F y := by simp only [le_antisymm_iff, h.le]

theorem eq_one {x} : ‖j x‖ = 1 ↔ v.valuation F x = 1 := by simpa using h.eq_iff (x := x) (y := 1)

theorem norm_eq {x : F} (x0 : x ≠ 0) : ‖j x‖ = ‖U.π‖ ^ ord v x := by
  obtain ⟨w, hw⟩ := v.valuation_exists_uniformizer F
  obtain ⟨y, hy⟩ := h.dense.exists_mem_open (IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 U.ne)) ⟨U.π, by simp⟩
  rw [mem_sphere_zero_iff_norm] at hy
  have : ‖j w‖ = ‖U.π‖ := (U.max _ (h.lt_one.2 (by rw [hw]; decide))).antisymm <| by
    rw [← hy, h.le, hw, ← lt_mul_exp_iff_le (by simp)]; exact h.lt_one.1 (hy ▸ U.lt)
  rw [← this, ← norm_zpow, ← map_zpow₀, h.eq_iff, map_zpow₀, hw, HeckeSeries₂.val_eq v x0, ← exp_zsmul]; simp

theorem exists_psi : ∃ a : K, ‖a‖ = 1 ∧ ∀ x, ι (Zeta.psi {v} x) = Rec.psi z (-(j x * a)) := by
  have cg {x y} (k : ‖j x - j y‖ ≤ 1) : Zeta.psi {v} x = Zeta.psi {v} y := by
    rw [← sub_add_cancel x y, HeckeSeries₂.psi_add (by simp), HeckeSeries₂.psi_eq_one (by simpa [← h.le_one] using k), one_mul]
  have sub {a b : K} (x : ‖a‖ ≤ 1) (y : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [x, y])
  choose t lt int using h.approx
  have one {b} (k : ‖b‖ ≤ 1) : ι (Zeta.psi {v} (t b)) = 1 := by
    rw [HeckeSeries₂.psi_eq_one (by simpa [← h.le_one] using sub (lt b).le ((norm_neg b).trans_le k)), map_one]
  let ψ : AddChar K ℂ_[p] := ⟨fun b => ι (Zeta.psi {v} (t b)), one (by simp), fun a b => by
    rw [← map_mul, ← HeckeSeries₂.psi_add (by simp), cg]
    exact (congrArg _ (by rw [map_add]; ring)).trans_le (sub (sub (lt (a + b)).le (lt a).le) (lt b).le)⟩
  have small {a : K} (k : ‖a‖ < 1) (b : K) : ∃ n : ℕ, ‖a ^ n * b‖ ≤ 1 :=
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one k).mul_const b).norm.eventually_le_const (by simp)).exists
  have tr (b : K) : Rec.psi z b = 1 ↔ ‖Algebra.trace ℚ_[p] K b‖ ≤ 1 := by
    rw [← z.ker, Rec.psi, PadicComplex.coe_eq, map_eq_one_iff _ (RingHom.injective _), Units.val_eq_one]
  have ker (b) : ψ b = 1 ↔ Rec.psi z b = 1 := by
    have e (n : ℕ) : ψ b ^ n = 1 ↔ ∃ m : ℤ, n * Algebra.trace ℚ F (t b) = m := by
      change ι _ ^ n = 1 ↔ _
      rw [← map_pow, map_eq_one_iff _ ι.injective, HeckeSeries₂.psi_eq (V := {v}) (t := t b) (by simp) (int b), ← Complex.exp_nat_mul,
        Complex.exp_eq_one_iff, mul_left_comm, mul_comm]
      exact exists_congr fun m => by rw [mul_left_inj' Complex.two_pi_I_ne_zero]; norm_cast
    obtain ⟨n, hn⟩ := small (a := p) (by rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']; exact Padic.norm_p_lt_one) b
    obtain ⟨m, hm⟩ := (e (p ^ n)).1 ((ψ.map_nsmul_eq_pow _ _).symm.trans (one (by simpa using hn)))
    rw [← pow_one (ψ b), e, ← one_mul (Rec.psi z b), ← Rec.psi_eq_one (z := z) (lt b).le, ← Rec.psi_add, sub_add_cancel,
      Rec.psi_eq_one (lt b).le, tr, ← h.trace (int b), Nat.cast_one, one_mul]
    refine ⟨fun ⟨m, k⟩ => by simpa [k] using Padic.norm_int_le_one m, fun k => ?_⟩
    obtain ⟨c, rfl⟩ := (Padic.norm_int_le_pow_iff_dvd (p := p) m n).1 (by
      rw [← Rat.cast_intCast, ← hm, ← Padic.norm_p_pow]; push_cast; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) k)
    exact ⟨c, by simpa [hp.out.ne_zero] using hm⟩
  obtain ⟨a, ha, -⟩ := Rec.existsUnique_psi z ψ (mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun b k => one (by simpa using k))
  have big (a : K) (k : ∀ b, Rec.psi z (b * a) = 1 → Rec.psi z b = 1) : 1 ≤ ‖a‖ := not_lt.1 fun l => by
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    obtain ⟨b, rfl⟩ := Algebra.trace_surjective ℚ_[p] K c
    obtain ⟨n, hn⟩ := small l b
    replace hn := Rec.psi_eq_one (z := z) hn
    induction n with
    | zero => exact hc.not_ge ((tr b).1 (by simpa using hn))
    | succ n ih => exact ih (k _ (by rwa [mul_right_comm, ← pow_succ]))
  have a1 := big a fun b => by rw [← ha, ker]; exact id
  have a0 := norm_pos_iff.1 (one_pos.trans_le a1)
  have a2 := big a⁻¹ fun b => by rw [← ker, ha]; simp [a0]
  rw [norm_inv, one_le_inv_iff₀] at a2
  exact ⟨-a, by simpa using a2.2.antisymm a1, fun x => by rw [mul_neg, neg_neg, ← ha]; exact congrArg ι (cg (lt _).le).symm⟩

theorem haar_eq {Ψ : K → ℂ_[p]} (s : IsSchwartz Ψ) (supp : ∀ a, ‖a‖ ≠ 1 → Ψ a = 0) {f : UnitsAt {v} → ℂ}
    (e : ∀ y, ι (f y) = Ψ (j y.1)⁻¹) {H} [Finite (_ ⧸ H)] (per : H ≤ periods f) :
    haar p K Ψ = (1 - ((p : ℂ_[p]) ^ U.f)⁻¹) * ι (mean f) := by
  have := Fintype.ofFinite (_ ⧸ H)
  have n1 (y : UnitsAt {v}) : ‖j y.1‖ = 1 := h.eq_one.2 (y.2 v rfl)
  have key : ∑ c : _ ⧸ H, (fun a => Ψ ((j c.out.1)⁻¹ * a + 0)) =
      ι (∑ c : _ ⧸ H, f c.out) • (ind p (0 : K) (‖U.π‖ ^ (0 : ℤ)) - ind p 0 (‖U.π‖ ^ (0 + 1 : ℤ))) := by
    refine h.dense.equalizer ?_ (((isSchwartz_indicator_ball _ (rad_pos U _)).1.continuous.sub (isSchwartz_indicator_ball _ (rad_pos U _)).1.continuous).const_smul (ι _))
      (funext fun x => ?_)
    · rw [Finset.sum_fn]; exact continuous_finset_sum _ fun _ _ => s.1.continuous.comp (by fun_prop)
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, ind_apply, norm_le_succ, sub_zero, zpow_zero]
    by_cases k : ‖j x‖ = 1
    · obtain ⟨y, rfl⟩ : ∃ y : UnitsAt {v}, y.1.1 = x := ⟨⟨.mk0 x (by rintro rfl; simp at k), fun _ q => q ▸ h.eq_one.1 k⟩, rfl⟩
      simp only [k, le_refl, lt_irrefl, if_true, if_false, sub_zero, smul_eq_mul, mul_one, map_sum]
      refine Fintype.sum_equiv (Equiv.divRight (y : _ ⧸ H)) _ _ fun c => ?_
      rw [show Equiv.divRight (y : _ ⧸ H) c = ↑(c.out / y) by simp, HeckeSeries₂.apply_out per, e]; simp [inv_mul_eq_div]
    · rw [Finset.sum_eq_zero fun c _ => supp _ (by simpa [n1] using k)]; simp [Ne.le_iff_lt k]
  replace key := congrArg (haar p K) key
  rw [map_sum, Finset.sum_congr rfl fun c _ => s.haar_affine U (j := 0) (by simp [n1]) 0, map_smul, map_sub, LF.haar_ball, LF.haar_ball,
    ← Fintype.card_mul_expect (M := ℂ), ← HeckeSeries₂.mean_eq_quot per] at key
  rw [mul_comm]; simpa [mul_assoc] using key

theorem shell_eq {a : K} (a1 : ‖a‖ = 1) (ha : ∀ x, ι (Zeta.psi {v} x) = Rec.psi z (-(j x * a))) {r : Fˣ →* ℂ} (sm : HeckeSeries₂.IsTrivialNearOne₂ v r)
    {η : K →*₀ ℂ_[p]} (lc : ∀ a ≠ 0, ∀ᶠ x in 𝓝 a, η x = η a) (e : ∀ x, ι (r x) = η (j x)) (x : Fˣ) :
    shell z U η (ord v x) = η a * ((1 - ((p : ℂ_[p]) ^ U.f)⁻¹) * ι (mean (HeckeSeries₂.gaussIntegrand v r x))) := by
  obtain ⟨γ, γ0, per⟩ := sm.periods x
  have := HeckeSeries₂.finite_cong v γ0
  have π0 := zpow_ne_zero (ord v x) U.ne
  have a0 : η a ≠ 0 := by rw [map_ne_zero]; rintro rfl; simp at a1
  have s : IsSchwartz fun b => onUnits (⇑η)⁻¹ b * Rec.psi z (-(b * U.π ^ ord v x)) := by
    have c : IsLocallyConstant (Rec.psi (K := K) z) := (IsLocallyConstant.iff_eventually_eq _).2 fun b =>
      mem_of_superset (Metric.closedBall_mem_nhds b one_pos) fun c k => show Rec.psi z c = _ by
        rw [← sub_add_cancel c b, Rec.psi_add, Rec.psi_eq_one (mem_closedBall_iff_norm.1 k), one_mul]
    have s : IsSchwartz (onUnits (⇑η)⁻¹) := isSchwartz_onUnits₂ (by simpa using lc)
    exact ⟨s.1.mul (c.comp_continuous (by fun_prop)), s.2.mul_right⟩
  obtain ⟨c, c1, hc⟩ : ∃ c : K, ‖c‖ = 1 ∧ c * U.π ^ ord v x = j x * a := ⟨_, by
    rw [norm_div, norm_mul, a1, mul_one, h.norm_eq U x.ne_zero, ← norm_zpow, div_self (norm_ne_zero_iff.2 π0)], div_mul_cancel₀ _ π0⟩
  have t := s.haar_affine U (c := c) (j := 0) (by simpa) 0
  simp only [add_zero, zpow_zero, one_mul] at t
  rw [← h.haar_eq ι U (isSchwartz_smul (η U.π ^ ord v x / η a) (isSchwartz_dilate s (a := c) (by rintro rfl; simp at c1)))
    (fun b k => by simp [onUnits, c1, k]) (fun y => ?_) per, map_smul, t, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ a0]
  · rfl
  have k : η (j x) = η c * η U.π ^ ord v x / η a := by rw [← map_zpow₀, ← map_mul, hc, map_mul, mul_div_cancel_right₀ _ a0]
  rw [HeckeSeries₂.gaussIntegrand, map_mul, e, ha, Pi.smul_apply, mul_right_comm c, hc]
  simp [onUnits, c1, h.eq_one.2 (y.2 v rfl), k]; ring_nf

end

open TateFactors WeilDeligneTheory.F ClassFieldsTheory.H in
theorem gam_eq {x : WeilDeligneTheory.Pt} {j : x.k →+* K} (h : IsCompl p x.v j) (ι : ℂ →+* ℂ_[p]) (z : P.Roots p) (U : Unif p K) :
    ∃ (C : ℂ_[p]) (a : K), ‖C‖ * rootDisc p K = 1 ∧ ‖a‖ = 1 ∧ ∀ (χ : x.Kˣ →* ℂˣ) (η : K →*₀ ℂ_[p]), Continuous χ →
      (∀ a ≠ 0, ∀ᶠ x in 𝓝 a, η x = η a) → (∀ y, ι (TateFactors.res x χ y) = η (j y)) → (sat x χ = 1 ↔ ∀ b ≠ 0, η b = 1) ∧
      (sat x χ ≠ 1 → ι (gam x χ 0)⁻¹ = C * η a * Rec.invGamma z U η) := by
  obtain ⟨a, a1, ha⟩ := h.exists_psi ι z
  obtain ⟨m, hm, unr⟩ := Rec.exists_invGamma_unr z U
  have q' : x.v.asIdeal.absNorm = p ^ U.f := h.absNorm.trans (card_residue U)
  have q : x.q = p ^ U.f := by rw [ClassFieldsTheory.H.q_eq, q']
  have r0 := Rec.rootDisc_pos (p := p) (K := K)
  have d : dif x = m := by
    have := mul_left_cancel₀ (pow_ne_zero 2 r0.ne') (h.different.trans hm.symm)
    rw [q'] at this; norm_cast at this
    rw [dif_eq, Nat.pow_right_injective (Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt) this]
  refine ⟨ι ((dx x).real x.O), a⁻¹, (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_, by simp [a1], fun χ η hχ lc e => ?_⟩
  · have := congrArg (‖ι ·‖) (eq_inv_of_mul_eq_one_right (vol_sq x))
    have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    simp [d, q, np] at this
    rw [mul_pow, this, mul_comm, hm]
  have lift (b : K) (b0 : b ≠ 0) : ∃ y : x.kˣ, η (j y) = η b ∧ ‖j y‖ = ‖b‖ := by
    obtain ⟨y, k, l⟩ := h.dense.mem_nhds ((lc b b0).and ((IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 b0)).eventually_mem (by simp)))
    rw [mem_sphere_zero_iff_norm] at l
    exact ⟨.mk0 y (by rintro rfl; simp [eq_comm, b0] at l), k, l⟩
  have sh (n : ℤ) : ι ((dx x).real x.O) * η a⁻¹ * shell z U η n = ι (HeckeSeries₂.gauss x.v (TateFactors.res x χ) n) := by
    obtain ⟨y, rfl⟩ := HeckeSeries₂.ord_surj x.v n
    have a0 : η a ≠ 0 := by rw [map_ne_zero]; rintro rfl; simp at a1
    rw [h.shell_eq ι z U a1 ha (smooth_res₂ hχ) lc e, (smooth_res₂ hχ).gauss_ord, TateFactors.vol_eq]
    simp [q]; field_simp
  by_cases c : WeilDeligneTheory.cond x χ = 0
  · have val (b : K) (n : ℤ) (k : ‖b‖ = ‖U.π‖ ^ n) : η b = ι (sat x χ) ^ n := by
      obtain ⟨y, l, l'⟩ := lift b (norm_pos_iff.1 (k ▸ rad_pos U n))
      rw [← l', h.norm_eq U y.ne_zero, zpow_right_inj₀ (norm_pos_iff.2 U.ne) U.lt.ne] at k
      have := (cond_zero hχ).1 c (up x y * SymplecticTransfer.unif x.v ^ (-n)) (show od _ = 0 by rw [completion_ord_mul, completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer, ord_up_eq_ord, k]; ring)
      rw [zpow_neg, map_mul_inv, mul_inv_eq_one] at this
      simp [← l, ← e, TateFactors.res, this, sat, c]
    have π1 : η U.π = ι (sat x χ) := by simpa using val U.π 1
    have u1 (b : K) : ‖b‖ = 1 → η b = 1 := by simpa using val b 0
    refine ⟨⟨fun k b b0 => (U.exists_zpow b0).elim fun n l => by simp [val b n l, k], fun k => ι.injective (by simp [← π1, k _ U.ne])⟩, fun k => ?_⟩
    have c0 : sat x χ ≠ 0 := by simp [sat, c]
    have t : (WeilDeligneTheory.tate x χ (WeilDeligneTheory.psi x) (dx x))⁻¹ = (dx x).real x.O / sat x χ ^ dif x := inv_eq_of_mul_eq_one_left <| by
      rw [tate_unr hχ c (γ := SymplecticTransfer.unif x.v ^ dif x) (by rw [completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer, mul_one]), ← vol_sq x,
        show (χ (SymplecticTransfer.unif x.v ^ dif x) : ℂ) = sat x χ ^ dif x by simp [sat, c]]
      field_simp
    rw [unr η u1 (by simp [U.ne]) (by rwa [π1, map_ne_one_iff _ ι.injective]), gam, tateEpsilonFactor, inv_eq_iff_eq_inv.1 t,
      show sat x χ⁻¹ = (sat x χ)⁻¹ by simp [sat, cond_inv, c]]
    simp [Complex.cpow_neg_one, div_eq_mul_inv, π1, u1 a a1, d, q]; ring
  refine ⟨iff_of_false (by simp [sat, c]) fun k => c ((cond_zero hχ).2 fun u _ => ?_), fun _ => ?_⟩
  · exact (ArtinReciprocity.dense_inc x.v).induction_on u (isClosed_eq hχ continuous_const) fun y =>
      Units.ext (ι.injective ((e y).trans ((k _ (by simp)).trans ι.map_one.symm)))
  rw [Rec.invGamma, mul_add, mul_finsum, ← mul_div_assoc]
  simp only [sh, gauss_ram hχ c, d]
  rw [finsum_eq_single _ (WeilDeligneTheory.cond x χ + m - 1) fun n k => by rw [if_neg (by omega), map_zero], if_pos (by omega), if_neg (by omega)]
  simp [gam, tateEpsilonFactor, sat, cond_inv, c]

end ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat.IsCompl
