import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenFamilies.PowerSeries
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NilpotencyTransferInFamily
open PadicHodge PowerSeries
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem tiltNorm_mul (x y : Fl p) : nF (x * y) = nF x * nF y := by simp [nF]
theorem tiltNorm_apply_le_one₂ (x : Fl p) : nF x ≤ 1 := by simp only [nF]; exact nOC (PreTilt.untilt x)
theorem tiltNorm_one₄ : nF (1 : Fl p) = 1 := by simp [nF]
theorem tiltNorm_pow_eq (x : Fl p) (k : ℕ) : nF (x ^ k) = nF x ^ k := by simp [nF]
theorem tiltNorm_nonneg (x : Fl p) : 0 ≤ nF x := norm_nonneg _

theorem eq_zero_of_fix {y : Fl p} {m : ℕ} (hm : 0 < m) (hy : y ^ p ^ m = y) (hn : nF y < 1) : y = 0 := by
  by_contra h
  have hp : 2 ≤ p ^ m := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  have h1 : y ^ (p ^ m - 1) = 1 := by
    have : y ^ (p ^ m - 1) * y = 1 * y := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hy, one_mul]
    exact mul_right_cancel₀ h this
  have h2 : nF y ^ (p ^ m - 1) = 1 := by rw [← tiltNorm_pow_eq, h1, tiltNorm_one₄]
  have h3 : nF y ^ (p ^ m - 1) < 1 := pow_lt_one₀ (tiltNorm_nonneg y) hn (by omega)
  linarith

theorem pow_iter {y : Fl p} {m : ℕ} (hy : y ^ p ^ m = y) (c : ℕ) : y ^ p ^ (m * c) = y := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hy]

theorem pi0_idem (x : Fl p) : pi0 p (pi0 p x) = pi0 p x := by
  obtain ⟨-, m1, hm1, e1⟩ := pi0_spec (p := p) x
  obtain ⟨h2, m2, hm2, e2⟩ := pi0_spec (p := p) (pi0 p x)
  have := eq_zero_of_fix (y := pi0 p x - pi0 p (pi0 p x)) (m := m1 * m2) (Nat.mul_pos hm1 hm2) ?_ h2
  · exact (sub_eq_zero.1 this).symm
  · rw [sub_pow_char_pow, pow_iter e1 m2, show m1 * m2 = m2 * m1 from mul_comm _ _, pow_iter e2 m1]

def R0 (S : Subring (Fl p)) : Subring S where
  carrier := {y | pi0 p (y : Fl p) = (y : Fl p)}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Subring.coe_mul, map_mul] at *
    rw [ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Subring.coe_add, map_add] at *
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Subring.coe_neg, map_neg] at *
    rw [ha]

structure SpecialFibreDVRData (S : Subring (Fl p)) where
  u : S
  hu : Irreducible u
  hu1 : nF (u : Fl p) < 1
  piS : ∀ y ∈ S, pi0 p y ∈ S
  ringIsDiscreteValuationRing : IsDiscreteValuationRing S

namespace SpecialFibreDVRData
variable {S : Subring (Fl p)} (D : SpecialFibreDVRData S)

def constantTermHom : S →+* R0 S where
  toFun y := ⟨⟨pi0 p y, D.piS y y.2⟩, pi0_idem (p := p) y⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; apply Subtype.ext; simp

theorem coe_constantTermHom (y : S) : (((D.constantTermHom y : R0 S) : S) : Fl p) = pi0 p (y : Fl p) := rfl

theorem tiltNorm_eq_one_of_isUnit {y : S} (h : IsUnit y) : nF (y : Fl p) = 1 := by
  obtain ⟨w, rfl⟩ := h
  have e : nF ((w : S) : Fl p) * nF ((↑w⁻¹ : S) : Fl p) = 1 := by
    rw [← tiltNorm_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, tiltNorm_one₄]
  have h1 := tiltNorm_apply_le_one₂ ((w : S) : Fl p)
  have h2 := tiltNorm_apply_le_one₂ ((↑w⁻¹ : S) : Fl p)
  have h3 := tiltNorm_nonneg ((w : S) : Fl p)
  have h4 := tiltNorm_nonneg ((↑w⁻¹ : S) : Fl p)
  nlinarith

theorem uniformizer_dvd_of_tiltNorm_lt_one {y : S} (h : nF (y : Fl p) < 1) : D.u ∣ y := by
  haveI := D.ringIsDiscreteValuationRing
  have : y ∈ IsLocalRing.maximalIdeal S := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hy
    have := tiltNorm_eq_one_of_isUnit hy
    linarith
  rw [D.hu.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  exact this

theorem digit_dvd (y : S) : D.u ∣ y - ((D.constantTermHom y : R0 S) : S) := by
  apply D.uniformizer_dvd_of_tiltNorm_lt_one
  show nF ((y : Fl p) - pi0 p (y : Fl p)) < 1
  exact (pi0_spec (p := p) (y : Fl p)).1

theorem R0_eq_zero {a : R0 S} (h : D.u ∣ (a : S)) : a = 0 := by
  obtain ⟨s, hs⟩ := h
  have hn : nF ((a : S) : Fl p) < 1 := by
    rw [hs, Subring.coe_mul, tiltNorm_mul]
    calc nF ((D.u : S) : Fl p) * nF ((s : S) : Fl p) ≤ nF ((D.u : S) : Fl p) * 1 :=
          mul_le_mul_of_nonneg_left (tiltNorm_apply_le_one₂ _) (tiltNorm_nonneg _)
      _ < 1 := by rw [mul_one]; exact D.hu1
  obtain ⟨-, m, hm, e⟩ := pi0_spec (p := p) ((a : S) : Fl p)
  have ha : pi0 p ((a : S) : Fl p) = ((a : S) : Fl p) := a.2
  rw [ha] at e
  have := eq_zero_of_fix hm e hn
  apply Subtype.ext; apply Subtype.ext
  simpa using this

def rem (y : S) : ℕ → S
  | 0 => y
  | m + 1 => Classical.choose (D.digit_dvd (rem y m))

def dig (y : S) (m : ℕ) : R0 S := D.constantTermHom (D.rem y m)

theorem rem_succ (y : S) (m : ℕ) : D.rem y m = ((D.dig y m : R0 S) : S) + D.u * D.rem y (m + 1) := by
  have := Classical.choose_spec (D.digit_dvd (D.rem y m))
  rw [dig, rem, ← this]; ring

def tr (F : PowerSeries (R0 S)) (M : ℕ) : S := (trunc M F).eval₂ (R0 S).subtype D.u

theorem tr_eq (F : PowerSeries (R0 S)) (M : ℕ) :
    D.tr F M = ∑ j ∈ Finset.range M, ((coeff j F : R0 S) : S) * D.u ^ j := by
  rw [tr, trunc_apply, Polynomial.eval₂_finsetSum, Finset.range_eq_Ico]
  simp [Polynomial.eval₂_monomial]

def Rep (F : PowerSeries (R0 S)) (y : S) : Prop := ∀ M, D.u ^ M ∣ y - D.tr F M

theorem expansion (y : S) (M : ℕ) : y = D.tr (PowerSeries.mk (D.dig y)) M + D.u ^ M * D.rem y M := by
  induction M with
  | zero => simp [rem, tr_eq]
  | succ M ih =>
    rw [tr_eq, Finset.sum_range_succ, ← tr_eq, coeff_mk]
    conv_lhs => rw [ih, D.rem_succ y M]
    ring

theorem rep_mk_digits (y : S) : D.Rep (PowerSeries.mk (D.dig y)) y := fun M =>
  ⟨D.rem y M, by have := D.expansion y M; linear_combination this⟩

theorem rep_unique {F G : PowerSeries (R0 S)} {y : S} (hF : D.Rep F y) (hG : D.Rep G y) : F = G := by
  haveI := D.ringIsDiscreteValuationRing
  refine PowerSeries.ext fun j => ?_
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h := dvd_sub (hF (j + 1)) (hG (j + 1))
    have e : (y - D.tr F (j + 1)) - (y - D.tr G (j + 1)) =
        (((coeff j G - coeff j F : R0 S)) : S) * D.u ^ j := by
      rw [tr_eq, tr_eq, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]]
      push_cast; ring
    rw [e, pow_succ, mul_comm (D.u ^ j), mul_dvd_mul_iff_right (pow_ne_zero _ D.hu.ne_zero)] at h
    exact (sub_eq_zero.1 (D.R0_eq_zero h)).symm

theorem dvd_eval_sub_trunc (Q : Polynomial (R0 S)) (M : ℕ) :
    D.u ^ M ∣ Q.eval₂ (R0 S).subtype D.u - D.tr (Q : PowerSeries (R0 S)) M := by
  have : Polynomial.X ^ M ∣ Q - trunc M (Q : PowerSeries (R0 S)) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨W, hW⟩ := this
  refine ⟨W.eval₂ (R0 S).subtype D.u, ?_⟩
  rw [tr, ← Polynomial.eval₂_sub, hW, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]

def ser : S →+* PowerSeries (R0 S) where
  toFun y := PowerSeries.mk (D.dig y)
  map_one' := by
    refine D.rep_unique (D.rep_mk_digits 1) fun M => ?_
    cases M with
    | zero => simp
    | succ M => rw [tr, trunc_one]; simp
  map_mul' a b := by
    refine D.rep_unique (D.rep_mk_digits (a * b)) fun M => ?_
    obtain ⟨r, hr⟩ := D.rep_mk_digits a M
    obtain ⟨s, hs⟩ := D.rep_mk_digits b M
    have key := D.dvd_eval_sub_trunc (trunc M (PowerSeries.mk (D.dig a)) * trunc M (PowerSeries.mk (D.dig b))) M
    have : a * b - D.tr (PowerSeries.mk (D.dig a) * PowerSeries.mk (D.dig b)) M =
        (D.tr (PowerSeries.mk (D.dig a)) M * D.tr (PowerSeries.mk (D.dig b)) M - D.tr (PowerSeries.mk (D.dig a) * PowerSeries.mk (D.dig b)) M) +
          D.u ^ M * (D.tr (PowerSeries.mk (D.dig a)) M * s + r * D.tr (PowerSeries.mk (D.dig b)) M + D.u ^ M * r * s) := by
      linear_combination b * hr + (D.tr (PowerSeries.mk (D.dig a)) M + D.u ^ M * r) * hs
    rw [this]
    simp only [tr] at key ⊢
    rw [Polynomial.coe_mul, trunc_trunc_mul_trunc, Polynomial.eval₂_mul] at key
    exact dvd_add key (dvd_mul_right _ _)
  map_zero' := by
    refine D.rep_unique (D.rep_mk_digits 0) fun M => ?_
    simp [tr]
  map_add' a b := by
    refine D.rep_unique (D.rep_mk_digits (a + b)) fun M => ?_
    have : a + b - D.tr (PowerSeries.mk (D.dig a) + PowerSeries.mk (D.dig b)) M =
        (a - D.tr (PowerSeries.mk (D.dig a)) M) + (b - D.tr (PowerSeries.mk (D.dig b)) M) := by
      simp only [tr, map_add, Polynomial.eval₂_add]; ring
    rw [this]
    exact dvd_add (D.rep_mk_digits a M) (D.rep_mk_digits b M)

theorem e_apply (y : S) : ser D y = PowerSeries.mk (D.dig y) := rfl

theorem rep_e (y : S) : D.Rep ((ser D) y) y := D.rep_mk_digits y

theorem e_injective : Function.Injective (ser D) := by
  haveI := D.ringIsDiscreteValuationRing
  refine (injective_iff_map_eq_zero (ser D)).2 fun y hy => ?_
  have h : ∀ M, D.u ^ M ∣ y := fun M => by
    have := D.rep_e y M
    rwa [hy, tr, map_zero, Polynomial.eval₂_zero, sub_zero] at this
  by_contra hne
  obtain ⟨m, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne D.hu
  have := h (m + 1)
  rw [hw, pow_succ, mul_comm (↑w : S), mul_dvd_mul_iff_left (pow_ne_zero _ D.hu.ne_zero)] at this
  exact D.hu.not_isUnit (isUnit_of_dvd_unit this w.isUnit)

theorem constantCoeff_e (y : S) : constantCoeff ((ser D) y) = D.constantTermHom y := by
  rw [e_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]; rfl


theorem iter_coe (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p)) (f : ℕ) (z : S) :
    (((φ ^ f) z : S) : Fl p) = (frobenius (Fl p) p)^[f] (z : Fl p) := by
  rw [RingHom.coe_pow]
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih]

theorem ser_frob (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p)) (f : ℕ)
    (hcst : ∀ y : Fl p, y ∈ S → pi0 p y = y → (frobenius (Fl p) p)^[f] y = y) (y : S) :
    ser D ((φ ^ f) y) = fr (p ^ f) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (ser D y) := by
  have hq : p ^ f ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hu : (φ ^ f) D.u = D.u ^ (p ^ f) := Subtype.ext (by
    rw [iter_coe φ hφ, iterate_frobenius]; simp)
  have hR : ∀ a : R0 S, (φ ^ f) (a : S) = a := fun a => Subtype.ext (by
    rw [iter_coe φ hφ]; exact hcst _ (a : S).2 a.2)
  refine D.rep_unique (D.rep_e _) fun M => ?_
  set F := ser D y with hF
  obtain ⟨r, hr⟩ := D.rep_e y M
  have hy : y = D.tr F M + D.u ^ M * r := by linear_combination hr
  have h1 : (φ ^ f) (D.tr F M) = (Polynomial.expand (R0 S) (p ^ f) (trunc M F)).eval₂ (R0 S).subtype D.u := by
    rw [tr, Polynomial.hom_eval₂, hu, Polynomial.expand_eq_comp_X_pow, Polynomial.eval₂_comp,
      Polynomial.eval₂_X_pow]
    congr 1
    ext a
    exact congrArg Subtype.val (hR a)
  have key : Polynomial.X ^ M ∣ Polynomial.expand (R0 S) (p ^ f) (trunc M F) - trunc M (fr (p ^ f) hq F) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_expand (Nat.pos_of_ne_zero hq), coeff_trunc, coeff_trunc,
      if_pos hd, coeff_fr]
    split_ifs with h h'
    · exact sub_self _
    · exact absurd (lt_of_le_of_lt (Nat.div_le_self _ _) hd) h'
    · exact sub_self _
  obtain ⟨W, hW⟩ := key
  have h3 := congrArg (Polynomial.eval₂ (R0 S).subtype D.u) hW
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h3
  have hφy : (φ ^ f) y = (Polynomial.expand (R0 S) (p ^ f) (trunc M F)).eval₂ (R0 S).subtype D.u +
      (D.u ^ (p ^ f)) ^ M * (φ ^ f) r := by
    have := congrArg (φ ^ f) hy
    rwa [map_add, map_mul, map_pow, hu, h1] at this
  have e2 : (φ ^ f) y - D.tr (fr (p ^ f) hq F) M =
      D.u ^ M * W.eval₂ (R0 S).subtype D.u + (D.u ^ (p ^ f)) ^ M * (φ ^ f) r := by
    rw [tr]; linear_combination hφy + h3
  rw [e2]
  refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left ?_ _)
  rw [← pow_mul]
  exact pow_dvd_pow _ (Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hq))
end SpecialFibreDVRData
end ArtinAllFieldsProofs.NilpotencyTransferInFamily
