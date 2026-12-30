import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.InducedMonomialMatrix
open scoped Classical
open MvPowerSeries

variable {p : ℕ} [hp : Fact p.Prime]

def BinomialProductSeriesModP {d : ℕ} (u : Fin d → ℤ_[p]) : MvPowerSeries (Fin d) (ZMod p) := fun e => ∏ i, ArtinGalois.Data.padicBinomModP (u i) (e i)

theorem lt_pow_succ (k : ℕ) : k < p ^ (k + 1) := k.lt_succ_self.trans (Nat.lt_pow_self hp.out.one_lt)

open Polynomial in
theorem choose_add' {e k : ℕ} (h : e < p ^ k) (n m : ℕ) : ((n + p ^ k * m).choose e : ZMod p) = n.choose e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, mul_add_one, ← add_assoc, ← coeff_X_add_one_pow, pow_add, add_pow_char_pow, one_pow, mul_add, mul_one,
      coeff_add, coeff_mul_X_pow', if_neg h.not_ge, zero_add, coeff_X_add_one_pow]

theorem choose_modEq {K n n' k : ℕ} (h : Nat.ModEq (p ^ K) n n') (hk : k < p ^ K) :
    (n.choose k : ZMod p) = n'.choose k := by
  rcases le_total n n' with hle | hle
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h
    have e : n' = n + p ^ K * m := by omega
    rw [e, choose_add' hk]
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
    have e : n = n' + p ^ K * m := by omega
    rw [e, choose_add' hk]

theorem padicBinomModP_eq (x : ℤ_[p]) {k M : ℕ} (hM : k + 1 ≤ M) :
    ArtinGalois.Data.padicBinomModP x k = ((x.appr M).choose k : ZMod p) := by
  obtain ⟨m, hm⟩ := PadicInt.dvd_appr_sub_appr x _ _ hM
  have hmono := PadicInt.appr_mono x hM
  have e : x.appr M = x.appr (k + 1) + p ^ (k + 1) * m := by omega
  rw [ArtinGalois.Data.padicBinomModP, e, choose_add' (lt_pow_succ k)]

theorem appr_add_modEq (u v : ℤ_[p]) (M : ℕ) :
    Nat.ModEq (p ^ M) ((u + v).appr M) (u.appr M + v.appr M) := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h1 : ∀ x : ℤ_[p], PadicInt.toZModPow M x = (x.appr M : ZMod (p ^ M)) := fun x => rfl
  push_cast
  rw [← h1, ← h1, ← h1, map_add]

theorem coeff_prod_pow {d : ℕ} (n : Fin d → ℕ) (e : Fin d →₀ ℕ) :
    coeff e (∏ i, (1 + X i : MvPowerSeries (Fin d) (ZMod p)) ^ n i) = ∏ i, ((n i).choose (e i) : ZMod p) := by
  have k : ∀ i, (1 + X i : MvPowerSeries (Fin d) (ZMod p)) ^ n i =
      ∑ k ∈ Finset.range (n i + 1), monomial (Finsupp.single i k) ((n i).choose k : ZMod p) := fun i => by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, ← nsmul_eq_mul', X_pow_eq, ← map_nsmul, nsmul_one]
  simp only [k, Finset.prod_univ_sum, prod_monomial, map_sum]
  rw [Finset.sum_eq_single ⇑e (fun b _ h => coeff_monomial_ne (fun k => h (by rw [k]; ext; simp [Finsupp.single_apply])) _)]
  · simp
  · intro h
    obtain ⟨i, h⟩ : ∃ i, n i < e i := by simpa using h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt h])]; simp

theorem binomialProductSeriesModP_add {d : ℕ} (u v : Fin d → ℤ_[p]) : BinomialProductSeriesModP (u + v) = BinomialProductSeriesModP u * BinomialProductSeriesModP v := by
  refine MvPowerSeries.ext fun e => ?_
  set M := e.degree + 1 with hMdef
  have hle : ∀ e' ≤ e, ∀ i, e' i + 1 ≤ M := fun e' he i => Nat.succ_le_succ ((he i).trans (e.le_degree i))
  have hX : ∀ (w : Fin d → ℤ_[p]) (e' : Fin d →₀ ℕ), e' ≤ e →
      coeff e' (BinomialProductSeriesModP w) = coeff e' (∏ i, (1 + X i : MvPowerSeries (Fin d) (ZMod p)) ^ ((w i).appr M)) := by
    intro w e' he
    rw [coeff_prod_pow]
    show ∏ i, ArtinGalois.Data.padicBinomModP (w i) (e' i) = _
    exact Finset.prod_congr rfl fun i _ => padicBinomModP_eq (w i) (hle e' he i)
  rw [hX (u + v) e le_rfl, coeff_prod_pow]
  have hlt : ∀ i, e i < p ^ M := fun i =>
    (Nat.lt_of_succ_le (hle e le_rfl i)).trans (Nat.lt_pow_self hp.out.one_lt)
  calc (∏ i, ((((u + v) i).appr M).choose (e i) : ZMod p))
      = ∏ i, ((((u i).appr M + (v i).appr M)).choose (e i) : ZMod p) :=
        Finset.prod_congr rfl fun i _ => choose_modEq (appr_add_modEq (u i) (v i) M) (hlt i)
    _ = coeff e (∏ i, (1 + X i : MvPowerSeries (Fin d) (ZMod p)) ^ ((u i).appr M + (v i).appr M)) :=
        (coeff_prod_pow _ e).symm
    _ = coeff e ((∏ i, (1 + X i : MvPowerSeries (Fin d) (ZMod p)) ^ ((u i).appr M)) *
          ∏ i, (1 + X i : MvPowerSeries (Fin d) (ZMod p)) ^ ((v i).appr M)) := by
        rw [← Finset.prod_mul_distrib]; simp only [pow_add]
    _ = coeff e (BinomialProductSeriesModP u * BinomialProductSeriesModP v) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : q.1 + q.2 = e := by simpa using hq
        have h1 : q.1 ≤ e := hq' ▸ le_self_add
        have h2 : q.2 ≤ e := hq' ▸ le_add_self
        rw [hX u q.1 h1, hX v q.2 h2]

theorem coeff_zero_Xs_eq_one {d : ℕ} (u : Fin d → ℤ_[p]) : coeff 0 (BinomialProductSeriesModP u) = 1 := by
  show ∏ i, ArtinGalois.Data.padicBinomModP (u i) 0 = 1
  simp [ArtinGalois.Data.padicBinomModP]

theorem universalCharacter_Xs_ne_zero {d : ℕ} (u : Fin d → ℤ_[p]) : BinomialProductSeriesModP u ≠ 0 := fun h => by
  have := coeff_zero_Xs_eq_one u
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem choose_pow_mul (j B : ℕ) : ((p ^ j * B).choose (p ^ j) : ZMod p) = B := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (p ^ (j + 1) * B) (p ^ (j + 1)) p _
    rw [← ZMod.natCast_eq_natCast_iff] at h
    have e1 : p ^ (j + 1) * B = p * (p ^ j * B) := by ring
    have e2 : p ^ (j + 1) = p * p ^ j := by ring
    rw [e1, e2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.out.pos,
      Nat.mul_div_cancel_left _ hp.out.pos] at h
    rw [e1, e2, h]
    push_cast
    rw [ih]
    simp

theorem eq_zero_of_padicBinomModP (x : ℤ_[p]) (h : ∀ n, 1 ≤ n → ArtinGalois.Data.padicBinomModP x n = 0) : x = 0 := by
  have key : ∀ j, x ∈ Ideal.span {(p : ℤ_[p]) ^ j} := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hq1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.out.pos
      have hjq : j + 1 ≤ p ^ j + 1 := by
        have := Nat.lt_pow_self hp.out.one_lt (n := j); omega
      have hA := PadicInt.appr_spec (p ^ j + 1) x
      have hsub : Ideal.span {(p : ℤ_[p]) ^ (p ^ j + 1)} ≤ Ideal.span {(p : ℤ_[p]) ^ (j + 1)} :=
        Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hjq)
      have hsub' : Ideal.span {(p : ℤ_[p]) ^ (j + 1)} ≤ Ideal.span {(p : ℤ_[p]) ^ j} :=
        Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ j))
      have hAj : ((x.appr (p ^ j + 1) : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ j} := by
        have e : ((x.appr (p ^ j + 1) : ℕ) : ℤ_[p]) = x - (x - x.appr (p ^ j + 1)) := by ring
        rw [e]
        exact sub_mem ih (hsub' (hsub hA))
      have hdvd : p ^ j ∣ x.appr (p ^ j + 1) := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_natCast] at hAj
        exact (ZMod.natCast_eq_zero_iff _ _).mp hAj
      obtain ⟨B, hB⟩ := hdvd
      have hb := h (p ^ j) hq1
      rw [ArtinGalois.Data.padicBinomModP, hB, choose_pow_mul] at hb
      obtain ⟨C, hC⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hb
      have hA' : ((x.appr (p ^ j + 1) : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ (j + 1)} := by
        rw [hB, hC]
        exact Ideal.mem_span_singleton.mpr ⟨C, by push_cast; ring⟩
      have e : x = (x - x.appr (p ^ j + 1)) + x.appr (p ^ j + 1) := by ring
      rw [e]
      exact add_mem (hsub hA) hA'
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp (key _)
  omega

instance isDomain_mvPowerSeries_zmod {d : ℕ} : IsDomain (MvPowerSeries (Fin d) (ZMod p)) := NoZeroDivisors.to_isDomain _

theorem eq_of_Xs_eq {d : ℕ} {u v : Fin d → ℤ_[p]} (huv : BinomialProductSeriesModP u = BinomialProductSeriesModP v) : u = v := by
  have h1 : BinomialProductSeriesModP (u - v) * BinomialProductSeriesModP v = 1 * BinomialProductSeriesModP v := by rw [← binomialProductSeriesModP_add, sub_add_cancel, one_mul, huv]
  have h2 := mul_right_cancel₀ (universalCharacter_Xs_ne_zero v) h1
  have hc : ∀ i, ∀ n, 1 ≤ n → ArtinGalois.Data.padicBinomModP ((u - v) i) n = 0 := by
    intro i n hn
    have e := congrArg (coeff (Finsupp.single i n)) h2
    rw [coeff_one, if_neg (by simp; omega)] at e
    have e2 : coeff (Finsupp.single i n) (BinomialProductSeriesModP (u - v)) = ArtinGalois.Data.padicBinomModP ((u - v) i) n := by
      show ∏ j, ArtinGalois.Data.padicBinomModP ((u - v) j) (Finsupp.single i n j) = _
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj, ArtinGalois.Data.padicBinomModP]
      · simp
    rw [← e2, e]
  funext i
  exact sub_eq_zero.mp (eq_zero_of_padicBinomModP _ (hc i))

end ArtinGaloisProofs.InducedMonomialMatrix
