import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Defs
import Gln.ArtinConjecture.GaloisFields.LFunctions.EnlargingPlaces.EulerFactorExponential
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.goodEnlarge
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.Pair

variable {k : Fld} [NumberField k] [IsCMField k]

structure Fine (Tw : Tower k) (t : Tw.Dat) (β : RamanujanSelberg.Pl k → Multiset ℂ) (D : ℕ) : Prop where
  card_eq_rank : ∀ w, (t w).card = Tw.N
  unit : ∀ w, ∀ z ∈ t w, ‖z‖ = 1
  cardb : ∀ v, (β v).card ≤ D
  lt : ∀ v, ∀ z ∈ β v, ‖z‖ ^ 2 < RamanujanSelberg.q v

variable {Tw : Tower k} {t : Tw.Dat} {β : RamanujanSelberg.Pl k → Multiset ℂ} {D : ℕ}

def al (t : Tw.Dat) (β : RamanujanSelberg.Pl k → Multiset ℂ) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) : Multiset ℂ :=
  (pr (t w) (β w.1)).map fun c => c * ((RamanujanSelberg.q w.1 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ)

def fac (t : Tw.Dat) (β : RamanujanSelberg.Pl k → Multiset ℂ) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) (u : ℂ) : ℂ :=
  ((al t β w).map fun a => 1 - a * ((RamanujanSelberg.q w.1 : ℝ) : ℂ) ^ (-u)).prod

def raw (t : Tw.Dat) (β : RamanujanSelberg.Pl k → Multiset ℂ) (u : ℂ) (p : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ) : ℂ :=
  ArtinGalois.Pair.ps (t p.1) (p.2 + 1) * ArtinGalois.Pair.ps (β p.1.1) (p.2 + 1) /
    ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 / 2 + u)))

theorem raw_eq_powerSum_mul_div (u : ℂ) (p : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ) : raw t β u p = ps (pr (t p.1) (β p.1.1)) (p.2 + 1) *
    (((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (p.2 + 1) / ((p.2 : ℂ) + 1) := by
  have h : ((p.2 + 1 : ℂ) * (1 / 2 + u)) = ((p.2 + 1 : ℕ) : ℂ) * (1 / 2 + u) := by push_cast; ring
  rw [raw, powerSum_pairProducts, h, Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow]
  field_simp

theorem norm_le_q_rpow_half_of_mem_pr (h : Fine Tw t β D) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) :
    ∀ c ∈ pr (t w) (β w.1), ‖c‖ ≤ RamanujanSelberg.q w.1 ^ (1 / 2 : ℝ) := by
  refine norm_le_of_mem_pairProducts (h.unit w) fun z hz => ?_
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (h.lt _ z hz).le

theorem norm_x (h : Fine Tw t β D) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) (u : ℂ) :
    ∀ c ∈ pr (t w) (β w.1), ‖c * ((RamanujanSelberg.q w.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))‖ ≤ RamanujanSelberg.q w.1 ^ (-u.re) := by
  intro c hc
  rw [norm_mul, norm_q_cpow]
  refine (mul_le_mul_of_nonneg_right (norm_le_q_rpow_half_of_mem_pr h w c hc) (Real.rpow_nonneg (q_pos _).le _)).trans_eq ?_
  rw [← Real.rpow_add (q_pos _)]
  congr 1
  simp

theorem norm_raw_le (h : Fine Tw t β D) (u : ℂ) (p : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ) :
    ‖raw t β u p‖ ≤ (Tw.N * D : ℕ) * (RamanujanSelberg.q p.1.1 ^ (-u.re)) ^ (p.2 + 1) := by
  rw [raw_eq_powerSum_mul_div, norm_div, norm_mul, norm_pow]
  have h1 := norm_ps_le (norm_le_q_rpow_half_of_mem_pr h p.1) (p.2 + 1)
  have hc : (pr (t p.1) (β p.1.1)).card ≤ Tw.N * D := by
    rw [card_pairProducts, h.card_eq_rank]; exact Nat.mul_le_mul_left _ (h.cardb _)
  have hm : (1 : ℝ) ≤ ‖(p.2 : ℂ) + 1‖ := by
    rw [← Nat.cast_succ, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos _
  rw [norm_q_cpow]
  have hnn : 0 ≤ RamanujanSelberg.q p.1.1 ^ ((-(1 / 2 + u)).re) := Real.rpow_nonneg (q_pos _).le _
  refine (div_le_self (by positivity) hm).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, ← Real.rpow_add (q_pos _)]
  have he : (1 / 2 : ℝ) + (-(1 / 2 + u)).re = -u.re := by simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (Real.rpow_nonneg (q_pos _).le _) _)

theorem summable_eulerTerm (h : Fine Tw t β D) {u : ℂ} (hu : 1 < u.re) : Summable (raw t β u) :=
  summable_double (S := (Tw.S : Set (RamanujanSelberg.Pl k))) (raw t β u) _ hu (Nat.cast_nonneg _) (norm_raw_le h u)

theorem exp_place (h : Fine Tw t β D) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) {u : ℂ} (hu : 0 < u.re) :
    Complex.exp (-∑' m : ℕ, raw t β u (w, m)) = fac t β w u := by
  simp only [raw_eq_powerSum_mul_div]
  rw [exp_neg_tsum _ fun c hc => (norm_x h w u c hc).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [two_le_q w.1]) (by linarith)), fac, al, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun c _ => ?_)
  rw [Function.comp_apply, mul_assoc, ← Complex.cpow_add _ _ (q_ne _)]
  congr 3
  ring

def added (Tw : Tower k) (Sig Sig' : Finset (RamanujanSelberg.Pl k)) : Finset {w : RamanujanSelberg.Pl k // w ∉ Tw.S} :=
  (Sig' \ Sig).subtype (· ∉ Tw.S)

theorem twistedPartialEulerProduct_enlarge (h : Fine Tw t β D) {φd : ArtinGalois.Pair.Dat k} (hφ : ∀ v m, φd v m = ps (β v) m)
    {Sig Sig' : Finset (RamanujanSelberg.Pl k)} (hs : Sig ⊆ Sig') {u : ℂ} (hu : 1 < u.re) :
    ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw Sig' φd t u = ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw Sig φd t u * ∏ w ∈ added Tw Sig Sig', fac t β w u := by
  have e : ∀ S0 : Finset (RamanujanSelberg.Pl k), ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw S0 φd t u =
      Complex.exp (∑' p, if p.1.1 ∈ S0 then 0 else raw t β u p) := fun S0 => by
    unfold ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct
    simp only [hφ]
    rfl
  rw [e, e]
  set A := added Tw Sig Sig' with hA
  set H : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ → ℂ := fun p => if p.1 ∈ A then raw t β u p else 0 with hH
  have hsum := summable_eulerTerm h hu
  have hS : Summable fun p => if p.1.1 ∈ Sig then 0 else raw t β u p := by
    refine Summable.of_norm_bounded hsum.norm fun p => ?_
    split_ifs <;> simp
  have hHs : Summable H := by
    refine Summable.of_norm_bounded hsum.norm fun p => ?_
    simp only [hH]
    split_ifs <;> simp
  have hsplit : (fun p => if p.1.1 ∈ Sig' then 0 else raw t β u p) =
      fun p => (if p.1.1 ∈ Sig then 0 else raw t β u p) - H p := funext fun p => by
    by_cases h1 : p.1.1 ∈ Sig
    · simp [hH, hA, added, h1, hs h1]
    · by_cases h2 : p.1.1 ∈ Sig' <;> simp [hH, hA, added, h1, h2]
  rw [hsplit, hS.tsum_sub hHs, sub_eq_add_neg, Complex.exp_add]
  congr 1
  rw [hHs.tsum_prod, tsum_eq_sum (s := A) fun w hw => by simp [hH, hw], ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun w hw => ?_
  simp only [hH, hw, if_true]
  exact exp_place h w (by linarith)

theorem norm_le_q_rpow_neg_of_mem_al (h : Fine Tw t β D) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) {r : ℝ}
    (hr : ∀ z ∈ β w.1, ‖z‖ ≤ RamanujanSelberg.q w.1 ^ (1 / 2 - r)) : ∀ a ∈ al t β w, ‖a‖ ≤ RamanujanSelberg.q w.1 ^ (-r) := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
  rw [norm_mul, norm_q_cpow]
  refine (mul_le_mul_of_nonneg_right (norm_le_of_mem_pairProducts (h.unit w) hr c hc) (Real.rpow_nonneg (q_pos _).le _)).trans_eq ?_
  rw [← Real.rpow_add (q_pos _)]
  congr 1
  norm_num
  ring

theorem card_al_le (h : Fine Tw t β D) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) : (al t β w).card ≤ Tw.N * D := by
  rw [al, Multiset.card_map, card_pairProducts, h.card_eq_rank]; exact Nat.mul_le_mul_left _ (h.cardb _)

theorem fac_bound (h : Fine Tw t β D) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) (M : ℕ) {u : ℂ} (hu : -(M : ℝ) ≤ u.re) :
    ‖fac t β w u‖ ≤ (2 * RamanujanSelberg.q w.1 ^ M) ^ (Tw.N * D) := by
  have hq : (1 : ℝ) ≤ RamanujanSelberg.q w.1 := by linarith [two_le_q w.1]
  have h1 : (1 : ℝ) ≤ RamanujanSelberg.q w.1 ^ M := one_le_pow₀ hq
  refine (prod_norm_le _ (R := 2 * RamanujanSelberg.q w.1 ^ M) fun a ha => ?_).trans
    (pow_le_pow_right₀ (by linarith) (card_al_le h w))
  refine (norm_sub_le _ _).trans ?_
  have h2 : ∀ z ∈ β w.1, ‖z‖ ≤ RamanujanSelberg.q w.1 ^ (1 / 2 - 0 : ℝ) := fun z hz => by
    rw [sub_zero, ← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (h.lt _ z hz).le
  have ha1 : ‖a‖ ≤ 1 := by simpa using norm_le_q_rpow_neg_of_mem_al h w h2 a ha
  have h3 : RamanujanSelberg.q w.1 ^ (-u).re ≤ RamanujanSelberg.q w.1 ^ M := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq (by simpa using by linarith)
  rw [norm_one, norm_mul, norm_q_cpow]
  have := mul_le_mul ha1 h3 (Real.rpow_nonneg (q_pos _).le _) zero_le_one
  linarith

theorem fac_diff (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) : Differentiable ℂ (fac t β w) := by
  unfold fac
  induction al t β w using Multiset.induction_on with
  | empty => simpa using differentiable_const (1 : ℂ)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((differentiable_const _).sub ((differentiable_const a).mul
      (differentiable_id.neg.const_cpow (Or.inl (q_ne w.1))))).mul ih

theorem exists_exponent (β : RamanujanSelberg.Pl k → Multiset ℂ) (hβ : ∀ v, ∀ z ∈ β v, ‖z‖ ^ 2 < RamanujanSelberg.q v) (A : Finset (RamanujanSelberg.Pl k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ A, ∀ z ∈ β v, ‖z‖ ≤ RamanujanSelberg.q v ^ (1 / 2 - r) := by
  have key : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ v ∈ A, ∀ z ∈ (β v).toFinset, ‖z‖ ≤ RamanujanSelberg.q v ^ (1 / 2 - r) := by
    refine (eventually_all_finset A).2 fun v _ => (eventually_all_finset _).2 fun z hz => ?_
    have hlt : ‖z‖ < RamanujanSelberg.q v ^ (1 / 2 - (0 : ℝ)) := by
      rw [sub_zero, ← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt (hβ v z (Multiset.mem_toFinset.1 hz))
    have hc : ContinuousAt (fun r : ℝ => RamanujanSelberg.q v ^ (1 / 2 - r)) 0 :=
      continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl (q_pos v).ne')
    exact ((hc.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  obtain ⟨r, h1, h2⟩ := (key.and self_mem_nhdsWithin).exists
  exact ⟨r, h2, fun v hv z hz => h1 v hv z (Multiset.mem_toFinset.2 hz)⟩

end ArtinGaloisProofs.goodEnlarge
