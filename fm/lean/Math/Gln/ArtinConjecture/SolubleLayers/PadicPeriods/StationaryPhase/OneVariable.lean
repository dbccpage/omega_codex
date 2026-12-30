import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Lipschitz

open Filter Finset
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase
open LevelWeights LT
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [DecidableEq κ]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}

theorem sum_pow (σ : κ →+* T) {i : ℕ} (h : i < Fintype.card κ - 1) : ∑ a : κˣ, σ a ^ i = if i = 0 then -1 else 0 := by
  have := congrArg σ (FiniteField.sum_pow_units κ i)
  have e : Fintype.card κ - 1 ∣ i ↔ i = 0 := ⟨fun k => Nat.eq_zero_of_dvd_of_lt k h, by simp +contextual⟩
  simpa [e, apply_ite σ] using this

theorem sum_inv_pow (σ : κ →+* T) {i : ℕ} (h0 : i ≠ 0) (h : i < Fintype.card κ - 1) : ∑ a : κˣ, (σ a ^ i)⁻¹ = 0 := by
  rw [← Equiv.sum_comp (Equiv.inv κˣ)]; simpa [h0] using sum_pow σ h

@[simp] theorem norm_unit (σ : κ →+* T) (a : κˣ) : ‖σ a‖ = 1 := norm_emb σ a.ne_zero

theorem fourier_exact (σ : κ →+* T) {m Q : ℕ} (hm : m < Q) (hQ : Q < Fintype.card κ - 1) (u v : T) :
    ∑ a : κˣ, (σ a ^ Q)⁻¹ * ((1 + σ a ^ Q * v) * (σ a * u + 1) ^ m - 1) = -v := by
  have (a : κˣ) : (σ a ^ Q)⁻¹ * ((1 + σ a ^ Q * v) * (σ a * u + 1) ^ m - 1) =
      ∑ i ∈ range (m + 1), u ^ i * m.choose i * ((σ a ^ (Q - i))⁻¹ + v * σ a ^ i) - (σ a ^ Q)⁻¹ := by
    have : σ a ≠ 0 := by simp
    rw [mul_sub_one, add_pow, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [pow_sub₀ _ this (by have := mem_range.1 hi; omega)]; field_simp; ring
  simp only [this, sum_sub_distrib, sum_inv_pow σ (by omega) hQ]
  rw [sum_comm, sum_congr rfl fun i hi => by
    have := mem_range.1 hi
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_pow σ (by omega), sum_inv_pow σ (by omega) (by omega)]]
  simp

variable (p f) in
def Lin (σ : κ →+* T) (u : T) (w : κˣ → T) : Prop := ‖u‖ < 1 ∧ ∀ a : κˣ, ‖w a - 1 - σ a * u‖ ≤ ‖u ^ p ^ (f - 1)‖

theorem norm_frobenius_mono {x y : T} (l : ℤ) (h : ‖x‖ ≤ ‖y‖) : ‖frobeniusZPow p l x‖ ≤ ‖frobeniusZPow p l y‖ := by
  rw [norm_frobeniusIterate, norm_frobeniusIterate]; gcongr

variable {σ : κ →+* T} {u : T} {w : κˣ → T}

theorem Lin.map_frobenius_zpow (h : Lin p f σ u w) (l : ℤ) : Lin p f ((frobeniusZPow p l).toRingHom.comp σ) (frobeniusZPow p l u) fun a => frobeniusZPow p l (w a) :=
  ⟨by rw [norm_frobeniusIterate]; exact Real.rpow_lt_one (norm_nonneg _) h.1 (zpow_pos pR0 _),
    fun a => by simpa using norm_frobenius_mono (p := p) l (h.2 a)⟩

theorem Lin.le (h : Lin p f σ u w) (a : κˣ) : ‖w a - 1‖ ≤ ‖u‖ :=
  nle ((h.2 a).trans (by rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) h.1.le (pow_ne_zero _ hp.1.ne_zero))) (by simp)

theorem Lin.one (h : Lin p f σ u w) (a : κˣ) : ‖w a‖ = 1 := none ((h.le a).trans_lt h.1)

theorem fourier_congr {y z : κˣ → T} {r : ℝ} {s : T} (h : ∀ a, ‖y a - z a‖ ≤ r) (e : ∑ a : κˣ, (σ a)⁻¹ * (z a - 1) = s) :
    ‖∑ a : κˣ, (σ a)⁻¹ * (y a - 1) - s‖ ≤ r := by
  rw [← e, ← sum_sub_distrib]
  exact norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans (h 1)) fun a _ => by simpa [← mul_sub] using h a

theorem Lin.top (hf : 2 ≤ f) (h : Lin p f σ u w) (m : ℤ) : ‖∑ a : κˣ, (σ a)⁻¹ * (w a ^ (-m) - 1) - m * u‖ ≤ ‖u‖ ^ 2 := by
  refine fourier_congr (z := fun a => 1 + (-m : ℤ) * (σ a * u)) (fun a => ?_) ?_
  · rw [← sub_sub]
    refine norm_sub_le_trans_ultrametric₂ ((zpow_lin (h.one a) _).trans (by gcongr; exact h.le a)) ?_
    rw [← mul_sub]
    refine nmul (IsUltrametricDist.norm_intCast_le_one _ _) ((h.2 a).trans ?_)
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) h.1.le (Nat.one_lt_pow (by omega) hp.1.one_lt)
  · rw [sum_congr rfl (g := fun a : κˣ => -(m * u) * σ a ^ 0) fun a _ => by
      have : σ a ≠ 0 := by simp
      push_cast; field_simp; ring, ← mul_sum, sum_pow σ (Nat.sub_pos_of_lt Fintype.one_lt_card)]
    simp

theorem Lin.block (hf : 2 ≤ f) (hκ : Fintype.card κ = p ^ f) (h : Lin p f σ u w) (m : ℤ) {v : T} (hv : ‖v‖ ≤ 1) :
    ‖∑ a : κˣ, (σ a)⁻¹ * ((1 + σ a * v) * Phase.frobeniusZPow p (-(f - 1 : ℕ)) (w a) ^ m - 1) - -v‖ ≤ ‖u‖ := by
  have k := h.map_frobenius_zpow (-(f - 1 : ℕ))
  have e (x : T) : Phase.frobeniusZPow p (-(f - 1 : ℕ)) x ^ p ^ (f - 1) = x := by rw [frobenius_pow_prime_pow, add_neg_cancel, frobeniusIterate_zero]
  have Q1 : 1 < p ^ (f - 1) := Nat.one_lt_pow (by omega) hp.1.one_lt
  have Q2 : p ^ (f - 1) + 2 ≤ Fintype.card κ := by
    rw [hκ, ← pow_sub_one_mul (by omega : f ≠ 0)]; nlinarith [hp.1.two_le]
  have k1 := k.one
  have k2 := k.2
  generalize Phase.frobeniusZPow p (T := T) (-(f - 1 : ℕ)) = φ at *
  generalize p ^ (f - 1) = Q at *
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m (by omega : (Q : ℤ) ≠ 0))
  have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < Q)
  have F := fourier_exact (φ.toRingHom.comp σ) (m := r) (Q := Q) (by omega) (by omega) (φ u) v
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e] at F k2
  refine fourier_congr (fun a => ?_) F
  rw [← mul_sub]
  refine nmul (norm_add_le_of_le_ultrametric₄ norm_one.le (by simpa)) ?_
  have a1 : ‖φ (w a) - (φ (σ a) * φ u + 1)‖ ≤ ‖u‖ := by rw [add_comm, ← sub_sub]; exact k2 a
  have a2 : ‖φ (σ a) * φ u + 1‖ ≤ 1 := nle (by rw [_root_.norm_sub_rev]; exact a1.trans h.1.le) (k1 a).le
  rw [← Int.emod_add_mul_ediv m Q, zpow_add₀ (norm_pos_iff.1 (by simp only [k1 a, one_pos])), hr, zpow_mul, zpow_natCast, zpow_natCast, e]
  simpa using norm_mul_sub_mul_le (npow (k1 a).le r) norm_one.le ((norm_pow_sub_pow_le₂ (k1 a).le a2 r).trans a1) ((nzpow (h.one a) (m / Q)).trans (h.le a))

variable (τ σ) in
def four (y : κˣ → T) : R := ∑ a : κˣ, τ.tm (σ a)⁻¹ * (τ.tm (y a) - 1)

theorem four_le {y : κˣ → T} {r : ℝ} (h : ∀ a, ‖τ.tm (y a) - 1‖ ≤ r) : ‖four τ σ y‖ ≤ r :=
  norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans (h 1)) fun a _ => nmul (τ.le_one (by simp)) (h a)

theorem four_sub {y z : κˣ → T} {r : ℝ} (h : ∀ a, ‖τ.tm (y a) - τ.tm (z a)‖ ≤ r) : ‖four τ σ y - four τ σ z‖ ≤ r := by
  simp only [four, ← sum_sub_distrib, ← mul_sub, sub_sub_sub_cancel_right]
  exact norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans (h 1)) fun a _ => nmul (τ.le_one (by simp)) (h a)

theorem four_lift (he : τ.e = 1) {y : κˣ → T} {s : T} {r : ℝ} (hy : ∀ a, ‖y a‖ ≤ 1) (hs : ‖s‖ ≤ 1) (hε : τ.ε ≤ r)
    (h : ‖∑ a : κˣ, (σ a)⁻¹ * (y a - 1) - s‖ ≤ r) : ‖four τ σ y - τ.tm s‖ ≤ r := by
  have b (a : κˣ) : ‖(σ a)⁻¹ * (y a - 1)‖ ≤ 1 := nmul (by simp) (norm_sub_le_of_le_ultrametric₂ (hy a) norm_one.le)
  refine norm_sub_le_trans_ultrametric₂ (le_trans (norm_sub_le_trans_ultrametric₂ ?_ (by rw [_root_.norm_sub_rev]; exact τ.sum' univ b)) hε)
    (τ.sub_le (norm_sum_le_of_le_ultrametric zero_le_one fun a _ => b a) hs hε (by rwa [τ.normTeichmuller₂, he, Real.rpow_one]))
  simp only [four, ← sum_sub_distrib, map_mul, ← mul_sub]
  exact norm_sum_le_of_le_ultrametric τ.ε_pos.le fun a _ => nmul (τ.le_one (by simp)) (by simpa using τ.sub' (hy a) norm_one.le)

variable (f τ) in
structure Scale (e : ℕ) (ϖ : ℝ) : Prop where
  h7 : 7 ≤ p
  hf : 2 ≤ f
  pos : 0 < ϖ
  lt : ϖ < 1
  he : τ.e = 1
  hε : τ.ε ≤ ϖ ^ (10 * f * p ^ e : ℝ)

variable {e : ℕ} {ϖ : ℝ}

theorem fractionalPow_neg_eq_frobeniusIterate_zpow (x : T) {α : IntAwayPrime p} {m l : ℤ} (h : (α : ℚ) = m * p ^ l) : pw x (-α) = frobeniusZPow p l x ^ (-m) := by
  rw [fracPow_neg, fracPow_eq_frobenius_zpow x h, zpow_neg]

namespace Scale
variable (S : Scale f τ e ϖ) {a b : ℝ}
include S

theorem le (h : b ≤ a) : ϖ ^ a ≤ ϖ ^ b := Real.rpow_le_rpow_of_exponent_ge S.pos S.lt.le h
theorem one_le (h : b ≤ 0) : 1 ≤ ϖ ^ b := by simpa using S.le h
theorem ε (h : a ≤ 10 * p ^ e) : τ.ε ≤ ϖ ^ a := S.hε.trans (S.le (by
  have : (2 : ℝ) ≤ f := mod_cast S.hf
  nlinarith [pow_pos (pR0 (p := p)) e]))

theorem tm {w : T} (h1 : ‖w‖ ≤ 1) (hε : τ.ε ≤ a) (h : ‖w - 1‖ ≤ a) : ‖τ.tm w - 1‖ ≤ a := by
  simpa using τ.sub_le h1 norm_one.le hε (by rwa [τ.normTeichmuller₂, S.he, Real.rpow_one])

theorem root {w : T} (ha : 0 < a) (h : ‖w - 1‖ ≤ ϖ ^ a) (l : ℕ) :
    ‖frobeniusZPow p (-l) w‖ = 1 ∧ ‖frobeniusZPow p (-l) w - 1‖ ≤ ϖ ^ (a / p ^ l) := by
  refine ⟨by rw [norm_frobeniusIterate, none (h.trans_lt (Real.rpow_lt_one S.pos.le S.lt ha)), Real.one_rpow], ?_⟩
  rw [← map_one (frobeniusZPow p (-l)), ← map_sub, norm_frobeniusIterate, div_eq_mul_inv, Real.rpow_mul S.pos.le, zpow_neg, zpow_natCast]
  gcongr

theorem low {j : ℕ} {w : T} (h : ‖w - 1‖ ≤ ϖ ^ (0.6 * p ^ (f * K f e j) : ℝ)) {β : IntAwayPrime p} (hβ : lev β ≤ j) :
    ‖τ.tm (pw w (-β)) - 1‖ ≤ ϖ ^ (wt p f e (j + 1) + 1.1 * D p f e j - wt p f e (lev β)) := by
  have h7 : (7 : ℝ) ≤ p := mod_cast S.h7
  obtain ⟨m, hm⟩ := lev_le'.1 (le_refl (lev β))
  rw [fractionalPow_neg_eq_frobeniusIterate_zpow w hm, ← map_zpow₀]
  have r := S.root (by positivity) ((nzpow (w := w) (S.root (by positivity) h 0).1 (-m)).trans h)
  generalize w ^ (-m) = v at r
  generalize lev β = l at hβ
  induction hβ using Nat.decreasingInduction with
  | self =>
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := j)
    rw [wt_succ]
    refine S.tm (r j).1.le (S.ε (by linarith [D_le p e j S.hf])) ((r j).2.trans (S.le ?_))
    rw [show (0.6 * p ^ (f * K f e j) / p ^ j : ℝ) = 0.6 * p * D p f e j by unfold D; field_simp; ring]
    nlinarith
  | of_succ l hl ih =>
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := l)
    have d1 := D_le p e l S.hf
    have b := S.tm (r (l + 1)).1.le (S.ε (a := 0.6 * D p f e l) (by linarith)) ((r (l + 1)).2.trans (S.le (by
      rw [D, mul_div_assoc]; gcongr; exacts [pR.le, K_mono hl.le])))
    have := norm_pow_p_sub hp.1 (τ.le_one (r (l + 1)).1.le) norm_one.le (τ.norm_p.trans (S.ε (a := 1.1 * D p f e l) (by linarith)))
      ((pow_le_pow_left₀ (norm_nonneg _) b _).trans (by
        rw [← Real.rpow_mul_natCast S.pos.le, Nat.cast_pred hp.1.pos]; exact S.le (by nlinarith)))
    rw [← map_pow, ← frobenius_one_eq_pow, frobenius_frobenius, one_pow, show (1 + -(l + 1 : ℕ) : ℤ) = -l by omega] at this
    refine this.trans ((mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg S.pos.le _)).trans ?_)
    rw [← Real.rpow_add S.pos, wt_succ (j := l)]; exact S.le (by linarith)

theorem small {j : ℕ} {w : T} (h : ‖w - 1‖ ≤ ϖ ^ (0.6 * p ^ (f * K f e j) : ℝ)) (β : IntAwayPrime p) :
    ‖τ.tm (pw w (-β))‖ ≤ 1 ∧ ‖τ.tm (pw w (-β)) - 1‖ ≤ ϖ ^ (wt p f e (j + 1) - wt p f e (lev β)) := by
  have p0 := pR0 (p := p)
  have w1 : ‖w‖ = 1 := (S.root (by positivity) h 0).1
  have a : ‖τ.tm (pw w (-β))‖ ≤ 1 := τ.le_one (by simp [norm_fracPow, w1])
  refine ⟨a, ?_⟩
  rcases le_or_gt (lev β) j with c | c
  · exact (S.low h c).trans (S.le (by linarith [D_nonneg (p := p) (f := f) (e := e) (j := j)]))
  · exact (norm_sub_le_of_le_ultrametric₂ a norm_one.le).trans (S.one_le (sub_nonpos.2 (wt_mono c)))

theorem mult {j : ℕ} {w : T} (h : ‖w - 1‖ ≤ ϖ ^ (0.4 * p ^ K f e j : ℝ)) :
    ‖τ.tm w - 1‖ ≤ ϖ ^ (wt p f e (j + 1) + 1.1 * D p f e j) := by
  have h7 : (7 : ℝ) ≤ p := mod_cast S.h7
  induction j generalizing w with
  | zero =>
    have := wt_le p e 0 S.hf S.h7
    refine S.tm (S.root (by positivity) h 0).1.le (S.ε ?_) (h.trans (S.le this))
    rw [K_zero] at this; linarith [one_le_pow₀ (n := e) (pR (p := p)).le]
  | succ j ih =>
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := j + 1)
    have d1 := D_le p e (j + 1) S.hf
    rw [wt_succ]
    rcases (K_mono (f := f) (e := e) (Nat.le_add_right j 1)).eq_or_lt with c | c
    · have : D p f e j = p * D p f e (j + 1) := by unfold D; rw [← c]; field_simp; ring
      exact (ih (c ▸ h)).trans (S.le (by nlinarith))
    obtain ⟨r1, r2⟩ := S.root (by positivity) h 1
    have c1 : (p : ℝ) ^ K f e j / p ^ 0 ≤ p ^ K f e (j + 1) / p ^ 1 := frac_le c
    have c2 : D p f e (j + 1) ≤ p ^ K f e (j + 1) / p ^ 1 := frac_le (by have := K_spec e (j + 1) S.hf; omega)
    rw [mul_div_assoc] at r2
    rw [pow_zero, div_one] at c1
    have b := S.tm r1.le (S.ε (a := 0.4 * D p f e (j + 1)) (by linarith)) (r2.trans (S.le (by linarith)))
    have := norm_pow_p_sub hp.1 (τ.le_one r1.le) norm_one.le (τ.norm_p.trans (S.ε (a := 2.2 * D p f e (j + 1)) (by linarith)))
      ((pow_le_pow_left₀ (norm_nonneg _) b _).trans (by
        rw [← Real.rpow_mul_natCast S.pos.le, Nat.cast_pred hp.1.pos]; exact S.le (by nlinarith)))
    rw [← map_pow, ← frobenius_one_eq_pow, frobenius_frobenius, one_pow] at this
    refine le_trans this ((mul_le_mul_of_nonneg_left (ih (r2.trans (S.le (by linarith)))) (Real.rpow_nonneg S.pos.le _)).trans ?_)
    rw [← Real.rpow_add S.pos]; exact S.le (by linarith [D_nonneg (p := p) (f := f) (e := e) (j := j)])
end Scale

variable (p f) in
structure Known (ϖ : ℝ) (σ : κ →+* T) (δ c₁ : T) (k : ℕ) (x : T) (w m : κˣ → T) : Prop where
  lin : Lin p f σ (δ ^ p ^ (f * k) / x) w
  mult : ∀ a, ‖m a - 1‖ ≤ ϖ ^ (0.4 * p ^ k : ℝ)
  diff : k = 0 → ∀ a : κˣ, ‖m a - (1 + σ a * (c₁ * x))‖ ≤ ϖ ^ (0.6 : ℝ)

theorem Scale.relation (S : Scale f τ e ϖ) (hκ : Fintype.card κ = p ^ f) (σ : κ →+* T) {δ c₁ : T} (hδ : ‖δ‖ = ϖ)
    (h1 : ϖ ^ (1 / 6 : ℝ) ≤ ‖c₁‖) (h2 : ‖c₁‖ ≤ 1) {α : IntAwayPrime p} (α0 : 0 < α) (α1 : α ≠ 1) :
    ∃ (η : IntAwayPrime p) (σ' : κ →+* T) (u : T) (c : IntAwayPrime p → T), 0 < α + η ∧ c α = 1 ∧ ∀ x : T, ‖x‖ = ϖ ^ (0.4 : ℝ) →
      ϖ ^ (p ^ e : ℝ) ≤ ‖u * pw x (-η)‖ ∧ ∀ w m, Known p f ϖ σ δ c₁ (K f e (lev α - 1)) x w m → ∀ β,
        ‖four τ σ' (fun a => m a * pw (w a) (-β)) - τ.tm (c β * (u * pw x (-η)))‖ ≤
          ‖u * pw x (-η)‖ * ϖ ^ (0.01 * (1 / p ^ f) + wt p f e (lev α) - wt p f e (lev β)) := by
  have p0 := pR0 (p := p)
  have ϖ0 := S.pos
  have g0 : 0 < 1 / (p : ℝ) ^ f := by positivity
  have g1 : 1 / (p : ℝ) ^ f ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ pR.le) (by positivity)
  have e1 : 1 ≤ (p : ℝ) ^ e := one_le_pow₀ pR.le
  have wm := wt_mono (p := p) (f := f) (e := e)
  rcases hα : lev α with _ | j
  · refine ⟨-1, σ, -c₁, 1, ?_, rfl, fun x hx => ?_⟩
    · obtain ⟨m, hm⟩ := lev_le.1 hα.le
      obtain rfl : α = m := Subtype.ext (by simpa using hm)
      norm_cast at α0 α1 ⊢; omega
    simp only [neg_neg, fracPow_one, neg_mul, norm_neg, Pi.one_apply, one_mul, wt_zero, Nat.zero_sub, K_zero]
    have u1 : ϖ ^ (1 / 6 + 0.4 : ℝ) ≤ ‖c₁ * x‖ := by rw [Real.rpow_add ϖ0, norm_mul, hx]; gcongr
    have u2 : ‖c₁ * x‖ ≤ 1 := nmul h2 (hx ▸ Real.rpow_le_one ϖ0.le S.lt.le (by norm_num))
    refine ⟨(S.le (by linarith)).trans u1, fun w m H β => le_trans ?_ (mul_le_mul_of_nonneg_right u1 (by positivity))⟩
    rw [← Real.rpow_add ϖ0]
    have w1 (a) : ‖pw (w a) (-β)‖ ≤ 1 := by simp [norm_fracPow, H.lin.one]
    have y1 (a) : ‖m a * pw (w a) (-β)‖ ≤ 1 := nmul (S.root (by positivity) (H.mult a) 0).1.le (w1 a)
    rcases le_or_gt f (lev β) with c | c
    · exact (norm_sub_le_of_le_ultrametric₂ (four_le fun a => norm_sub_le_of_le_ultrametric₂ (τ.le_one (y1 a)) norm_one.le) (τ.le_one (by rwa [norm_neg]))).trans
        (S.one_le (by linarith [wm c, wt_f p e S.hf]))
    refine le_trans (four_lift S.he y1 (by rwa [norm_neg]) (S.ε (a := 0.6) (by linarith)) ?_)
      (S.le (by have : 0 ≤ wt p f e (lev β) := wm (Nat.zero_le _); linarith))
    refine norm_sub_le_trans_ultrametric₂ (fourier_congr (z := fun a => (1 + σ a * (c₁ * x)) * pw (w a) (-β))
      (fun a => by rw [← sub_mul]; exact nmul' (H.diff rfl a) (w1 a)) rfl) ?_
    obtain ⟨n, hn⟩ := lev_le'.1 (show lev β ≤ f - 1 by omega)
    simp only [fractionalPow_neg_eq_frobeniusIterate_zpow _ hn]
    refine (H.lin.block S.hf hκ _ u2).trans ?_
    rw [show (0.6 : ℝ) = 1 - 0.4 by norm_num, Real.rpow_sub ϖ0]; simp [hδ, hx]
  choose! num n1 n2 using fun (β : IntAwayPrime p) (h : lev β = j + 1) => h ▸ lev_spec (a := β) (by omega)
  have nα : ‖(num α : T)‖ = 1 := norm_int (n1 α hα)
  have nα0 : (num α : T) ≠ 0 := norm_pos_iff.1 (by simp only [nα, one_pos])
  refine ⟨ppow p (-(j + 1 : ℕ)), (frobeniusZPow p (-(j + 1 : ℕ))).toRingHom.comp σ, num α * frobeniusZPow p (-(j + 1 : ℕ)) (δ ^ p ^ (f * K f e j)),
    fun β => if lev β = j + 1 then num β / num α else 0, add_pos α0 (ppow_pos _), by simp [hα, nα0], fun x hx => ?_⟩
  rw [fracPow_neg x, fractionalPow_primePow, mul_assoc, ← div_eq_mul_inv, ← map_div₀, norm_mul, nα, one_mul, Nat.add_sub_cancel]
  have k1 : 1 ≤ (p : ℝ) ^ (f * K f e j) := one_le_pow₀ pR.le
  have u0 : ‖δ ^ p ^ (f * K f e j) / x‖ = ϖ ^ (p ^ (f * K f e j) - 0.4 : ℝ) := by
    rw [Real.rpow_sub ϖ0, norm_div, norm_pow, hδ, hx]; norm_cast
  obtain ⟨v, u1, v1, v2⟩ : ∃ v : ℝ, ‖frobeniusZPow p (-(j + 1 : ℕ)) (δ ^ p ^ (f * K f e j) / x)‖ = ϖ ^ v ∧ 0.6 * D p f e j ≤ v ∧ v ≤ D p f e j := by
    refine ⟨(p ^ (f * K f e j) - 0.4) / p ^ (j + 1), by rw [norm_frobeniusIterate, u0, ← Real.rpow_mul ϖ0.le, zpow_neg, zpow_natCast]; rfl, ?_, ?_⟩
    · rw [D, ← mul_div_assoc]; gcongr; linarith
    · rw [D]; gcongr; linarith
  have d0 := D_ge p e j S.hf
  have d1 := D_le p e j S.hf
  rw [u1]
  refine ⟨S.le (by linarith), fun w m H β => ?_⟩
  rw [← Real.rpow_add ϖ0]
  have w1 (a) : ‖pw (w a) (-β)‖ ≤ 1 := by simp [norm_fracPow, H.lin.one]
  have b0 : 0 ≤ wt p f e (lev β) := wm (Nat.zero_le _)
  refine norm_sub_le_trans_ultrametric₂ (four_sub (z := fun a => pw (w a) (-β)) fun a => ?_) ?_
  · rw [map_mul, ← sub_one_mul]
    exact nmul' ((S.mult (H.mult a)).trans (S.le (by linarith))) (τ.le_one (w1 a))
  have H' := H.lin.map_frobenius_zpow (-(j + 1 : ℕ))
  beta_reduce
  split_ifs with c
  · rw [← mul_assoc, div_mul_cancel₀ _ nα0, c]
    refine four_lift S.he w1 (nmul (IsUltrametricDist.norm_intCast_le_one _ _) H'.1.le) (S.ε (by linarith)) ?_
    simp only [fractionalPow_neg_eq_frobeniusIterate_zpow _ (n2 β c)]
    refine (H'.top S.hf _).trans ?_
    rw [u1, sq, ← Real.rpow_add ϖ0]; exact S.le (by linarith)
  rw [zero_mul]
  rcases (by omega : lev β ≤ j ∨ j + f + 1 ≤ lev β ∨ j + 1 + 1 ≤ lev β ∧ lev β ≤ f - 1 + (j + 1)) with c | c | ⟨c, c'⟩
  · rw [map_zero, sub_zero]
    exact four_le fun a => (S.low ((H.lin.le a).trans (u0 ▸ S.le (by linarith))) c).trans (S.le (by linarith))
  · rw [map_zero, sub_zero]
    have := wm c
    rw [wt_succ] at this
    exact four_le fun a => (norm_sub_le_of_le_ultrametric₂ (τ.le_one (w1 a)) norm_one.le).trans
      (S.one_le (by linarith [D_add p e j S.hf, wm (show j + 1 ≤ j + f by have := S.hf; omega)]))
  have := wm c
  rw [wt_succ] at this
  refine le_trans (four_lift S.he w1 (by simp) (S.ε (a := v) (by linarith)) ?_) (S.le (by linarith [D_ge p e (j + 1) S.hf]))
  obtain ⟨n, hn⟩ := lev_le'.1 c'
  rw [Nat.cast_add, neg_add] at hn
  simpa only [fractionalPow_neg_eq_frobeniusIterate_zpow _ hn, mul_zero, add_zero, one_mul, neg_zero, frobenius_frobenius, u1] using H'.block S.hf hκ (-n) (v := 0) (by simp)

end ArtinSoluble.P.Phase
