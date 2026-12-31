import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.CartierDuality
import Gln.ForMathlib.Compatibility.Basic
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Logarithm
noncomputable section
namespace ArtinSoluble.P.Honda
open Filter Topology Phase Finset Polynomial
variable {p f : ℕ} [hp : Fact p.Prime] {κ K : Type} [Field κ] [Fintype κ] [CharP κ p] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
local notation "𝔬" => WittVector p κ

theorem base_witt (hf : 2 ≤ f) (hκ : Fintype.card κ = p ^ f) : Base p 𝔬 f :=
  ⟨hf, WittVector.p_nonzero p κ, fun r => by rw [p_dvd_iff, map_sub, map_pow, ← hκ, FiniteField.pow_card, sub_self]⟩

theorem exists_int (m : ℕ) {b : 𝔬} (h : WittVector.frobenius b = b) : ∃ (n : ℤ) (c : 𝔬), b = n + p ^ m * c := by
  induction m generalizing b with
  | zero => exact ⟨0, b, by simp⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p κ).1 ((Subfield.mem_bot_iff_pow_eq_self κ p (x := b.coeff 0)).2 (by simpa using congrArg (·.coeff 0) h))
    obtain ⟨c, hc⟩ := (p_dvd_iff (b - (n : 𝔬))).2 (by rw [map_sub, map_intCast, hn]; exact sub_self _)
    obtain ⟨k, d, rfl⟩ := ih (b := c) (mul_left_cancel₀ (WittVector.p_nonzero p κ) (by
      have := congrArg WittVector.frobenius hc
      rwa [map_sub, map_mul, map_natCast, map_intCast, h, hc, eq_comm] at this))
    exact ⟨n + p * k, d, by push_cast; linear_combination hc⟩

theorem sum_eval [DecidableEq κ] (t : κ →* K) (ht : Function.Injective t) (hq : 3 ≤ Fintype.card κ) {Q : K[X]} (hQ : Q.natDegree < Fintype.card κ) :
    ∑ u : κˣ, t (u⁻¹ : κˣ) * Q.eval (t u) = Fintype.card κˣ * Q.coeff 1 := by
  simp only [eval_eq_sum_range' hQ, mul_sum, mul_left_comm (t _), ← map_pow, ← map_mul]
  rw [sum_comm, sum_eq_single_of_mem 1 (by simp; omega) fun k hk h1 => ?_]
  · simp
  rw [← mul_sum]
  refine mul_eq_zero_of_right _ (Eq.trans (by simp) (sum_hom_units_eq_zero (t.comp ((Units.coeHom κ).comp (invMonoidHom (α := κˣ) * powMonoidHom (α := κˣ) k))) fun e => ?_))
  have h (u : κˣ) : u = u ^ k := inv_mul_eq_one.1 (Units.ext (ht ((DFunLike.congr_fun e u).trans t.map_one.symm)))
  rw [mem_range] at hk
  cases k with
  | zero => have := Nat.le_of_dvd one_pos ((FiniteField.forall_pow_eq_one_iff κ 1).1 (by simpa using h)); omega
  | succ k => have := Nat.le_of_dvd (by omega) ((FiniteField.forall_pow_eq_one_iff κ k).1 (by simpa [pow_succ] using h)); omega

namespace Tower
variable {E : IntegralType p f (WittVector p κ) K} (t : Tower E)

theorem pow_norm (m : ℕ) : ‖(t.ξ (m + 1)).c‖ ^ (p ^ f) ^ m = ‖(t.ξ 1).c‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := (t.ξ (m + 1 + 1)).c_p
    rw [t.succ, norm_sub_rev] at this
    rwa [pow_succ', pow_mul, ← norm_pow, neq (this.trans_lt (t.big.trans_le (ih ▸ pow_le_of_le_one (norm_nonneg _) (t.ξ _).lt.le (pow_ne_zero _ q_ne))))]

theorem p_smul (a : 𝔬) (m : ℕ) : (p * a) • t.ξ (m + 1) = a • t.ξ m := by rw [mul_comm, mul_smul, t.succ]

theorem smul_eq_zero (a : 𝔬) (m : ℕ) : a • t.ξ m = 0 ↔ (p : 𝔬) ^ m ∣ a := by
  induction m generalizing a with
  | zero => simp [t.zero]
  | succ m ih =>
    by_cases h : (p : 𝔬) ∣ a
    · obtain ⟨b, rfl⟩ := h
      rw [p_smul, ih, pow_succ', mul_dvd_mul_iff_left (WittVector.p_nonzero p κ)]
    · refine iff_of_false (fun e => ?_) fun e => h ((dvd_pow_self _ m.succ_ne_zero).trans e)
      have := t.mixed.pos.trans t.big
      rw [← t.pow_norm m, (WittVector.isUnit_of_coeff_zero_ne_zero a (mt (p_dvd_iff a).2 h)).smul_eq_zero.1 e] at this
      simp [hp.1.ne_zero] at this

theorem smul_eq (a b : 𝔬) (m : ℕ) : a • t.ξ m = b • t.ξ m ↔ WittVector.truncate m a = WittVector.truncate m b := by
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, ← RingHom.sub_mem_ker_iff, WittVector.mem_ker_truncate, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

def G (m : ℕ) : Finset E.Pt := univ.image fun b : TruncatedWittVector p m κ => b.out • t.ξ m

theorem mem_G {m x} : x ∈ t.G m ↔ ∃ a : 𝔬, a • t.ξ m = x := mem_image.trans
  ⟨fun ⟨_, _, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨WittVector.truncate m a, mem_univ _, ((t.smul_eq _ _ _).2 (TruncatedWittVector.truncateFun_out _)).trans h⟩⟩

theorem G_mono : Monotone t.G := monotone_nat_of_le_succ fun m _ h =>
  (t.mem_G.1 h).elim fun a h => t.mem_G.2 ⟨p * a, (t.p_smul a m).trans h⟩

theorem G_le {m x} (h : x ∈ t.G m) : ‖x.c‖ ≤ ‖(t.ξ m).c‖ := (t.mem_G.1 h).elim fun a h => h ▸ IntegralType.Pt.smul_le a _

variable (hκ : Fintype.card κ = p ^ f)
include hκ

theorem card_G (m : ℕ) : #(t.G m) = (p ^ f) ^ m := by
  rw [G, card_image_of_injective _ fun a b e => a.truncateFun_out.symm.trans (((t.smul_eq _ _ _).1 e).trans b.truncateFun_out),
    card_univ, TruncatedWittVector.card, hκ]

theorem prod_le {r : ℝ} {x : E.Pt} (hx : ‖x.c‖ ≤ r) (hr : ‖(t.ξ 1).c‖ ≤ r) (m : ℕ) : ∏ g ∈ t.G m, ‖x.c - g.c‖ ≤ r ^ m := by
  induction m with
  | zero => exact (prod_le_one (fun _ _ => norm_nonneg _) fun g _ => norm_sub_le_of_le_ultrametric₂ x.lt.le g.lt.le).trans (by simp)
  | succ m ih =>
    rw [← prod_sdiff (t.G_mono m.le_succ), pow_succ']
    refine mul_le_mul ?_ ih (by positivity) ((norm_nonneg _).trans hx)
    refine (prod_le_prod (g := fun _ => max ‖x.c‖ ‖(t.ξ (m + 1)).c‖) (fun _ _ => norm_nonneg _)
      fun g hg => norm_sub_le_of_le_ultrametric₂ le_sup_left (le_max_of_le_right (t.G_le (Finset.mem_sdiff.1 hg).1))).trans ?_
    rw [prod_const, card_sdiff_of_subset (t.G_mono m.le_succ), t.card_G hκ, t.card_G hκ]
    refine (pow_le_pow_of_le_one (m := (p ^ f) ^ m) (by positivity) (max_le x.lt.le (t.ξ _).lt.le) ?_).trans ?_
    · have := Nat.mul_le_mul_left ((p ^ f) ^ m) t.mixed.four_le
      rw [Nat.pow_succ]; omega
    · rcases max_choice ‖x.c‖ ‖(t.ξ (m + 1)).c‖ with e | e <;> rw [e]
      · exact (pow_le_of_le_one (norm_nonneg _) x.lt.le (pow_ne_zero _ q_ne)).trans hx
      · rwa [pow_norm]

theorem exists_char {ψ : ℕ → 𝔬 → K} (h0 : ∀ a, ψ 0 a = 1) (hadd : ∀ m a b, ψ m (a + b) = ψ m a * ψ m b) (hs : ∀ m (a : 𝔬), ψ (m + 1) (p * a) = ψ m a) :
    ∃ e : AddChar E.Pt K, IsIntegralPolynomialLimit {IntegralType.Pt.c} e ∧ ∀ m a, e (a • t.ξ m) = ψ m a := by
  have h1 m (c : 𝔬) : ψ m (p ^ m * c) = 1 := by
    induction m with
    | zero => exact h0 _
    | succ m ih => rwa [pow_succ', mul_assoc, hs]
  have h2 m : ∃ χ : E.Pt → K, ∀ a, χ (a • t.ξ m) = ψ m a :=
    ⟨_, Function.FactorsThrough.extend_apply (f := fun a : 𝔬 => a • t.ξ m) (g := ψ m) (fun a b e => by
      obtain ⟨c, hc⟩ := (t.smul_eq_zero (a - b) m).1 (by rwa [sub_smul, sub_eq_zero])
      rw [eq_add_of_sub_eq hc, hadd, h1, one_mul]) 0⟩
  choose χ hχ using h2
  obtain ⟨e, he, hm, h⟩ := Honda.exists_char t.G_mono (χ := χ)
    (fun m x hx => by obtain ⟨a, rfl⟩ := t.mem_G.1 hx; rw [hχ, ← p_smul, hχ, hs])
    (fun m x hx y hy => by
      obtain ⟨a, rfl⟩ := t.mem_G.1 hx
      obtain ⟨b, rfl⟩ := t.mem_G.1 hy
      rw [← add_smul, hχ, hχ, hχ]; exact ⟨t.mem_G.2 ⟨_, rfl⟩, hadd ..⟩)
    fun x => squeeze_zero (fun _ => by positivity) (t.prod_le hκ le_sup_left le_sup_right)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (max_lt x.lt (t.ξ 1).lt))
  replace h m (a : 𝔬) := (h m _ (t.mem_G.2 ⟨a, rfl⟩)).trans (hχ m a)
  exact ⟨⟨e, by simpa [h0] using h 0 0, hm⟩, he, h⟩

theorem period {e : E.Pt → K} (he : IsIntegralPolynomialLimit {IntegralType.Pt.c} e) {π : K} (h : ∀ a : κ,
    ‖e (WittVector.teichmuller p a • t.ξ 1) - 1 - π * ∑ j ∈ range f, E.τ (WittVector.teichmuller p a) ^ p ^ j‖ < ‖π‖) :
    ∃ c : K, ‖c‖ * ‖(t.ξ 1).c‖ = ‖π‖ ∧ ‖c‖ ≤ 1 ∧ ∀ x, ‖e x - e 0 - c * x.c‖ ≤ max ‖(p : K)‖ (‖x.c‖ ^ 2) := by
  classical
  have hq := t.mixed.four_le
  have hf := t.mixed.two_le
  have hP (a : 𝔬) : (ip (t.G 1) e).eval (a • t.ξ 1).c = e (a • t.ξ 1) := eval_interpolationPolynomial (t.mem_G.2 ⟨a, rfl⟩)
  have hc := he.coeff_le (t.G 1)
  have ha := he.approx (t.G 1)
  have hd : (ip (t.G 1) e).natDegree ≤ #(t.G 1) - 1 := natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ fun _ _ _ _ => IntegralType.Pt.ext)
  rw [t.card_G hκ, pow_one] at hd
  generalize ip (t.G 1) e = P at *
  refine ⟨P.coeff 1, ?_, hc 1, fun x => ?_⟩
  · let T : κ →* K := E.τ.toMonoidHom.comp (WittVector.teichmuller p)
    have hT a : (WittVector.teichmuller p a • t.ξ 1).c = T a * (t.ξ 1).c := IntegralType.Pt.c_teich _ _ (by rw [← map_pow, ← hκ, FiniteField.pow_card])
    have hi : Function.Injective T := fun a b e => by
      simpa using congrArg (·.coeff 0) ((t.smul_eq (WittVector.teichmuller p a) (WittVector.teichmuller p b) 1).1 (IntegralType.Pt.ext (by rw [hT, hT, e])))
    let Q : K[X] := P.comp (C (t.ξ 1).c * X) - 1 - C π * ∑ j ∈ range f, X ^ p ^ j
    have hQ : Q.natDegree ≤ p ^ f - 1 := (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_comp_le.trans ((Nat.mul_le_mul hd ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans (by simp))) (by simp)))
      ((natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => by
        rw [natDegree_X_pow]; exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right hp.1.one_lt (mem_range.1 hj)))))
    have h1 : Q.coeff 1 = P.coeff 1 * (t.ξ 1).c - π := by
      have : ∀ j, 1 = p ^ j ↔ j = 0 := fun j => by rw [eq_comm]; simp [hp.1.ne_one]
      simp [Q, coeff_one, this, show 0 < f by omega]
    have h2 : ‖(Fintype.card κˣ : K)‖ = ‖(-1 : K)‖ := neq (by
      rw [Fintype.card_units, hκ, Nat.cast_sub (by omega)]
      simpa using pow_lt_one₀ t.mixed.pos.le t.mixed.lt (show f ≠ 0 by omega))
    obtain ⟨u, -, hu⟩ := IsUltrametricDist.exists_norm_finset_sum_le univ fun u : κˣ => T (u⁻¹ : κˣ) * Q.eval (T u)
    rw [sum_eval T hi (by omega) (by omega), norm_mul, h2, norm_neg, norm_one, one_mul, h1] at hu
    rw [← norm_mul]
    refine neq ((hu.trans (nmul (E.le _) (le_of_eq ?_))).trans_lt (h u))
    rw [← hP, hT, mul_comm (T _)]; simp [Q, T, eval_finset_sum]
  · rw [sub_sub]
    refine norm_sub_le_trans_ultrametric₂ ((ha x).trans ?_) (le_max_of_le_right ?_)
    · refine (prod_le_prod (g := fun _ => max ‖x.c‖ ‖(t.ξ 1).c‖) (fun _ _ => norm_nonneg _)
        fun g hg => norm_sub_le_of_le_ultrametric₂ le_sup_left (le_max_of_le_right (t.G_le hg))).trans ?_
      rw [prod_const, t.card_G hκ, pow_one]
      rcases max_choice ‖x.c‖ ‖(t.ξ 1).c‖ with e | e <;> rw [e]
      · exact le_max_of_le_right (pow_le_pow_of_le_one (norm_nonneg _) x.lt.le (by omega))
      · exact le_max_of_le_left (t.norm ▸ pow_le_pow_of_le_one (norm_nonneg _) (t.ξ 1).lt.le (by omega))
    · have h0 : P.coeff 0 = e 0 := by simpa [coeff_zero_eq_eval_zero] using hP 0
      rw [eval_eq_sum_range' (n := p ^ f + 2) (by omega), sum_range_succ', sum_range_succ', h0]
      simp only [zero_add, pow_one, pow_zero, mul_one, ← sub_sub, add_sub_cancel_right]
      exact norm_sum_le_of_le_ultrametric (by positivity) fun i _ => nmul (hc _) (by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) x.lt.le (by omega))
end Tower
end ArtinSoluble.P.Honda
