import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Logarithm
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology
namespace ArtinSoluble.P.LubinTateResidues.Line
open Phase Phase.LT
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ} {y : L.X}
local notation "𝕠" => WittVector p κ

theorem norm_teichmuller_frobenius_sub_le {s t : B.T} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (l : ℤ) :
    ‖B.tm n (frobeniusZPow p l (s - t))‖ ≤ max ‖B.tm n (frobeniusZPow p l s) - B.tm n (frobeniusZPow p l t)‖ (p : ℝ)⁻¹ := by
  have le : ∀ {t : B.T}, ‖t‖ ≤ 1 → ‖frobeniusZPow p l t‖ ≤ 1 := fun h => by
    rw [norm_frobeniusIterate]; exact Real.rpow_le_one (norm_nonneg _) h (by positivity)
  refine nle (le_max_of_le_right ?_) (le_max_left _ _)
  rw [norm_sub_rev, map_sub]; exact (B.teich n).sub' (le hs) (le ht)

theorem teichmuller_frobenius_ext {s t : B.T} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (h : ∀ l, B.tm n (frobeniusZPow p l s) = B.tm n (frobeniusZPow p l t)) : s = t := by
  rw [← sub_eq_zero, ← map_eq_zero (B.tm n), ← norm_le_zero_iff]
  refine ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (pR (p := p)))).comp
    (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)) fun k => ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_teichmuller_frobenius_sub_le (n := n) hs ht (-k)) (p ^ k)
  rw [← norm_pow, ← map_pow, frobenius_pow_prime_pow] at this
  simpa [h] using this

theorem Y_zero (h : Lo L n n y = 0) (e : ‖y‖ = ‖L.ξ‖) : ‖Y B f n (-1) (L.c y) ^ (p ^ f - 1) + p‖ < ‖(p : C)‖ := by
  have hq := four_le L
  have := Log_sub (n := n) (e := (p : ℝ) ^ f + 1) (pow_pos pR0 f) ((L.norm_c _).trans (e.trans ϖ_ξ)).le {0, -1} fun i hi => by
    generalize (p : ℝ) ^ f = q at *
    obtain k | k : (1 : ℝ) ≤ i ∨ (i : ℝ) + 2 ≤ 0 := by simp at hi; norm_cast; omega
    · have := bernoulli_int (q := q) (by linarith) i 0
      simp only [zpow_zero, Int.cast_zero] at this
      have : 1 ≤ i * (q - 1) := by nlinarith
      nlinarith
    · have : 0 < q * q ^ i := by positivity
      nlinarith
  have E := Y_pow (f := f) (n := n) (-1) (L.c y) 1
  rw [mul_one, ← pow_sub_one_mul (pow_ne_zero f hp.1.ne_zero), Nat.cast_one, neg_add_cancel] at E
  have N : ‖Y B f n (-1) (L.c y)‖ = ϖ L := by simp [norm_Y, ϖ, e]
  rw [← Lo_apply, h, zero_sub, norm_neg, Finset.sum_pair (by decide), neg_zero, zpow_zero, one_mul, neg_neg, zpow_one, ← E, ← add_mul,
    norm_mul, N, Real.rpow_add_one ϖ_pos.ne'] at this
  rw [B.norm_prime_eq_inv₈, ϖ_p L]
  exact (le_of_mul_le_mul_right this ϖ_pos).trans_lt (ϖ_lt_iff.2 (by linarith))

theorem exists_digit (h : Lo L n n y = 0) (le : ‖y‖ ≤ ‖L.ξ‖) : ∃ a : 𝕠, ‖y - a • L.ξ‖ < ‖L.ξ‖ := by
  rcases le.lt_or_eq with lt | e; · exact ⟨0, by simpa⟩
  obtain ⟨u, hu⟩ : ∃ u, u * L.c L.ξ = L.c y := ⟨_, div_mul_cancel₀ _ (norm_pos_iff.1 (by rw [L.norm_c]; exact L.ξ_pos))⟩
  have u1 : ‖u‖ = 1 := by simpa [e, L.ξ_ne] using congrArg norm hu
  have h1 : ‖Y B f n (-1) (u ^ (p ^ f - 1)) - Y B f n (-1) 1‖ < 1 := by
    have k := Y_ξ (L := L) (n := n)
    have := (norm_sub_le_of_le_ultrametric₂ (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt (Y_zero h e) k)
    rw [add_sub_add_right_eq_sub, ← hu, map_mul, mul_pow, ← sub_one_mul, norm_mul,
      neq (a := Y B f n (-1) (L.c L.ξ) ^ _) (b := -(p : C)) (by simpa using k), norm_neg] at this
    rw [map_pow, map_one]; by_contra! c; exact this.not_ge (le_mul_of_one_le_left (norm_nonneg _) c)
  have h2 : ‖u ^ p ^ f - u‖ < 1 := by
    have : ‖Y B f n (-1) (u ^ (p ^ f - 1) - 1)‖ < 1 := by
      simp only [Y_apply] at h1 ⊢
      exact (norm_teichmuller_frobenius_sub_le (s := u ^ (p ^ f - 1)) (t := 1) (by simp [u1]) (by simp) _).trans_lt (max_lt h1 (inv_lt_one_of_one_lt₀ pR))
    rw [norm_Y] at this
    rw [← pow_sub_one_mul (pow_ne_zero f hp.1.ne_zero), ← sub_one_mul, norm_mul, u1, mul_one]
    by_contra! c; exact this.not_ge (Real.one_le_rpow c (by positivity))
  obtain ⟨a, ha⟩ : ∃ a, ‖u - L.emb a‖ < 1 := by
    have c := Fintype.one_lt_card (α := κ)
    have m := Polynomial.monic_X_pow_sub (p := (Polynomial.X : Polynomial κ)) (n := Fintype.card κ)
      (by rw [Polynomial.degree_X]; exact_mod_cast c)
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq m
      (by rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ c]; rfl)
    rw [FiniteField.roots_X_pow_card_sub_X] at this
    have : ∏ a, (u - L.emb a) = u ^ p ^ f - u := by
      simpa [Polynomial.eval₂_finset_prod, L.card] using congrArg (Polynomial.eval₂ L.emb u) this
    rw [← this, norm_prod] at h2
    by_contra! c; exact h2.not_ge (Finset.one_le_prod₀ fun a _ => c a)
  refine ⟨WittVector.teichmuller p a, ?_⟩
  rw [← L.norm_sub, L.c_teich, ← hu, ← sub_mul, norm_mul, L.norm_c]; exact mul_lt_of_lt_one_left L.ξ_pos ha

theorem type_ne (j) {a : 𝕠} (h : a ≠ 0) : B.type L.τ₀ j a ≠ 0 := by
  obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a h
  rw [map_mul, map_pow, map_natCast]
  exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.1 (by rw [B.norm_prime_eq_inv₈]; exact inv_pos.2 pR0))) (u.isUnit.map _).ne_zero

theorem step (h : Lo L n n y = 0 ∧ ‖y‖ ≤ ‖L.ξ‖) : ∃ (a : 𝕠) (x : _), y = a • L.ξ + (p : 𝕠) • x ∧ Lo L n n x = 0 ∧ ‖x‖ ≤ ‖L.ξ‖ := by
  obtain ⟨a, ha⟩ := exists_digit h.1 h.2
  obtain ⟨x, e⟩ := L.div 1 (y - a • L.ξ)
  rw [e, L.norm_ppow, mul_one] at ha
  rw [pow_one] at e
  have z : Lo L n n x = 0 := mul_left_cancel₀ (type_ne (L := L) n (WittVector.p_nonzero p κ)) (by rw [← Lo_smul, ← e]; simp [h.1])
  refine ⟨a, x, by rw [← e, add_sub_cancel], z, not_lt.1 fun lt => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ϖ L ^ s = ‖x‖ := ⟨_, Real.rpow_logb ϖ_pos ϖ_lt.ne (L.ξ_pos.trans lt)⟩
  rw [← hs, ϖ_pow, ϖ_ξ, ϖ_lt_iff, Nat.cast_pow, lt_mul_iff_one_lt_left (pow_pos pR0 f)] at ha
  rw [← hs, ϖ_ξ, ϖ_lt_iff] at lt
  obtain ⟨c, c1, hc⟩ := Log_dominant L n ha lt
  exact c1.not_ge (by simpa [← Lo_apply, z] using hc (L.c x) (by simp [hs]))

theorem small (y : L.X) : Tendsto (fun k : ℕ => ‖y‖ ^ p ^ (f * k)) atTop (𝓝 0) := by
  simp only [pow_mul]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (L.norm_lt y)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (L.card ▸ Fintype.one_lt_card))

theorem exists_smul (h : Lo L n n y = 0) (le : ‖y‖ ≤ ‖L.ξ‖) : ∃ a : 𝕠, y = a • L.ξ := by
  choose! a x e k using fun y => step (L := L) (n := n) (y := y)
  have it : ∀ i, Lo L n n (x^[i] y) = 0 ∧ ‖x^[i] y‖ ≤ ‖L.ξ‖ := fun i =>
    Set.MapsTo.iterate (s := {y | Lo L n n y = 0 ∧ ‖y‖ ≤ ‖L.ξ‖}) k i ⟨h, le⟩
  let A (m) := ∑ i ∈ Finset.range m, p ^ i * a (x^[i] y)
  have hA : ∀ m, y = A m • L.ξ + (p : 𝕠) ^ m • x^[m] y := fun m => by
    induction m with
    | zero => simp [A]
    | succ m ih =>
      rw [e _ (it m)] at ih
      refine ih.trans ?_
      simp only [A, Finset.sum_range_succ, Function.iterate_succ_apply']; module
  have md : ∀ (m : ℕ) (u v : 𝕠), u ≡ v [SMOD (Ideal.span {(p : 𝕠)} ^ m • ⊤ : Ideal 𝕠)] ↔ (p : 𝕠) ^ m ∣ v - u := fun m u v => by
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_sub_comm]
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : 𝕠)}) A fun {i j} l => (md _ _ _).2 (by
    rw [← Finset.sum_Ico_eq_sub _ l]
    exact Finset.dvd_sum fun m hm => (pow_dvd_pow _ (Finset.mem_Ico.1 hm).1).mul_right _)
  refine ⟨b, eq_of_norm_sub_le_zero (ge_of_tendsto' (small L.ξ) fun m => ?_)⟩
  rw [show y - b • L.ξ = (p : 𝕠) ^ m • x^[m] y - (b - A m) • L.ξ by linear_combination (norm := module) hA m]
  refine norm_sub_le_of_le_ultrametric₂ ?_ (L.norm_dvd ((md _ _ _).1 (hb m)) _)
  rw [L.norm_ppow]; gcongr; exact (it m).2

theorem line (h : Lo L n n y = 0) (ne : y ≠ 0) : ∃ (k : ℕ) (a : 𝕠), a ≠ 0 ∧ (p : 𝕠) ^ k • y = a • L.ξ := by
  obtain ⟨k, hk⟩ := ((small y).eventually_le_const L.ξ_pos).exists
  obtain ⟨a, e⟩ := exists_smul (n := n) (y := (p : 𝕠) ^ k • y) (by simp [h]) (by rwa [L.norm_ppow])
  exact ⟨k, a, fun z => by simpa [z, L.norm_ppow, ne] using congrArg norm e, e⟩

variable (n) in
theorem ext {x : L.X} (h : ∀ j, Lo L n j x = Lo L n j y) : x = y := by
  by_contra ne
  obtain ⟨k, a, a0, e⟩ := line (n := n) (by simp [h]) (sub_ne_zero.2 ne)
  refine mul_ne_zero (type_ne (L := L) (n + 1 + 0) a0) (Lo_ξ_ne (L := L) (n := n) ⟨0, by have := L.two_le; omega⟩) ?_
  rw [← Lo_smul, ← e]; simp [h]

end ArtinSoluble.P.LubinTateResidues.Line
