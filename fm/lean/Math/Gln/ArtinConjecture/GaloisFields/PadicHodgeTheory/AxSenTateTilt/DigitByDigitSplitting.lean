import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AxSenTateTilt.NormalForm
set_option autoImplicit false
open PadicHodge ArtinSoluble.L.Blk.Tilt ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.AxSenTateTilt
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def IsFixedByCyclotomicKernel₄ (y : Fl p) : Prop := ∀ g : Γ p, chi g = 1 → σF g y = y

theorem step {z : Fl p} (hz : IsZeta z) {y : Fl p} (hy : IsFixedByCyclotomicKernel₄ y) :
    ∃ (m0 : ℕ) (t q : Fl p), IsFractionalZetaSum z t ∧ IsFixedByCyclotomicKernel₄ q ∧ y = m0 + t + piT z * q := by
  obtain ⟨K, m, q, hq⟩ := approx1 hz hy
  have hK : 0 < p ^ K := pow_pos hp.out.pos K
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hK, pow_zero, mul_one] at hq
  set t := ∑ e ∈ Finset.Ico (0 + 1) (p ^ K), (m e : Fl p) * rt K z ^ e with ht
  refine ⟨m 0, t, q, ?_, ?_, by rw [← hq]; ring⟩
  · refine isFractionalZetaSum_sum _ _ fun e he => ?_
    rw [Finset.mem_Ico] at he
    rw [mul_comm]; exact isFractionalZetaSum_root_pow_mul K e (m e) he.1 he.2
  · intro g hg
    have h1 : σF g ((m 0 : Fl p) + t) = (m 0 : Fl p) + t := by
      simp [ht, map_sum, galois_root_eq_of_chi_eq_one hz hg]
    have h2 : piT z * σF g q = piT z * q := by
      have := congrArg (σF g) hq
      rw [map_sub, hy g hg, h1, map_mul, pi_fix hz hg] at this
      rw [← this, hq]
    exact mul_left_cancel₀ (pi_ne hz) h2

theorem expand {z : Fl p} (hz : IsZeta z) {x : Fl p} (hx : IsFixedByCyclotomicKernel₄ x) :
    ∃ (m : ℕ → ℕ) (t q : ℕ → Fl p), (∀ i, IsFractionalZetaSum z (t i)) ∧
      ∀ N, x = ∑ i ∈ Finset.range N, piT z ^ i * ((m i : Fl p) + t i) + piT z ^ N * q N := by
  choose M T Q hT hQ he using fun y : {y : Fl p // IsFixedByCyclotomicKernel₄ y} => step hz y.2
  let s : ℕ → {y : Fl p // IsFixedByCyclotomicKernel₄ y} := fun n => Nat.rec ⟨x, hx⟩ (fun _ y => ⟨Q y, hQ y⟩) n
  refine ⟨fun i => M (s i), fun i => T (s i), fun i => (s i).1, fun i => hT _, fun N => ?_⟩
  induction N with
  | zero => simp [s]
  | succ N ih =>
    have h1 := he (s N)
    have h2 : (s (N + 1)).1 = Q (s N) := rfl
    rw [Finset.sum_range_succ]
    beta_reduce at ih ⊢
    rw [h2]
    calc x = _ := ih
      _ = _ := by rw [h1]; ring

theorem tiltNorm_pi_lt_one {z : Fl p} (hz : IsZeta z) : nF (piT z) < 1 := by
  obtain ⟨ζ, e, pr⟩ := exists_isPrimitiveRoot_eq_untilt_root hz 0
  rw [pow_zero, IsPrimitiveRoot.one_right_iff] at pr
  rw [tiltRoot_zero, pr] at e
  rw [piT, tiltNorm_sub_lt_one_iff_untilt, map_one, ← e]
  simp [UniformSpace.Completion.coe_one]

theorem tiltNorm_le_of_pi_pow_dvd {z : Fl p} {N : ℕ} {d : Fl p} (h : piT z ^ N ∣ d) : nF d ≤ nF (piT z) ^ N := by
  rw [← tiltNorm_pow₃]; exact (tilt_dvd_iff_nF_le _ _).1 h

theorem lim {z : Fl p} (hz : IsZeta z) (s : ℕ → Fl p) (hs : ∀ N, piT z ^ N ∣ s (N + 1) - s N) :
    ∃ L, ∀ N, piT z ^ N ∣ L - s N := by
  have tele : ∀ N j, piT z ^ N ∣ s (N + j) - s N := by
    intro N j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show s (N + (j + 1)) - s N = (s (N + j + 1) - s (N + j)) + (s (N + j) - s N) by rw [← add_assoc]; ring]
      exact dvd_add ((pow_dvd_pow _ (Nat.le_add_right N j)).trans (hs _)) ih
  set a := nF (piT z)
  have a0 : 0 < a := tiltNorm_pos (pi_ne hz)
  have a1 : a < 1 := tiltNorm_pi_lt_one hz
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (norm_p_padicComplex_pos (p := p)) a1
  have c1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, pow_zero] at hc; exact absurd hc (not_lt.2 norm_p_lt.le)
    · exact h
  have key : ∀ n (x y : Fl p), x ≡ y [SMOD (Ideal.span {pb p} ^ n • ⊤ : Submodule (Fl p) (Fl p))] ↔
      nF (x - y) ≤ ‖(p : ℂ_[p])‖ ^ n := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pb_pow_dvd_iff_nF_le]
  have tl : ∀ N M, N ≤ M → nF (s M - s N) ≤ a ^ N := fun N M h => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact tiltNorm_le_of_pi_pow_dvd (tele N j)
  obtain ⟨L, hL⟩ := (tilt_isAdicComplete_span_pb (p := p)).toIsPrecomplete.prec (f := fun m => s (c * m)) fun {m n} h => by
    rw [key, tiltNorm_sub_comm]
    refine (tl _ _ (Nat.mul_le_mul_left c h)).trans ?_
    rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg a0.le _) hc.le _
  refine ⟨L, fun N => ?_⟩
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (pow_pos a0 N) (norm_p_lt (p := p))
  have h1 : nF (L - s (c * (n0 + N))) ≤ a ^ N := by
    rw [tiltNorm_sub_comm]
    exact ((key _ _ _).1 (hL (n0 + N))).trans ((pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le (Nat.le_add_right n0 N)).trans hn0.le)
  have h2 : nF (s (c * (n0 + N)) - s N) ≤ a ^ N := tl _ _ (by nlinarith)
  rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃]
  exact (tiltNorm_sub_le_max_sub_sub _ _ _).trans (max_le h1 h2)

theorem isFractionalZetaSum_pi_pow_mul {z t : Fl p} (i : ℕ) (h : IsFractionalZetaSum z t) : IsFractionalZetaSum z (piT z ^ i * t) := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [pow_succ', mul_assoc]; exact isFractionalZetaSum_pi_mul ih

theorem split {z : Fl p} (hz : IsZeta z) {x : Fl p} (hx : IsFixedByCyclotomicKernel₄ x) : ∃ v v', InV z v ∧ MemFractionalPowerSpan z v' ∧ x = v + v' := by
  obtain ⟨m, t, q, ht, he⟩ := expand hz hx
  obtain ⟨L, hL⟩ := lim hz (fun N => ∑ n ∈ Finset.range N, (m n : Fl p) * piT z ^ n) fun N => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact Dvd.intro_left _ rfl
  refine ⟨L, x - L, ⟨m, fun N => hL N⟩, fun N => ?_, by ring⟩
  obtain ⟨S, v, hv, hsum⟩ := isFractionalZetaSum_sum (z := z) (Finset.range N) (fun i => piT z ^ i * t i)
    fun i _ => isFractionalZetaSum_pi_pow_mul i (ht i)
  refine ⟨S, v, hv, ?_⟩
  rw [← hsum]
  have hs : ∑ i ∈ Finset.range N, piT z ^ i * ((m i : Fl p) + t i) =
      ∑ n ∈ Finset.range N, (m n : Fl p) * piT z ^ n + ∑ i ∈ Finset.range N, piT z ^ i * t i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have : x - L - ∑ i ∈ Finset.range N, piT z ^ i * t i =
      -(L - ∑ n ∈ Finset.range N, (m n : Fl p) * piT z ^ n) + piT z ^ N * q N := by
    conv_lhs => rw [he N, hs]
    ring
  rw [this]
  exact dvd_add ((dvd_neg).2 (hL N)) (dvd_mul_right _ _)

theorem InV_pi_pow_mul {z x : Fl p} (k : ℕ) (h : InV z x) : InV z (piT z ^ k * x) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc]; exact InV_pi_mul ih

theorem InV'_mul_pi {z y : Fl p} (h : MemFractionalPowerSpan z y) : MemFractionalPowerSpan z (piT z * y) := by
  intro N
  obtain ⟨S, v, hv, hd⟩ := h N
  refine ⟨S, fun je => piT z * v je, fun je hje => ⟨(hv je hje).1, InV_pi_mul (hv je hje).2⟩, ?_⟩
  have : piT z * y - ∑ je ∈ S, zr z je.1 ^ je.2 * (piT z * v je) =
      piT z * (y - ∑ je ∈ S, zr z je.1 ^ je.2 * v je) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; exact dvd_mul_of_dvd_right hd _

theorem InV'_pow_pi {z y : Fl p} (k : ℕ) (h : MemFractionalPowerSpan z y) : MemFractionalPowerSpan z (piT z ^ k * y) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc]; exact InV'_mul_pi ih

theorem split_k {z : Fl p} (hz : IsZeta z) {x : Fl p} (hx : IsFixedByCyclotomicKernel₄ x) (k : ℕ) (hk : piT z ^ k ∣ x) :
    ∃ v v', InV z v ∧ MemFractionalPowerSpan z v' ∧ x = v + v' ∧ piT z ^ k ∣ v ∧ piT z ^ k ∣ v' := by
  obtain ⟨y, rfl⟩ := hk
  have hy : IsFixedByCyclotomicKernel₄ y := fun g hg => by
    refine mul_left_cancel₀ (pow_ne_zero k (pi_ne hz)) ?_
    have := hx g hg
    rwa [map_mul, map_pow, pi_fix hz hg] at this
  obtain ⟨v, v', h1, h2, rfl⟩ := split hz hy
  exact ⟨_, _, InV_pi_pow_mul k h1, InV'_pow_pi k h2, by ring, dvd_mul_right _ _, dvd_mul_right _ _⟩

theorem Fx_of_mem_OE {x : Fl p} (hx : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) : IsFixedByCyclotomicKernel₄ x := fun g hg => hx g (ker_of_chi hg)

end
end ArtinGaloisProofs.AxSenTateTilt
