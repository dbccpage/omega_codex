import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineInclusion
open Ideal PadicHodge
open scoped Nat
noncomputable section
namespace ArtinSoluble.P.LogCris
section
variable {R S : Type} [CommRing R] [CommRing S] (p : ℕ)
def IsLogDivPrimeSq (x L : R) : Prop := ∀ n, (p : R) ^ (2 * n + 3) ∣ x ^ p ^ n - 1 - (p : R) ^ (n + 2) * L
variable {p} {x y L M : R}
theorem IsLogDivPrimeSq.map (f : R →+* S) (h : IsLogDivPrimeSq p x L) : IsLogDivPrimeSq p (f x) (f L) := fun n => by
  simpa using map_dvd f (h n)
theorem IsLogDivPrimeSq.mul (h : IsLogDivPrimeSq p x L) (h' : IsLogDivPrimeSq p y M) : IsLogDivPrimeSq p (x * y) (L + M) := fun n => by
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := h' n
  refine ⟨a + b + p * (L + p ^ (n + 1) * a) * (M + p ^ (n + 1) * b), ?_⟩
  rw [mul_pow, eq_add_of_sub_eq (eq_add_of_sub_eq ha), eq_add_of_sub_eq (eq_add_of_sub_eq hb)]
  ring
theorem IsLogDivPrimeSq.uq (tf : ∀ z : R, p * z = 0 → z = 0) (hs : ∀ z : R, (∀ n, (p : R) ^ n ∣ z) → z = 0)
    (h : IsLogDivPrimeSq p x L) (h' : IsLogDivPrimeSq p x M) : L = M := by
  have c : ∀ (n : ℕ) (z : R), (p : R) ^ n * z = 0 → z = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun z e => ih z (tf _ (by linear_combination e))
  refine sub_eq_zero.1 (hs _ fun n => ?_)
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := h' n
  exact ⟨p * (b - a), sub_eq_zero.1 (c (n + 2) _ (by linear_combination hb - ha))⟩
theorem exL [IsAdicComplete (span {(p : R)}) R] (h : (p : R) ^ 2 ∣ x - 1) :
    ∃ L u, IsLogDivPrimeSq p x L ∧ IsUnit u ∧ (p : R) ^ 2 * L = (x - 1) * u := by
  obtain ⟨z, hz⟩ := h
  have st : ∀ (n : ℕ) (u : R), ∃ u', (p : R) ^ (n + 1) ∣ u' - u ∧ (x ^ p ^ n = 1 + (p : R) ^ (n + 2) * z * u →
      x ^ p ^ (n + 1) = 1 + (p : R) ^ (n + 3) * z * u') := fun n u => by
    obtain ⟨c, hc⟩ := sq_dvd_add_pow_sub_sub ((p : R) ^ (n + 2) * z * u) 1 p
    refine ⟨u + p ^ (n + 1) * (z * u ^ 2 * c), by simp, fun e => ?_⟩
    rw [pow_succ p, pow_mul, e]
    simp only [one_pow] at hc
    linear_combination hc
  choose f f1 f2 using st
  let u : ℕ → R := fun n => Nat.rec 1 f n
  have u1 : ∀ n, x ^ p ^ n = 1 + (p : R) ^ (n + 2) * z * u n := fun n => by
    induction n with
    | zero => simp only [u, Nat.rec_zero, pow_zero, pow_one]; linear_combination hz
    | succ n ih => exact f2 n _ ih
  obtain ⟨v, hv⟩ := prec_dvd (p : R) u fun n => (pow_dvd_pow _ n.le_succ).trans (f1 n _)
  have hv' : ∀ n, (p : R) ^ (n + 1) ∣ v - u n := fun n => by
    simpa using dvd_add (hv (n + 1)) (show _ ∣ u (n + 1) - u n from f1 n (u n))
  refine ⟨z * v, v, fun n => ?_, ?_, by rw [hz]; ring⟩
  · obtain ⟨c, hc⟩ := hv' n
    exact ⟨-(z * c), by rw [u1]; linear_combination -(p : R) ^ (n + 2) * z * hc⟩
  · simpa using unit_one_add (span {(p : R)}) (x := v - 1) (mem_span_singleton.2 (by simpa [u] using hv' 0))
end

variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev iC : Ainf p →+* Acris p := algebraMap _ _
theorem acris_eq_zero_of_prime_mul_eq_zero (z : Acris p) (h : p * z = 0) : z = 0 :=
  isCpl_cc_span_p.nzd (fun x e => Subtype.ext (by
    have hp : IsUnit (p : AinfP p) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := AinfP p) (p : Ainf p)
    exact hp.mul_right_eq_zero.1 (by simpa using congrArg Subtype.val e))) z (by simpa using h)
def IsOneModPFlat (e : Fl p) : Prop := pb p ∣ e - 1
theorem IsOneModPFlat.mul {e e' : Fl p} (h : IsOneModPFlat e) (h' : IsOneModPFlat e') : IsOneModPFlat (e * e') := by
  simpa [IsOneModPFlat, mul_sub] using dvd_add (h'.mul_left e) h
theorem IsOneModPFlat.pow {e : Fl p} (h : IsOneModPFlat e) (n : ℕ) : IsOneModPFlat (e ^ n) := h.trans (sub_one_dvd_pow_sub_one e n)
theorem small_iff_norm_sub_one_le {e : Fl p} : IsOneModPFlat e ↔ nF (e - 1) ≤ ‖(p : ℂ_[p])‖ := by simpa [IsOneModPFlat] using pb_pow_dvd_iff_nF_le 1 (e - 1)
theorem IsOneModPFlat.σ {e : Fl p} (h : IsOneModPFlat e) (g : Γ p) : IsOneModPFlat (σF g e) := by
  rw [small_iff_norm_sub_one_le] at h ⊢
  rwa [← tiltNorm_galois₃ g, map_sub, map_one] at h
theorem small_of_untilt_eq_one {e : Fl p} (h : e.untilt = 1) : IsOneModPFlat e := by
  rw [small_iff_norm_sub_one_le, coeff0_iff', h]; simp
theorem IsOneModPFlat.dvd {e : Fl p} (h : IsOneModPFlat e) : (p : Acris p) ^ 2 ∣ iC p (tm e) ^ p ^ 2 - 1 := by
  obtain ⟨w, hw⟩ := h
  have hp := (Fact.out : p.Prime)
  obtain ⟨γ, hγ⟩ := ex_γ (θ_xi (p := p)) p
  have h1 : (p : Acris p) ∣ iC p (xi p) ^ p := by
    have := congrArg (cc p) hγ
    rw [map_mul, map_natCast, map_pow] at this
    exact this ▸ (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos le_rfl)).mul_right _
  have h2 : (p : Ainf p) ∣ tm e ^ p - 1 - (-xi p * tm w) ^ p := (p_dvd_iff _).2 (by
    rw [map_sub, map_sub, map_pow, map_pow, map_mul, map_neg, c0_xi, coeffZero_teichmuller, coeffZero_teichmuller, map_one, neg_neg, ← hw,
      sub_pow_char, one_pow, sub_self])
  have h3 := map_dvd (iC p) h2
  rw [map_natCast, map_sub, map_sub, map_pow, map_one, map_pow, map_mul, map_neg, mul_pow, neg_pow] at h3
  have h4 := dvd_sub_pow_of_dvd_sub (a := iC p (tm e) ^ p) (b := 1)
    (by simpa using dvd_add h3 ((h1.mul_left ((-1) ^ p)).mul_right (iC p (tm w) ^ p))) 1
  simpa [← pow_mul, sq] using h4
def lam (e : Fl p) : Acris p := Classical.epsilon (IsLogDivPrimeSq p (iC p (tm e) ^ p ^ 2))
theorem IsOneModPFlat.ex {e : Fl p} (h : IsOneModPFlat e) : IsLogDivPrimeSq p (iC p (tm e) ^ p ^ 2) (lam e) :=
  have := acris_isAdicComplete_span_p (p := p); Classical.epsilon_spec ((exL h.dvd).imp fun _ ⟨_, a⟩ => a.1)
theorem IsOneModPFlat.eq {e : Fl p} (h : IsOneModPFlat e) {L} (a : IsLogDivPrimeSq p (iC p (tm e) ^ p ^ 2) L) : lam e = L :=
  h.ex.uq acris_eq_zero_of_prime_mul_eq_zero (fun _ => C_haus) a
theorem lam_mul {e e' : Fl p} (h : IsOneModPFlat e) (h' : IsOneModPFlat e') : lam (e * e') = lam e + lam e' :=
  (h.mul h').eq (by simpa only [tiltTeichmuller_mul, map_mul, mul_pow] using h.ex.mul h'.ex)
theorem lam_pow {e : Fl p} (h : IsOneModPFlat e) (n : ℕ) : lam (e ^ n) = n * lam e := by
  induction n with
  | zero => simpa using lam_mul (h.pow 0) (h.pow 0)
  | succ n ih => rw [pow_succ, lam_mul (h.pow n) h, ih]; push_cast; ring
theorem lam_σ {e : Fl p} (h : IsOneModPFlat e) (g : Γ p) : extA (good_σ g) (lam e) = lam (σF g e) :=
  ((h.σ g).eq (by simpa only [map_pow, ainfExtension_algebraMap_of_good, galois_teichmuller_ainf] using h.ex.map (extA (good_σ g)))).symm
theorem lam_unit {e : Fl p} (h : e.untilt = 1) (h1 : e ≠ 1) : IsUnit (algebraMap _ (Bcris p) (lam e)) := by
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨L, u, a, b, c⟩ := exL (small_of_untilt_eq_one h).dvd
  have m : iC p (tm e) ^ p ^ 2 - 1 ∈ muMon p := ⟨tm (e ^ p ^ 2) - 1, Submonoid.subset_closure
    ⟨_, by rw [map_pow, h, one_pow], fun z => h1 (by rw [← tiltRoot_apply_pow 2 e, z, map_one]), rfl⟩, by simp [tiltTeichmuller_pow]⟩
  have := (IsLocalization.map_units (Bcris p) ⟨_, m⟩).mul (b.map (algebraMap _ (Bcris p)))
  rw [← map_mul, ← c, map_mul] at this
  exact (small_of_untilt_eq_one h).eq a ▸ isUnit_of_mul_isUnit_right this
theorem unit_of {e : Fl p} (h : e.untilt = 1) : IsUnit e := (integerTilt_isUnit_iff_tiltNorm_eq_one e).2 (by simp [nF, h])
theorem lam_eq {ε e : Fl p} (h1 : ε.untilt = 1) (a : ℤ_[p]) (h : ∀ k : ℕ,
    (rt k e).untilt = (rt k ε).untilt ^ (PadicInt.toZModPow k a).val) :
    lam e = iC p (algebraMap _ _ a) * lam ε := by
  refine sub_eq_zero.1 (C_haus fun k => ?_)
  obtain ⟨u, hu⟩ := (unit_of h1).exists_right_inv
  set n := (PadicInt.toZModPow k a).val with hn
  have h2 : (rt k (e * u ^ n)).untilt = 1 := by
    rw [map_mul, map_mul, h, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← mul_pow, hu]; simp
  have h3 : e = ε ^ n * rt k (e * u ^ n) ^ p ^ k := by
    rw [tiltRoot_pow₂, mul_left_comm, ← mul_pow, hu]; simp
  have h4 : a - n ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, mem_span_singleton] at h4
  obtain ⟨c, hc⟩ := h4
  rw [h3, lam_mul ((small_of_untilt_eq_one h1).pow _) ((small_of_untilt_eq_one h2).pow _), lam_pow (small_of_untilt_eq_one h1), lam_pow (small_of_untilt_eq_one h2),
    sub_eq_iff_eq_add'.1 hc]
  exact ⟨lam (rt k (e * u ^ n)) - iC p (algebraMap _ _ c) * lam ε, by
    simp only [map_add, map_mul, map_pow, map_natCast]; push_cast; ring⟩
theorem exists_small_pow {x : Fl p} (hx : nF x = 1) : ∃ M, 0 < M ∧ IsOneModPFlat (x ^ M) := by
  obtain ⟨r, ⟨n, hn, e⟩, hr⟩ := exists_residue_rep_tiltNorm_sub_lt_one x
  have hp := (Fact.out : p.Prime)
  have q1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
  have r0 : r ≠ 0 := fun z => by simp [z, hx] at hr
  have r1 : r ^ (p ^ n - 1) = 1 := mul_right_cancel₀ r0 (by rw [← pow_succ, Nat.sub_add_cancel q1.le, e, one_mul])
  obtain ⟨N, hN⟩ := exists_pb_dvd_pow_of_nF_lt_one hr
  refine ⟨(p ^ n - 1) * p ^ N, Nat.mul_pos (by omega) (pow_pos hp.pos _), hN.trans ?_⟩
  have : x ^ ((p ^ n - 1) * p ^ N) - 1 = (x ^ (p ^ n - 1) - r ^ (p ^ n - 1)) ^ p ^ N := by
    rw [sub_pow_char_pow, r1, one_pow, pow_mul]
  rw [this]
  exact (pow_dvd_pow _ (self_le_prime_pow N)).trans (pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow _ _ _) _)
theorem per {ε x : Fl p} (h1 : ε.untilt = 1) (hx : nF x = 1) : ∃ (M : ℕ) (L : Acris p), 0 < M ∧
    ∀ (g : Γ p) (a : ℤ_[p]), (∀ k, σO g (rt k x).untilt =
      (rt k ε).untilt ^ (PadicInt.toZModPow k a).val * (rt k x).untilt) →
    extA (good_σ g) L = L + M * (iC p (algebraMap _ _ a) * lam ε) := by
  obtain ⟨M, hM, s⟩ := exists_small_pow hx
  obtain ⟨u, hu⟩ := ((integerTilt_isUnit_iff_tiltNorm_eq_one x).2 hx).exists_right_inv
  refine ⟨M, lam (x ^ M), hM, fun g a h => ?_⟩
  have h2 : ∀ k, (rt k (σF g x * u)).untilt = (rt k ε).untilt ^ (PadicInt.toZModPow k a).val := fun k => by
    rw [map_mul, map_mul, rt_galois_comm, untilt_σF, h, mul_assoc, ← map_mul, ← map_mul, hu]; simp
  have h3 : IsOneModPFlat (σF g x * u) := small_of_untilt_eq_one (by simpa [tiltRoot_zero, h1] using h2 0)
  rw [lam_σ s, map_pow, show σF g x = x * (σF g x * u) by rw [mul_left_comm, hu, mul_one], mul_pow,
    lam_mul s (h3.pow M), lam_pow h3, lam_eq h1 a h2]
end ArtinSoluble.P.LogCris
