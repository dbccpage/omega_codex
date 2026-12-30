import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.FundamentalLemma
section
open Ideal PadicHodge PowerSeries
noncomputable section
namespace LocalCoefficients.Gal
variable {R : Type} [CommRing R] {I : Ideal R} {ϖ : R} {q : ℕ}
def ff (ϖ : R) (q : ℕ) (z : R) : R := ϖ * z + z ^ q
def Cpt (ϖ : R) (q : ℕ) (a : ℕ → R) : Prop := ∀ n, ff ϖ q (a (n + 1)) = a n
theorem map_lubinTatePoly {S : Type} [CommRing S] (g : R →+* S) (z) : g (ff ϖ q z) = ff (g ϖ) q (g z) := by simp [ff]
theorem ff_sub_ff_mem_pow_succ (h : ϖ ∈ I) (hq : (q : R) ∈ I) {a b : R} {k : ℕ} (e : a - b ∈ I ^ (k + 1)) :
    ff ϖ q a - ff ϖ q b ∈ I ^ (k + 2) := by
  have e1 : a - b ∈ I := pow_le_self (by omega) e
  have : ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 e1
    simp only [map_sum, map_mul, map_pow, this, ← pow_add]
    rw [Finset.sum_congr rfl (g := fun _ => Ideal.Quotient.mk I b ^ (q - 1)) fun i hi => by
      congr 1; have := Finset.mem_range.1 hi; omega]
    simp [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem.2 hq]
  rw [show ff ϖ q a - ff ϖ q b = (ϖ + ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)) * (a - b) by
    rw [add_mul, (Commute.all a b).geom_sum₂_mul]; simp only [ff]; ring, pow_succ' I (k + 1)]
  exact mul_mem_mul (add_mem h this) e
theorem Cpt.uniq [IsHausdorff I R] (h : ϖ ∈ I) (hq : (q : R) ∈ I) {a b : ℕ → R} (ha : Cpt ϖ q a) (hb : Cpt ϖ q b)
    (e : ∀ n, a n - b n ∈ I) (n) : a n = b n := by
  have : ∀ k n, a n - b n ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => simpa using e
    | succ k ih => exact fun n => ha n ▸ hb n ▸ ff_sub_ff_mem_pow_succ h hq (ih (n + 1))
  exact sub_eq_zero.1 (haus_eq I fun k => pow_le_pow_right k.le_succ (this k n))
theorem ex_cpt [IsAdicComplete I R] (h : ϖ ∈ I) (hq : (q : R) ∈ I) (y : ℕ → R)
    (e : ∀ n, ff ϖ q (y (n + 1)) - y n ∈ I) : ∃ Z, Cpt ϖ q Z ∧ ∀ n, Z n - y n ∈ I := by
  have it : ∀ m {a b : R}, a - b ∈ I → (ff ϖ q)^[m] a - (ff ϖ q)^[m] b ∈ I ^ (m + 1) := fun m a b h' => by
    induction m with
    | zero => simpa using h'
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ff_sub_ff_mem_pow_succ h hq ih
  choose Z hZ using fun n => prec_seq I (fun m => (ff ϖ q)^[m] (y (n + m))) fun m =>
    pow_le_pow_right m.le_succ (it m (e (n + m)))
  refine ⟨Z, fun n => sub_eq_zero.1 (haus_eq I fun k => ?_), fun n => ?_⟩
  · have h1 := ff_sub_ff_mem_pow_succ h hq (hZ (n + 1) (k + 1))
    have h2 := hZ n (k + 2)
    rw [Function.iterate_succ_apply' _ (k + 1), show n + (k + 2) = n + 1 + (k + 1) by omega] at h2
    exact pow_le_pow_right (show k ≤ k + 2 by omega) (by simpa using sub_mem h1 h2)
  · have := hZ n 1
    rw [pow_one, Function.iterate_one] at this
    simpa using add_mem this (e n)
theorem Cpt.nil (h : ϖ ∈ I) {a : ℕ → R} (ha : Cpt ϖ q a) (h0 : a 0 ∈ I) (n) : a n ^ q ^ n ∈ I := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [← Ideal.Quotient.eq_zero_iff_mem] at ih h ⊢
    rw [← ha n, map_pow, map_lubinTatePoly, h, ff, zero_mul, zero_add, ← pow_mul, ← pow_succ'] at ih
    exact ih
theorem lubinTatePoly_mem_pow_succ (h : ϖ ∈ I) (h2 : 2 ≤ q) {z : R} {k} (e : z ∈ I ^ (k + 1)) : ff ϖ q z ∈ I ^ (k + 2) := by
  rw [show ff ϖ q z = (ϖ + z ^ (q - 1)) * z by rw [add_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]; rfl,
    pow_succ' I (k + 1)]
  exact mul_mem_mul (add_mem h (pow_mem_of_mem _ (pow_le_self (by omega) e) _ (by omega))) e
theorem isAdicComplete_of_le_of_pow_le {J : Ideal R} [IsAdicComplete J R] (le : J ≤ I) {N : ℕ} (h : I ^ N ≤ J) : IsAdicComplete I R := by
  have a : ∀ k, I ^ ((N + 1) * k) ≤ J ^ k := fun k => by
    rw [pow_mul]; exact pow_right_mono ((pow_le_pow_right N.le_succ).trans h) k
  refine complete_of I (fun x hx => haus_eq J fun k => a k (hx _)) fun x hx => ?_
  obtain ⟨L, hL⟩ := prec_seq J (fun k => x ((N + 1) * k)) fun k => a k (by
    simpa using neg_mem (hx _ ((N + 1) * (k + 1)) (Nat.mul_le_mul_left _ k.le_succ)))
  refine ⟨L, fun n => ?_⟩
  simpa using sub_mem (hx n ((N + 1) * n) (by nlinarith)) (pow_right_mono le n (hL n))
theorem isAdicComplete_span_of_pow_mem [IsAdicComplete I R] {z : R} {N : ℕ} (h0 : 0 < N) (h : z ^ N ∈ I) : IsAdicComplete (span {z}) R :=
  have := complete_span I h
  z_complete (dvd_pow_self z h0.ne') dvd_rfl
section
variable {O : Type} [CommRing O] (i : O →+* R)
def IsPowerSeriesEvaluation (z : R) (ε : O⟦X⟧ →+* R) : Prop := (∀ r, ε (C r) = i r) ∧ ε X = z
variable {i} {z : R}
theorem IsPowerSeriesEvaluation.poly {ε} (h : IsPowerSeriesEvaluation i z ε) (P : Polynomial O) : ε P = P.eval₂ i z := by
  induction P using Polynomial.induction_on' with
  | add p p' a b => simp [a, b, Polynomial.eval₂_add]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [h.1, h.2]
theorem trunc_dvd (c : O⟦X⟧) (n) : X ^ n ∣ c - ((trunc n c : Polynomial O) : O⟦X⟧) := X_pow_dvd_iff.2 fun m hm => by
  simp [coeff_trunc, hm]
theorem IsPowerSeriesEvaluation.uniq [IsHausdorff (span {z}) R] {ε ε'} (h : IsPowerSeriesEvaluation i z ε) (h' : IsPowerSeriesEvaluation i z ε') (c) : ε c = ε' c :=
  sub_eq_zero.1 (haus_dvd z fun n => by
    have a := map_dvd ε (trunc_dvd c n)
    have b := map_dvd ε' (trunc_dvd c n)
    rw [map_pow, map_sub] at a b
    rw [h.2, h.poly] at a
    rw [h'.2, h'.poly] at b
    simpa using a.sub b)
theorem ex_ev (i : O →+* R) (z : R) [IsAdicComplete (span {z}) R] : ∃ ε, IsPowerSeriesEvaluation i z ε := by
  obtain ⟨G, hG⟩ := ext_ring (Polynomial.coeToPowerSeries.ringHom (R := O)) X (Polynomial.eval₂RingHom i z) z
    (fun s n => ⟨_, trunc_dvd s n⟩) fun n r h => by
      have : Polynomial.X ^ n ∣ r := Polynomial.X_pow_dvd_iff.2 fun m hm => by simpa using X_pow_dvd_iff.1 h m hm
      simpa using map_dvd (Polynomial.eval₂RingHom i z) this
  refine ⟨G, fun r => sub_eq_zero.1 (haus_dvd z fun n => ?_), sub_eq_zero.1 (haus_dvd z fun n => ?_)⟩
  · simpa using hG n (C r) (Polynomial.C r) (by simp)
  · simpa using hG n X Polynomial.X (by simp)
end
theorem limit [IsAdicComplete (span {ϖ}) R] (nz : ∀ x, ϖ * x = 0 → x = 0) (h2 : 2 ≤ q) (Φ : R →+* R) (hϖ : Φ ϖ = ϖ)
    (y₀ : R) (e : Φ (ϖ ^ 2 * y₀) = ff ϖ q (ϖ ^ 2 * y₀)) : ∃ U : Rˣ, Φ (y₀ * U) = ϖ * (y₀ * U) ∧
      ∀ (s : R →+* R) (a h : R), (∀ x, s (Φ x) = Φ (s x)) → s ϖ = ϖ → Φ a = a →
        s (ϖ ^ 2 * y₀) = a * (ϖ ^ 2 * y₀) + (ϖ ^ 2 * y₀) ^ 2 * h → s (y₀ * U) = a * (y₀ * U) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have nz' : ∀ n x y, ϖ ^ n * x = ϖ ^ n * y → x = y := fun n x y => by
    induction n with
    | zero => simp
    | succ n ih => exact fun h => ih (sub_eq_zero.1 (nz _ (by linear_combination h)))
  let u : ℕ → R := fun n => Nat.rec 1 (fun n u => u * (1 + ϖ ^ (n + 1) * (ϖ ^ ((n + 2) * r) * (y₀ * u) ^ (r + 1)))) n
  have us : ∀ n, u (n + 1) = u n * (1 + ϖ ^ (n + 1) * (ϖ ^ ((n + 2) * r) * (y₀ * u n) ^ (r + 1))) := fun _ => rfl
  have f1 : ∀ n, ff ϖ (r + 2) (ϖ ^ (n + 2) * (y₀ * u n)) = ϖ ^ (n + 3) * (y₀ * u (n + 1)) := fun n => by
    rw [us, ff]; ring
  have f2 : ∀ n, Φ (ϖ ^ (n + 2) * (y₀ * u n)) = ϖ ^ (n + 3) * (y₀ * u (n + 1)) := fun n => by
    induction n with
    | zero => rw [← f1]; simpa [u] using e
    | succ n ih => rw [← f1 (n + 1), ← f1 n, map_lubinTatePoly, hϖ, ih, f1 n]
  have f3 : ∀ n, Φ (y₀ * u n) = ϖ * (y₀ * u (n + 1)) := fun n => nz' (n + 2) _ _ (by
    have := f2 n
    rw [map_mul, map_pow, hϖ] at this
    rw [this]; ring)
  obtain ⟨U, hU⟩ := prec_dvd ϖ u fun n => ⟨ϖ * (u n * (ϖ ^ ((n + 2) * r) * (y₀ * u n) ^ (r + 1))), by rw [us]; ring⟩
  have un : IsUnit U := by
    have := unit_one_add (span {ϖ}) (x := U - 1) (mem_span_singleton.2 (by
      have := (hU 1).add (show ϖ ^ 1 ∣ u 1 - 1 from ⟨ϖ ^ (2 * r) * y₀ ^ (r + 1), by rw [show u 1 = _ from us 0, show u 0 = 1 from rfl]; ring⟩)
      simpa using this))
    simpa using this
  have key : ∀ (s : R →+* R) (a : R), s ϖ = ϖ → (∀ n, ϖ ^ n ∣ s (y₀ * u n) - a * (y₀ * u n)) →
      s (y₀ * U) = a * (y₀ * U) := fun s a hs h => sub_eq_zero.1 (haus_dvd ϖ fun n => by
    have h1 := map_dvd s ((hU n).mul_left y₀)
    rw [map_pow, hs] at h1
    convert (h1.add (h n)).sub ((hU n).mul_left (a * y₀)) using 1
    simp only [map_mul, map_sub]; ring)
  refine ⟨un.unit, key Φ ϖ hϖ fun n => ?_, fun s a h c hs ha e' => key s a hs fun n => ?_⟩
  · rw [f3, us]; exact ⟨ϖ ^ 2 * (y₀ * u n * (ϖ ^ ((n + 2) * r) * (y₀ * u n) ^ (r + 1))), by ring⟩
  · have : ∀ n, ∃ h, s (ϖ ^ (n + 2) * (y₀ * u n)) = a * (ϖ ^ (n + 2) * (y₀ * u n)) + (ϖ ^ (n + 2) * (y₀ * u n)) ^ 2 * h :=
      fun n => by
        induction n with
        | zero => exact ⟨h, by simpa [u] using e'⟩
        | succ n ih =>
          obtain ⟨h, ih⟩ := ih
          exact ⟨Φ h, by rw [← f2, c, ih, map_add, map_mul Φ a, ha, map_mul Φ (_ ^ 2), map_pow Φ _ 2]⟩
    obtain ⟨h, e⟩ := this n
    rw [map_mul, map_pow, hs] at e
    exact ⟨ϖ ^ 2 * (y₀ * u n) ^ 2 * h, nz' (n + 2) _ _ (by linear_combination e)⟩
end LocalCoefficients.Gal
end
end
section
open Ideal PadicHodge PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {R : Type} [CommRing R] {I : Ideal R} {q : ℕ}
theorem iterate_ff_sub_mem_pow {ϖ : R} (h : ϖ ∈ I) (hq : (q : R) ∈ I) (m) {a b : R} (h' : a - b ∈ I) :
    (ff ϖ q)^[m] a - (ff ϖ q)^[m] b ∈ I ^ (m + 1) := by
  induction m with
  | zero => simpa using h'
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ff_sub_ff_mem_pow_succ h hq ih
theorem Cpt.it {ϖ : R} {a} (h : Cpt ϖ q a) (m n) : (ff ϖ q)^[m] (a (n + m)) = a n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ← add_assoc, h, ih]
theorem Cpt.map {S : Type} [CommRing S] {ϖ : R} {a} (h : Cpt ϖ q a) (g : R →+* S) : Cpt (g ϖ) q fun n => g (a n) :=
  fun n => by rw [← map_lubinTatePoly, h]
theorem map_iterate_lubinTatePoly {S : Type} [CommRing S] {ϖ : R} (g : R →+* S) (m z) :
    g ((ff ϖ q)^[m] z) = (ff (g ϖ) q)^[m] (g z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_lubinTatePoly, ih]
theorem Cpt.zero {ϖ : R} [IsHausdorff (span {ϖ}) R] (h2 : 2 ≤ q) (hq : ϖ ∣ q) (rd : ∀ r n, ϖ ∣ r ^ n → ϖ ∣ r) {a}
    (h : Cpt ϖ q a) (h0 : ϖ ∣ a 0) (n) : a n = 0 :=
  h.uniq (I := span {ϖ}) (b := fun _ => 0) (mem_span_singleton_self _) (mem_span_singleton.2 hq)
    (fun _ => by simp [ff, show q ≠ 0 by omega]) (fun n => by
      rw [sub_zero, mem_span_singleton]
      exact rd _ _ (mem_span_singleton.1 (h.nil (mem_span_singleton_self _) (mem_span_singleton.2 h0) n))) n
theorem Cpt.frob {ϖ : R} [IsHausdorff I R] (h1 : ϖ ∈ I) (hq : (q : R) ∈ I) {a} (h : Cpt ϖ q a) (Φ : R →+* R)
    (e : Φ ϖ = ϖ) (k : ∀ r, Φ r - r ^ q ∈ I) (n) : Φ (a (n + 1)) = a n :=
  Cpt.uniq h1 hq (a := fun n => Φ (a (n + 1))) (fun n => by beta_reduce; rw [← h (n + 1), map_lubinTatePoly, e]) h (fun n => by
    rw [← h n, ff, add_comm (ϖ * _), ← sub_sub]; exact sub_mem (k _) (mul_mem_right _ _ h1)) n
variable {O F : Type} [CommRing O] [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
structure LubinTateFrobeniusData (i : O →+* R) (θ : R →+* F) (I : Ideal R) (ϖ : O) (q : ℕ) (e : R) : Prop where
  cpl : IsAdicComplete I R
  h1 : i ϖ ∈ I
  hq : (q : R) ∈ I
  h2 : 2 ≤ q
  he : IsIdempotentElem e
  θe : θ e = 1
  le : ∀ r, ‖θ r‖ ≤ 1
  ker : ∀ r, e * r = r → θ r = 0 → r ∈ I
  sm : ∃ ρ < 1, ∀ r ∈ I, ‖θ r‖ ≤ ρ
  surj : ∀ a, ‖a‖ ≤ 1 → ∃ r, θ r = a
variable {i : O →+* R} {θ : R →+* F} {ϖ : O} {e : R} {t : ℕ → F}
theorem lubinTatePoly_idempotent_mul (he : IsIdempotentElem e) (h2 : 2 ≤ q) (a z : R) : ff a q (e * z) = e * ff a q z := by
  rw [ff, ff, mul_pow, he.pow_eq (by omega)]; ring
theorem LubinTateFrobeniusData.lift (S : LubinTateFrobeniusData i θ I ϖ q e) (T : Cpt (θ (i ϖ)) q t) (ht : ∀ n, ‖t n‖ < 1) :
    ∃ Z, Cpt (i ϖ) q Z ∧ ∀ n, e * Z n = Z n ∧ θ (Z n) = t n := by
  have := S.cpl
  choose y hy using fun n => S.surj _ (ht n).le
  have ee : ∀ z, e * (e * z) = e * z := fun z => by rw [← mul_assoc, S.he.eq]
  obtain ⟨Z, h1, h2⟩ := ex_cpt S.h1 S.hq (fun n => e * y n) fun n => S.ker _
    (by rw [lubinTatePoly_idempotent_mul S.he S.h2, mul_sub, ee, ee]) (by simp only [map_sub, map_lubinTatePoly, map_mul, S.θe, hy, one_mul, T n, sub_self])
  refine ⟨Z, h1, fun n => ⟨Cpt.uniq S.h1 S.hq (a := fun n => e * Z n) (fun n => by rw [lubinTatePoly_idempotent_mul S.he S.h2, h1]) h1
    (fun n => by
      have := sub_mem (mul_mem_left _ e (h2 n)) (h2 n)
      rw [mul_sub, ee] at this
      simpa using this) n, ?_⟩⟩
  obtain ⟨ρ, r1, r2⟩ := S.sm
  have r0 : 0 ≤ ρ := by simpa using r2 0 (zero_mem _)
  have pw : ∀ k, ∀ r ∈ I ^ k, ‖θ r‖ ≤ ρ ^ k := fun k => by
    induction k with
    | zero => simpa using S.le
    | succ k ih =>
      intro r hr
      rw [pow_succ] at hr ⊢
      refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) fun a b ha hb => ?_
      · rw [map_mul, norm_mul]; exact mul_le_mul (ih a ha) (r2 b hb) (norm_nonneg _) (pow_nonneg r0 _)
      · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1) fun m => ?_))
  have := pw m _ (pow_le_pow_right m.le_succ (iterate_ff_sub_mem_pow S.h1 S.hq m (h2 (n + m))))
  rwa [h1.it, map_sub, map_iterate_lubinTatePoly, map_mul, S.θe, hy, one_mul, T.it] at this
theorem LubinTateFrobeniusData.gal (S : LubinTateFrobeniusData i θ I ϖ q e) (ht : ∀ n, ‖t n‖ < 1) (t0 : t 0 = 0) {Z} (h1 : Cpt (i ϖ) q Z)
    (h2 : ∀ n, e * Z n = Z n ∧ θ (Z n) = t n) (s : R →+* R) (g : F → F) (s1 : ∀ a, s (i a) = i a) (s2 : s e = e)
    (s3 : ∀ r, θ (s r) = g (θ r)) {a c} (b : ClassFieldsTheory.LT.Br ϖ q a c)
    (k : ∀ n, g (t n) = ClassFieldsTheory.LT.E (ι := θ.comp i) (fun _ => S.le _) (ht n) c) :
    ∃ h, s (Z 0) = i a * Z 0 + Z 0 ^ 2 * h := by
  have := S.cpl
  have z0 := S.ker _ (h2 0).1 ((h2 0).2.trans t0)
  have cp : ∀ n, IsAdicComplete (span {Z n}) R := fun n =>
    isAdicComplete_span_of_pow_mem (pow_pos (by have := S.h2; omega) n) (h1.nil S.h1 z0 n)
  choose ε hε using fun n => @ex_ev _ _ _ _ i (Z n) (cp n)
  have := Cpt.uniq S.h1 S.hq (a := fun n => s (Z n)) (b := fun n => ε n c) (s1 ϖ ▸ h1.map s) (fun n => by
    have := cp n
    beta_reduce
    rw [(hε n).uniq (ε' := (ε (n + 1)).comp (ClassFieldsTheory.LT.sb (ClassFieldsTheory.LT.X_dvd_lubinTateSeries ϖ S.h2))) ⟨fun r => by
      rw [RingHom.comp_apply, ClassFieldsTheory.LT.substHom_C₂, (hε _).1], by
      rw [RingHom.comp_apply, ClassFieldsTheory.LT.substHom_X₂, ← h1 n]; simp [ff, (hε _).1, (hε _).2]⟩, RingHom.comp_apply,
      ClassFieldsTheory.LT.sb_eq_subst, b.2.2]
    simp [ff, (hε _).1]) (fun n => S.ker _ (by
      obtain ⟨d, rfl⟩ := b.dvd
      rw [mul_sub, map_mul, (hε n).2, ← mul_assoc, (h2 n).1, ← s2, ← map_mul, (h2 n).1]) (by
      rw [map_sub, s3, (h2 n).2, k, sub_eq_zero]
      exact (ClassFieldsTheory.LT.E_uniq _ _ (θ.comp (ε n)) (fun _ => S.le _) (fun r => congrArg θ ((hε n).1 r))
        ((congrArg θ (hε n).2).trans (h2 n).2) c).symm)) 0
  obtain ⟨d, hd⟩ := b.dvd2
  refine ⟨ε 0 d, this.trans ?_⟩
  rw [sub_eq_iff_eq_add'.1 hd]; simp [(hε _).1, (hε _).2]
theorem idem_mul (he : IsIdempotentElem e) {x : R} (h : e * x = x) (u : R) :
    (1 - e + e * u) * (1 - e + x) = 1 - e + u * x := by
  linear_combination (1 - u) * he.eq + (u - 1) * h
theorem idem_unit (he : IsIdempotentElem e) {u : R} (h : IsUnit u) : IsUnit (1 - e + e * u) := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  refine .of_mul_eq_one (1 - e + e * v) ?_
  rw [idem_mul he (by rw [← mul_assoc, he.eq]), mul_left_comm, hv]; ring
theorem lubinTatePoly_eq_mul (h2 : 2 ≤ q) (a z : R) : ff a q z = (a + z ^ (q - 1)) * z := by
  rw [add_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]; rfl
theorem frob_z (he : IsIdempotentElem e) (h2 : 2 ≤ q) (Φ : R →+* R) {a z : R} (h : e * z = z) (h1 : Φ e = e)
    (h3 : Φ z = ff a q z) : Φ (1 - e + z) = (1 - e + e * (a + z ^ (q - 1))) * (1 - e + z) := by
  rw [idem_mul he h, map_add, map_sub, map_one, h1, h3, lubinTatePoly_eq_mul h2]
theorem prod_shift (Φ : ℕ → R →+* R) (a : ∀ i j r, Φ (i + j) r = Φ i (Φ j r)) (z : ∀ r, Φ 0 r = r) (f : ℕ) {x A : R}
    (h : Φ f x = A * x) (nz : ∀ y, x * y = 0 → y = 0) :
    Φ 1 (∏ i ∈ Finset.range f, Φ i x) = A * ∏ i ∈ Finset.range f, Φ i x := by
  refine sub_eq_zero.1 (nz _ ?_)
  have := (Finset.prod_range_succ (fun i => Φ i x) f).symm.trans (Finset.prod_range_succ' (fun i => Φ i x) f)
  rw [z, h] at this
  rw [map_prod]
  simp only [← a, add_comm 1]
  linear_combination -this
end LocalCoefficients.Gal
end
end
