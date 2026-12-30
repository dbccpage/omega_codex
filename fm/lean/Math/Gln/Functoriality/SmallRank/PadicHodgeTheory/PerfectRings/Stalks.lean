import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
section

open Ideal Polynomial PadicHodge CategoryTheory AlgebraicGeometry

namespace PerfectRingCohomology.U
noncomputable section
variable {R : Type} [CommRing R] {w : R}
structure Val {R : Type} [CommRing R] (w : R) : Prop where
  nt : Nontrivial R
  nzd : ∀ x, w * x = 0 → x = 0
  tot : ∀ (f g : R) (k : ℕ), g ∣ w ^ k → g ∣ f ∨ f ∣ g
  jac : ∀ y, IsUnit (1 + w * y)
theorem jac_of (h : IsAdicComplete (span {w}) R) (y : R) : IsUnit (1 + w * y) :=
  unit_one_add (span {w}) (mul_mem_right _ _ (mem_span_singleton_self _))
theorem jac_map {S : Type} [CommRing S] (π : R →+* S) (s : Function.Surjective π)
    (h : ∀ y, IsUnit (1 + w * y)) (y : S) : IsUnit (1 + π w * y) := by
  obtain ⟨y, rfl⟩ := s y
  simpa using (h y).map π
theorem IdempotentUltrafilter.dvd' (u : IdempotentUltrafilter R) {g x : R} (h : u.π g ∣ u.π x) : ∃ g', u.π g' = u.π g ∧ g' ∣ x := by
  obtain ⟨e, he, c, hc⟩ := u.dvd h
  have := (u.idem e he).eq
  exact ⟨e * g + (1 - e), by simp [u.π_one he], e * c + (1 - e) * x, by
    linear_combination e * hc + (c + g * x - 2 * x - g * c) * this⟩
theorem IdempotentUltrafilter.val (u : IdempotentUltrafilter R) (td : IsTotallyDisconnectedPair w) (j : ∀ y, IsUnit (1 + w * y)) : Val (u.π w) where
  nt := inferInstance
  nzd := u.nzd td.1
  jac := jac_map _ Ideal.Quotient.mk_surjective j
  tot f g k h := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    obtain ⟨g', e', h⟩ := u.dvd' (x := w ^ k) (by simpa using h)
    obtain ⟨e, he, a, b⟩ := td.2 f g' k h
    have a' := map_dvd u.π a
    have b' := map_dvd u.π b
    rw [← e']
    rcases u.π_idem he with h | h
    · exact .inl (by simpa [h] using a')
    · exact .inr (by simpa [h] using b')
namespace Val
variable (v : Val w)
include v
theorem nu : ¬ IsUnit w := fun h => by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have := v.jac (-y)
  have := v.nt
  rw [mul_neg, hy, add_neg_cancel] at *
  exact not_isUnit_zero ‹_›
theorem nz {g : R} {k : ℕ} (h : g ∣ w ^ k) : g ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := h
  have : w ^ k ∈ nonZeroDivisors R := pow_mem (mem_nonZeroDivisors_iff_left.2 v.nzd) k
  exact (mul_mem_nonZeroDivisors.1 (hc ▸ this)).1
theorem not_dvd (k : ℕ) : ¬ w ^ (k + 1) ∣ w ^ k := fun ⟨c, hc⟩ =>
  v.nu (isUnit_of_dvd_one ⟨c, (mul_cancel_left_mem_nonZeroDivisors (v.nz (dvd_refl (w ^ k)))).1
    (by linear_combination hc)⟩)
theorem loc : IsLocalRing R := by
  have := v.nt
  refine .of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases v.tot x w 1 (by simp) with ⟨c, rfl⟩ | h
  · exact .inr (by simpa [sub_eq_add_neg] using v.jac (-c))
  rcases v.tot (1 - x) x 1 (by simpa using h) with h | h
  · exact .inl (isUnit_of_dvd_one (by simpa using dvd_add h (dvd_refl x)))
  · exact .inr (isUnit_of_dvd_one (by simpa using dvd_add h (dvd_refl (1 - x))))
theorem sol {ι : Type} [Fintype ι] (z : ι → R) (N : ℕ) (h : ∀ i j, i ≠ j → z i - z j ∣ w ^ N)
    (x : R) (hx : ∏ i, (x - z i) = 0) : ∃ i, x = z i := by
  classical
  have := v.nt
  by_cases a : ∀ i, x - z i ∣ w ^ (N + 1)
  · exact (zero_notMem_nonZeroDivisors (hx ▸ prod_mem fun i _ => v.nz (a i))).elim
  obtain ⟨i, hi⟩ := not_forall.1 a
  obtain ⟨b, hb⟩ := (v.tot (x - z i) _ _ (dvd_refl _)).resolve_right hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hx
  refine ⟨i, sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff (Submonoid.prod_mem _ fun j hj => ?_)).1 hx)⟩
  obtain ⟨c, hc⟩ := h i j (Finset.ne_of_mem_erase hj).symm
  rw [show x - z j = (z i - z j) * (1 + w * (c * b)) by linear_combination hb + w * b * hc]
  exact mul_mem (v.nz ⟨c, hc⟩) (v.jac _).mem_nonZeroDivisors
end Val
theorem isExchangeRing_of_isLocalRing_stalks (h : ∀ u : IdempotentUltrafilter R, IsLocalRing u.S) : IsExchangeRing R := fun x => by
  obtain ⟨e, o, a⟩ := orth' (fun i : Fin 2 => span {![x, 1 - x] i}) fun q => by
    have := h (.pr q)
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self ((IdempotentUltrafilter.pr q).π x) with h | h
    · obtain ⟨e, he, b⟩ := (IdempotentUltrafilter.pr q).dvd (x := x) (y := 1) h.dvd
      exact ⟨e, he, 0, mem_span_singleton.2 (by simpa using b)⟩
    · obtain ⟨e, he, b⟩ := (IdempotentUltrafilter.pr q).dvd (x := 1 - x) (y := 1) (IsUnit.dvd (by simpa using h))
      exact ⟨e, he, 1, mem_span_singleton.2 (by simpa using b)⟩
  have s := o.complete
  rw [Fin.sum_univ_two] at s
  exact ⟨e 0, o.idem 0, mem_span_singleton.1 (a 0), by
    rw [show 1 - e 0 = e 1 by linear_combination -s]; exact mem_span_singleton.1 (a 1)⟩
theorem idem_eq (j : ∀ y, IsUnit (1 + w * y)) {e e' : R} (h : IsIdempotentElem e)
    (h' : IsIdempotentElem e') (d : w ∣ e - e') : e = e' := by
  obtain ⟨c, hc⟩ := d
  refine sub_eq_zero.1 ((j (-(c * (e - e')))).mul_right_eq_zero.1 ?_)
  linear_combination (e - e') ^ 2 * hc - (e - 3 * e' + 1) * h.eq - (3 * e - e' - 1) * h'.eq
theorem idem_lift (h : IsAdicComplete (span {w}) R) (a : R) (ha : w ∣ a * a - a) :
    ∃ e, IsIdempotentElem e ∧ w ∣ e - a := by
  obtain ⟨e, h1, h2⟩ := HenselianRing.is_henselian (I := span {w}) (X ^ 2 - X : R[X])
    (by monicity!) a (mem_span_singleton.2 (by simpa [sq] using ha)) (by
      obtain ⟨c, hc⟩ := ha
      have : IsUnit ((2 * a - 1) * (2 * a - 1)) := by
        rw [show (2 * a - 1) * (2 * a - 1) = 1 + w * (4 * c) by linear_combination 4 * hc]
        exact jac_of h _
      refine IsUnit.map _ ?_
      convert isUnit_of_mul_isUnit_left this using 1
      simp; norm_num)
  exact ⟨e, (by simpa [sq, sub_eq_zero] using h1 : e * e = e), mem_span_singleton.1 h2⟩

section
variable (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away w S]
theorem exch_of_TD_of_isUnit_one_add_mul (td : IsTotallyDisconnectedPair w) (j : ∀ y, IsUnit (1 + w * y)) : IsExchangeRing S := fun x => by
  obtain ⟨k, f, hf⟩ := IsLocalization.Away.surj w x
  obtain ⟨e, he, ⟨h, a⟩, ⟨c, b⟩⟩ := td.2 f _ (k + 1) (dvd_refl _)
  have u := IsLocalization.Away.algebraMap_isUnit (S := S) w
  have a' := congrArg (algebraMap R S) a
  have b' := congrArg (algebraMap R S) b
  have e' := (he.map (algebraMap R S)).eq
  simp only [map_mul, map_pow, map_sub, map_one, ← hf] at a' b'
  refine ⟨1 - algebraMap R S e, (he.map _).one_sub, ?_, ?_⟩
  · exact ((u.pow (k + 1)).dvd_mul_right).1 ⟨_, by rw [b', mul_assoc]⟩
  · have a2 : algebraMap R S e * x = algebraMap R S w * algebraMap R S h :=
      (u.pow k).mul_right_cancel (by linear_combination a')
    have := (j (-h)).map (algebraMap R S)
    simp only [map_add, map_mul, map_neg, map_one] at this
    refine this.dvd_mul_right.1 ⟨algebraMap R S e, ?_⟩
    linear_combination algebraMap R S e * a2 - x * e'
include w in
theorem AIC_of_AIC_base (h : IsAbsolutelyIntegrallyClosed₂ R) : IsAbsolutelyIntegrallyClosed₂ S := fun P hP hd => by
  have : Nontrivial S := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    rw [Subsingleton.elim P 0] at hd; simp at hd
  let s := IsLocalization.commonDenom (Submonoid.powers w) P.support P.coeff
  obtain ⟨Q, e, d, hQ⟩ := lifts_and_natDegree_eq_and_monic
    (IsLocalization.scaleRoots_commonDenom_mem_lifts (Submonoid.powers w) P ⟨1, by simp [hP]⟩)
    ((monic_scaleRoots_iff _).2 hP)
  rw [natDegree_scaleRoots] at d
  obtain ⟨y, hy⟩ := h Q hQ (d ▸ hd)
  have u := IsLocalization.map_units S s
  obtain ⟨r, hr⟩ := u.dvd (a := algebraMap R S y)
  have := hy.map (f := algebraMap R S)
  rw [e, hr, IsRoot, scaleRoots_eval_mul] at this
  exact ⟨r, (u.pow _).mul_right_eq_zero.1 this⟩
theorem inj_loc (td : IsTotallyDisconnectedPair w) : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (M := Submonoid.powers w)
    (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_left.2 td.1))
theorem isIntegrallyClosedIn_of_isUnit_one_add_mul (td : IsTotallyDisconnectedPair w) (j : ∀ y, IsUnit (1 + w * y)) : IsIntegrallyClosedIn R S := by
  refine isIntegrallyClosedIn_iff.2 ⟨inj_loc S td, fun {x} ⟨P, hP, hx⟩ => ?_⟩
  obtain ⟨k, f, hf⟩ := IsLocalization.Away.surj w x
  have u := IsLocalization.Away.algebraMap_isUnit (S := S) w
  have e : ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * f ^ i * (w ^ k) ^ (P.natDegree - i) = 0 := by
    apply inj_loc S td
    rw [eval₂_eq_sum_range] at hx
    rw [map_zero, ← mul_zero ((algebraMap R S w ^ k) ^ P.natDegree), ← hx, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    simp only [map_mul, map_pow, ← hf, hm, Nat.add_sub_cancel_left]; ring
  obtain ⟨y, rfl⟩ : w ^ k ∣ f := dvd_loc fun v => by
    have V := v.val td j
    rw [map_pow]
    rcases V.tot (v.π f) _ k (dvd_refl _) with h | ⟨c, hc⟩
    · exact h
    have e' : v.π f ^ P.natDegree * ∑ i ∈ Finset.range (P.natDegree + 1),
        v.π (P.coeff i) * c ^ (P.natDegree - i) = 0 := by
      rw [← map_zero v.π, ← e, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      simp only [map_mul, map_pow, hc, hm, Nat.add_sub_cancel_left]; ring
    rw [mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem (V.nz ⟨c, hc⟩) _), Finset.sum_range_succ,
      hP.coeff_natDegree] at e'
    have : c ∣ 1 := by
      rw [show (1 : v.S) = -∑ i ∈ Finset.range P.natDegree, v.π (P.coeff i) * c ^ (P.natDegree - i) by
        simp only [map_one, Nat.sub_self, pow_zero, mul_one] at e'; linear_combination e', dvd_neg]
      exact Finset.dvd_sum fun i hi => (dvd_pow_self _ (by
        have := Finset.mem_range.1 hi; omega)).mul_left _
    rw [hc]; exact (isUnit_of_dvd_one this).mul_right_dvd.2 dvd_rfl
  exact ⟨y, (u.pow k).mul_right_cancel (by rw [hf, map_mul, map_pow, mul_comm])⟩
end
theorem cov (td : IsTotallyDisconnectedPair w) (j : ∀ y, IsUnit (1 + w * y)) (ι : Type)
    (V : ι → TopologicalSpace.Opens (PrimeSpectrum R))
    (h : ∀ q : PrimeSpectrum R, w ∈ q.asIdeal → ∃ i, q ∈ V i) :
    ∃ (n : ℕ) (e : Fin n → R) (k : Fin n → ι), CompleteOrthogonalIdempotents e ∧
      ∀ j, PrimeSpectrum.basicOpen (e j) ≤ V (k j) := by
  refine orth (fun i e => PrimeSpectrum.basicOpen e ≤ V i)
    (fun i e e' _ a => (PrimeSpectrum.basicOpen_mul_le_right _ _).trans a) fun q => ?_
  have v := (IdempotentUltrafilter.pr q).val td j
  have := v.loc
  obtain ⟨i, hi⟩ := h (PrimeSpectrum.comap (IdempotentUltrafilter.pr q).π (IsLocalRing.closedPoint _)) v.nu
  obtain ⟨_, ⟨f, rfl⟩, a, b⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1
    PrimeSpectrum.isBasis_basic_opens) hi
  have a' : IsUnit ((IdempotentUltrafilter.pr q).π f) := not_not.1 a
  obtain ⟨e, he, c, hc⟩ := (IdempotentUltrafilter.pr q).dvd (y := 1) a'.dvd
  rw [mul_one] at hc
  exact ⟨e, he, i, hc ▸ (PrimeSpectrum.basicOpen_mul_le_left _ _).trans b⟩
end
end PerfectRingCohomology.U
namespace PerfectRingCohomology
open U
theorem gen {R : Type} [CommRing R] {w : R} (h : IsAdicTotallyDisconnectedClosed w) : T.Gen w :=
  have j := jac_of h.cpl
  { exch := isExchangeRing_of_isLocalRing_stalks fun u => (u.val h.td j).loc
    idem_mod := fun S _ π s k e he => by
      obtain ⟨a, rfl⟩ := s e
      obtain ⟨ε, h1, h2⟩ := idem_lift h.cpl a (mem_span_singleton.1 (k (by
        rw [RingHom.mem_ker, map_sub, map_mul, he.eq, sub_self])))
      have e : π ε = π a := idem_eq (jac_map π s j) (h1.map π) he (by simpa using map_dvd π h2)
      exact ⟨ε, ⟨h1, e⟩, fun y hy => idem_eq j hy.1 h1 (mem_span_singleton.1 (k (by
        rw [RingHom.mem_ker, map_sub, e, hy.2, sub_self])))⟩
    loc := fun S _ _ _ => ⟨exch_of_TD_of_isUnit_one_add_mul S h.td j, AIC_of_AIC_base (w := w) S h.aic, isIntegrallyClosedIn_of_isUnit_one_add_mul S h.td j, fun e he => by
      obtain ⟨ε, rfl⟩ := (isIntegrallyClosedIn_iff.1 (isIntegrallyClosedIn_of_isUnit_one_add_mul S h.td j)).2 (x := e)
        ⟨X ^ 2 - X, by monicity!, by simp [sq, he.eq]⟩
      exact ⟨ε, ⟨inj_loc S h.td (by rw [map_mul, he.eq]), rfl⟩, fun y hy => inj_loc S h.td hy.2⟩⟩
    cov := cov h.td j
    cov' := fun X x ι U hU => by
      obtain ⟨n, e, k, o, a⟩ := cov h.td j ι (fun i => x ⁻¹ᵁ U i) hU
      refine ⟨n, e, k, o, fun i S g hg => ⟨IsOpenImmersion.lift (U (k i)).ι (Spec.map g ≫ x) ?_,
        IsOpenImmersion.lift_fac _ _ _⟩⟩
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact a i (fun hq => q.2.ne_top (eq_top_of_isUnit_mem _ hq hg) :
        PrimeSpectrum.comap g.hom q ∈ PrimeSpectrum.basicOpen (e i))
    sol := fun ι _ z N hz x hx => by
      obtain ⟨e, o, a⟩ := orth' (fun i => LinearMap.ker (LinearMap.toSpanSingleton R R (x - z i)))
        fun q => by
          obtain ⟨i, hi⟩ := ((IdempotentUltrafilter.pr q).val h.td j).sol (fun i => (IdempotentUltrafilter.pr q).π (z i)) N
            (fun i j ne => by simpa using map_dvd (IdempotentUltrafilter.pr q).π (hz i j ne)) ((IdempotentUltrafilter.pr q).π x)
            (by simpa [map_prod] using congrArg (IdempotentUltrafilter.pr q).π hx)
          obtain ⟨e, he, b⟩ := (IdempotentUltrafilter.pr q).eq_iff.1 hi
          exact ⟨e, he, i, by simp [mul_sub, b]⟩
      refine ⟨e, o, ?_⟩
      rw [← one_mul x, ← o.complete, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simpa [mul_sub, sub_eq_zero] using a i }
end PerfectRingCohomology
end
section

open Ideal PadicHodge CategoryTheory WittVector

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
namespace Pf
variable (B : Pf p)
theorem cases : Subsingleton (WittVector p B.T) ∨ ∃ _ : CharP B.T p, PerfectRing B.T p := by
  rcases subsingleton_or_nontrivial B.T with h | h
  · exact .inl ⟨fun _ _ => WittVector.ext fun _ => Subsingleton.elim _ _⟩
  · exact .inr ⟨(CharP.charP_iff_prime_eq_zero hp.out).2 B.p_zero, ⟨B.perf⟩⟩
abbrev tm : B.T →* WittVector p B.T := teichmuller p
theorem constantCoeff_teichmuller₃ (x : B.T) : B.c0 (B.tm x) = x := teichmuller_coeff_zero p x
theorem wittVector_eq_zero_of_p_mul_eq_zero₂ (x : WittVector p B.T) (h : p * x = 0) : x = 0 := by
  rcases B.cases with _ | ⟨_, _⟩
  exacts [Subsingleton.elim _ _, eq_zero_of_p_mul_eq_zero x ((mul_comm x _).trans h)]
theorem W_dvd (x : WittVector p B.T) : (p : WittVector p B.T) ∣ x ↔ B.c0 x = 0 := by
  rcases B.cases with _ | ⟨_, _⟩
  · rw [Subsingleton.elim x 0, map_zero]; exact ⟨fun _ => rfl, fun _ => dvd_zero _⟩
  · rw [← mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker]
instance WittVector_isAdicComplete : IsAdicComplete (span {(p : WittVector p B.T)}) (WittVector p B.T) := by
  rcases B.cases with _ | ⟨_, _⟩ <;> infer_instance
theorem W_split (x : WittVector p B.T) : ∃ y, x = B.tm (B.c0 x) + p * y := by
  obtain ⟨y, h⟩ := (B.W_dvd (x - B.tm (B.c0 x))).2 (by rw [map_sub, constantCoeff_teichmuller₃, sub_self])
  exact ⟨y, by linear_combination h⟩
theorem W_ext {S : Type} [CommRing S] (hS : ∀ x : S, (∀ n, (p : S) ^ n ∣ x) → x = 0)
    (f g : WittVector p B.T →+* S) (h : ∀ x, f (B.tm x) = g (B.tm x)) : f = g := by
  have : ∀ n x, (p : S) ^ n ∣ f x - g x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := B.W_split x
      obtain ⟨c, hc⟩ := ih y
      refine ⟨c, ?_⟩
      rw [hy, map_add, map_add, h, map_mul, map_mul, map_natCast, map_natCast]
      linear_combination p * hc
  exact RingHom.ext fun x => sub_eq_zero.1 (hS _ fun n => this n x)
theorem prime_dvd_teichmuller_add_sub (a b : B.T) : (p : WittVector p B.T) ∣ B.tm (a + b) - (B.tm a + B.tm b) :=
  (B.W_dvd _).2 (by simp only [map_sub, map_add, constantCoeff_teichmuller₃, sub_self])
theorem teichmuller_one_sub_idempotent {e : B.T} (h : IsIdempotentElem e) : B.tm (1 - e) = 1 - B.tm e :=
  U.idem_eq (U.jac_of B.WittVector_isAdicComplete) (h.one_sub.map _) (h.map _).one_sub
    ((B.W_dvd _).2 (by simp only [map_sub, map_one, constantCoeff_teichmuller₃, sub_self]))
theorem xi_eq : WittVector.map B.s (xi p) = p - B.tm B.t := by
  rw [xi, map_sub, map_natCast, map_teichmuller]
theorem frob_apply (x : B.T) : B.frob x = x ^ p := rfl
theorem frobenius_teichmuller₅ (x : B.T) : B.Φ (B.tm x) = B.tm (x ^ p) := map_teichmuller _ _ _
theorem c0_Φ (x) : B.c0 (B.Φ x) = B.c0 x ^ p := rfl
theorem iterateRoot_zero (x : B.T) : B.rt 0 x = x := rfl
theorem iterateRoot_succ_pow (n : ℕ) (x : B.T) : B.rt (n + 1) x ^ p = B.rt n x := by
  rw [rt, pow_succ']; exact B.frob.apply_symm_apply _
theorem iterateRoot_add_pow (n m : ℕ) (x : B.T) : B.rt (n + m) x ^ p ^ m = B.rt n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, iterateRoot_succ_pow, ih]
theorem iterateRoot_pow_self (n : ℕ) (x : B.T) : B.rt n x ^ p ^ n = x := by
  simpa [iterateRoot_zero] using B.iterateRoot_add_pow 0 n x
theorem iterateRoot_of_pow (n : ℕ) (x : B.T) : B.rt n (x ^ p ^ n) = x := by
  induction n generalizing x with
  | zero => simp [iterateRoot_zero]
  | succ n ih => exact B.perf.1 (by simp only [iterateRoot_succ_pow]; rw [pow_succ', pow_mul, ih])
theorem map_iterateRoot {C : Pf p} (f : B.T →+* C.T) (n : ℕ) (x : B.T) : f (B.rt n x) = C.rt n (f x) := by
  rw [← C.iterateRoot_of_pow n (f _), ← map_pow, iterateRoot_pow_self]
theorem sub_pow (n : ℕ) (x y : B.T) : (x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n := by
  rw [← B.iterateRoot_pow_self n (_ - _ ^ _), map_sub, iterateRoot_of_pow, iterateRoot_of_pow]
theorem mem_ideal_iff_generator_dvd {x : B.T} : x ∈ B.tI ↔ B.t ∣ x := by rw [B.htI, mem_span_singleton]
variable {B}
theorem IsCompleteTotallyDisconnectedAIC.tz (h : B.IsCompleteTotallyDisconnectedAIC) : IsAdicTotallyDisconnectedClosed B.t := ⟨B.htI ▸ h.cpl, h.td, h.aic⟩
theorem eq_of_dvd_iterateRoot_sub (h : IsAdicComplete (span {B.t}) B.T) {a b : B.T}
    (e : ∀ n, B.t ∣ B.rt n a - B.rt n b) : a = b :=
  sub_eq_zero.1 (haus_dvd B.t fun n => (pow_dvd_pow _ (self_le_prime_pow (p := p) n)).trans (by
    have := pow_dvd_pow_of_dvd (e n) (p ^ n)
    rwa [← map_sub, iterateRoot_pow_self] at this))
theorem exists_dvd_iterateRoot_sub_of_compatible (h : IsAdicComplete (span {B.t}) B.T) (v : ℕ → B.T)
    (hv : ∀ n, B.t ∣ v (n + 1) ^ p - v n) : ∃ τ, ∀ n, B.t ∣ B.rt n τ - v n := by
  have a : ∀ n, B.t ^ p ^ n ∣ v (n + 1) ^ p ^ (n + 1) - v n ^ p ^ n := fun n => by
    rw [pow_succ', pow_mul, ← sub_pow]; exact pow_dvd_pow_of_dvd (hv n) _
  obtain ⟨L, hL⟩ := prec_dvd B.t (fun n => v n ^ p ^ n) fun n =>
    (pow_dvd_pow _ (self_le_prime_pow (p := p) n)).trans (a n)
  refine ⟨L, fun n => ?_⟩
  have b : ∀ m, n ≤ m → B.t ^ p ^ n ∣ v m ^ p ^ m - v n ^ p ^ n := fun m hm => by
    induction hm with
    | refl => simp
    | step hm ih =>
      have := dvd_add ((pow_dvd_pow _ (Nat.pow_le_pow_right hp.out.pos hm)).trans (a _)) ih
      rwa [sub_add_sub_cancel] at this
  have := map_dvd (B.rt n) (dvd_add (hL (p ^ n)) (b _ (self_le_prime_pow (p := p) n)))
  rwa [sub_add_sub_cancel, map_sub, iterateRoot_of_pow, iterateRoot_of_pow] at this
end Pf

theorem untilt : T.Untilt p := fun B h =>
  ⟨{ toPf := B, tp := h, A := WittVector p B.T ⧸ span {WittVector.map B.s (xi p)}
     θ := Ideal.Quotient.mk _, surj := Ideal.Quotient.mk_surjective, ker := mk_ker
     o := (θ p).liftOfSurjective θ_surj ⟨(Ideal.Quotient.mk _).comp (WittVector.map B.s), by
       rw [ker_θ, span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
         Ideal.Quotient.eq_zero_iff_mem]
       exact mem_span_singleton_self _⟩
     ho := RingHom.liftOfSurjective_comp _ _ _ }, rfl⟩

namespace PerfectTestObject
variable (c : PerfectTestObject p)
theorem sh_def (x : c.T) : c.sh x = c.θ (c.tm x) := rfl
theorem θ_zero {x} : c.θ x = 0 ↔ (p - c.tm c.t) ∣ x := by
  rw [← RingHom.mem_ker, c.ker, mem_span_singleton, Pf.xi_eq]
theorem sh_t : c.sh c.t = p := by
  have := c.θ_zero.2 dvd_rfl
  rw [map_sub, map_natCast, sub_eq_zero] at this; exact this.symm
theorem sh_zero : c.sh 0 = 0 := by rw [sh_def, teichmuller_zero, map_zero]
theorem sh_one_sub (e : c.T) (h : IsIdempotentElem e) : c.sh (1 - e) = 1 - c.sh e := by
  rw [sh_def, c.teichmuller_one_sub_idempotent h, map_sub, map_one, sh_def]
theorem p_dvd {x} : (p : c.A) ∣ c.θ x ↔ c.t ∣ c.c0 x := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨y, rfl⟩ := c.surj y
    have := map_dvd c.c0 ((c.θ_zero (x := x - p * y)).1 (by simp [h]))
    simpa only [map_sub, map_mul, map_natCast, c.p_zero, c.constantCoeff_teichmuller₃, zero_mul, sub_zero, zero_sub,
      neg_dvd] using this
  · rintro ⟨a, h⟩
    obtain ⟨y, hy⟩ := c.W_split x
    rw [hy, h, map_add, map_mul, map_mul, map_mul, ← sh_def, sh_t, map_natCast]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
theorem p_dvd_sh {a b} : (p : c.A) ∣ c.sh a - c.sh b ↔ c.t ∣ a - b := by
  rw [sh_def, sh_def, ← map_sub, p_dvd, map_sub, c.constantCoeff_teichmuller₃, c.constantCoeff_teichmuller₃]
theorem split (x : c.A) : ∃ a y, x = c.sh a + p * y := by
  obtain ⟨x, rfl⟩ := c.surj x
  obtain ⟨y, hy⟩ := c.W_split x
  exact ⟨c.c0 x, c.θ y, by rw [sh_def, ← map_natCast c.θ, ← map_mul, ← map_add, ← hy]⟩
theorem nzd (x : c.A) (h : p * x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := c.surj x
  obtain ⟨y, hy⟩ := (c.θ_zero (x := p * x)).1 (by simpa using h)
  obtain ⟨z, rfl⟩ := (c.W_dvd y).2 (c.tp.td.1 _ (by
    have := congrArg c.c0 hy
    simp only [map_sub, map_mul, map_natCast, c.p_zero, c.constantCoeff_teichmuller₃] at this
    linear_combination this))
  exact c.θ_zero.2 ⟨z, sub_eq_zero.1 (c.wittVector_eq_zero_of_p_mul_eq_zero₂ _ (by linear_combination hy))⟩
theorem haus (x : c.A) (h : ∀ n, (p : c.A) ^ n ∣ x) : x = 0 := by
  obtain ⟨x, rfl⟩ := c.surj x
  refine c.θ_zero.2 (dvd_of_iter (p : WittVector p c.T) _ (fun x => ∀ n, (p : c.A) ^ n ∣ c.θ x)
    (fun a ha => ?_) x h)
  obtain ⟨y, hy⟩ := ha 1
  obtain ⟨y, rfl⟩ := c.surj y
  obtain ⟨b, hb⟩ := (c.θ_zero (x := a - p * y)).1 (by simp [hy])
  refine ⟨b, y, fun n => ?_, by linear_combination hb⟩
  obtain ⟨z, hz⟩ := ha (n + 1)
  exact ⟨z, sub_eq_zero.1 (c.nzd _ (by linear_combination hz - hy))⟩
instance cpl : IsAdicComplete (span {(p : c.A)}) c.A := by
  refine complete_of _ (fun x h => c.haus x (by simpa [span_singleton_pow, mem_span_singleton] using h))
    fun x h => ?_
  simp only [span_singleton_pow, mem_span_singleton] at h ⊢
  choose y hy using fun n => (h n (n + 1) n.le_succ)
  choose y' hy' using fun n => c.surj (y n)
  obtain ⟨L, hL⟩ := prec_dvd (p : WittVector p c.T) (fun n => ∑ i ∈ Finset.range n, p ^ i * y' i)
    fun n => by rw [Finset.sum_range_succ, add_sub_cancel_left]; exact dvd_mul_right _ _
  refine ⟨x 0 - c.θ L, fun n => ?_⟩
  have : c.θ (∑ i ∈ Finset.range n, p ^ i * y' i) = x 0 - x n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, map_add, ih, map_mul, hy', map_pow, map_natCast, ← hy]; ring
  have e := map_dvd c.θ (hL n)
  rw [map_sub, this, map_pow, map_natCast] at e
  convert e using 1; ring
theorem eq_of_sh {a b : c.T} (h : ∀ n, (p : c.A) ∣ c.sh (c.rt n a) - c.sh (c.rt n b)) : a = b :=
  Pf.eq_of_dvd_iterateRoot_sub c.tp.tz.cpl fun n => c.p_dvd_sh.1 (h n)
theorem seq (u : ℕ → c.A) (hu : ∀ n, u (n + 1) ^ p = u n) : ∃! τ, ∀ n, c.sh (c.rt n τ) = u n := by
  choose v y h using fun n => c.split (u n)
  have a : ∀ n, (p : c.A) ∣ c.sh (v n) - u n := fun n => ⟨-y n, by rw [h n]; ring⟩
  obtain ⟨τ, hτ⟩ := Pf.exists_dvd_iterateRoot_sub_of_compatible c.tp.tz.cpl v fun n => c.p_dvd_sh.1 (by
    have := dvd_sub ((a (n + 1)).trans (sub_dvd_pow_sub_pow _ _ p)) (a n)
    rw [hu, sub_sub_sub_cancel_right] at this
    rwa [map_pow])
  have b : ∀ n m, u (n + m) ^ p ^ m = u n := fun n m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, hu, ih]
  refine ⟨τ, fun n => sub_eq_zero.1 (c.haus _ fun m => ?_), fun τ' h' => ?_⟩
  · have := dvd_sub_pow_of_dvd_sub
      (sub_add_sub_cancel _ _ (u _) ▸ dvd_add (c.p_dvd_sh.2 (hτ (n + m))) (a _)) m
    rw [b, ← map_pow, c.iterateRoot_add_pow] at this
    exact (pow_dvd_pow _ m.le_succ).trans this
  · exact c.eq_of_sh fun n => by
      have := dvd_add (c.p_dvd_sh.2 (hτ n)) (a n)
      rwa [sub_add_sub_cancel, ← h', dvd_sub_comm] at this
theorem adj (B : Pf p) (g : WittVector p B.T →+* c.A) :
    ∃! f : B.T →+* c.T, c.θ.comp (WittVector.map f) = g := by
  choose f hf uq using fun x => c.seq (fun n => g (B.tm (B.rt n x)))
    fun n => by rw [← map_pow, ← map_pow, B.iterateRoot_succ_pow]
  let F : B.T →+* c.T := RingHom.mk' ⟨⟨f, (uq _ _ fun n => by simp).symm⟩,
      fun x y => (uq _ _ fun n => by simp [hf]).symm⟩ fun x y => c.eq_of_sh fun n => by
    have a := map_dvd g (B.prime_dvd_teichmuller_add_sub (B.rt n x) (B.rt n y))
    have b := map_dvd c.θ (c.prime_dvd_teichmuller_add_sub (c.rt n (f x)) (c.rt n (f y)))
    simp only [map_natCast, map_sub, map_add, ← sh_def, hf] at a b
    simpa [hf] using dvd_sub a b
  refine ⟨F, B.W_ext c.haus _ _ fun x => ?_, fun f' h => RingHom.ext fun x => uq x _ fun n => ?_⟩
  · rw [RingHom.comp_apply, map_teichmuller]; exact hf x 0
  · rw [← h, RingHom.comp_apply, map_teichmuller, B.map_iterateRoot]; rfl
end PerfectTestObject
end
end PerfectRingCohomology
end
section

open Ideal Polynomial PadicHodge

namespace PerfectRingCohomology.U
noncomputable section
variable {R : Type} [CommRing R] {w : R}
theorem totallyDisconnected_of_valuation_stalks (h : ∀ x, w * x = 0 → x = 0) (v : ∀ u : IdempotentUltrafilter R, Val (u.π w)) : IsTotallyDisconnectedPair w := by
  refine ⟨h, fun f g k hg => ?_⟩
  obtain ⟨e, o, a⟩ := orth' (fun i : Fin 2 => Submodule.comap
    (LinearMap.toSpanSingleton R R (![f, g] i)) (span {![g, f] i})) fun q => by
    rcases (v (.pr q)).tot ((IdempotentUltrafilter.pr q).π f) ((IdempotentUltrafilter.pr q).π g) k
      (by simpa using map_dvd (IdempotentUltrafilter.pr q).π hg) with h | h
    · obtain ⟨e, he, b⟩ := (IdempotentUltrafilter.pr q).dvd h
      exact ⟨e, he, 0, mem_span_singleton.2 b⟩
    · obtain ⟨e, he, b⟩ := (IdempotentUltrafilter.pr q).dvd h
      exact ⟨e, he, 1, mem_span_singleton.2 b⟩
  have s := o.complete
  rw [Fin.sum_univ_two] at s
  exact ⟨e 0, o.idem 0, mem_span_singleton.1 (a 0), by
    rw [show 1 - e 0 = e 1 by linear_combination -s]; exact mem_span_singleton.1 (a 1)⟩
theorem unit_root [IsLocalRing R] (a : IsAbsolutelyIntegrallyClosed₂ R) (H : R[X]) (m : H.Monic) (j : ℕ)
    (hj : j ≠ H.natDegree) (u : IsUnit (H.coeff j)) : ∃ z, IsUnit z ∧ H.eval z = 0 := by
  obtain ⟨z, hz⟩ := AbsolutelyIntegrallyClosed.splits a _ H m rfl
  by_cases b : ∃ i, IsUnit (z i)
  · obtain ⟨i, hi⟩ := b
    exact ⟨z i, hi, by rw [hz, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)⟩
  have e : H.map (IsLocalRing.residue R) = X ^ H.natDegree := by
    conv_lhs => rw [hz]
    rw [Polynomial.map_prod, Finset.prod_congr rfl (g := fun _ => X) fun i _ => by
      simp [(IsLocalRing.residue_eq_zero_iff _).2 (show z i ∈ nonunits R from fun h => b ⟨i, h⟩)]]
    simp
  have := congrArg (coeff · j) e
  simp only [coeff_map, coeff_X_pow, if_neg hj] at this
  exact ((u.map _).ne_zero this).elim
theorem Val.max (v : Val w) {ι : Type} (c : ι → R) (N : ℕ) (s : Finset ι) (hs : s.Nonempty)
    (h : ∀ i ∈ s, c i ∣ w ^ N) : ∃ i ∈ s, ∀ j ∈ s, c j ∣ c i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨i, hi, b⟩ := ih fun i hi => h i (Finset.mem_cons_of_mem hi)
    rcases v.tot (c a) (c i) N (h i (Finset.mem_cons_of_mem hi)) with d | d
    · exact ⟨a, by simp, (Finset.forall_mem_cons _ _).2 ⟨dvd_rfl, fun j hj => (b j hj).trans d⟩⟩
    · exact ⟨i, Finset.mem_cons_of_mem hi, (Finset.forall_mem_cons _ _).2 ⟨d, b⟩⟩
theorem Val.unit_root (v : Val w) (a : IsAbsolutelyIntegrallyClosed₂ (R ⧸ span {w})) (d : ℕ) (h : ℕ → R) (h0 : h 0 = 1)
    (k : ℕ) (k1 : 1 ≤ k) (kd : k ≤ d) (u : IsUnit (h k)) :
    ∃ z, IsUnit z ∧ w ∣ ∑ j ∈ Finset.range (d + 1), h j * z ^ (d - j) := by
  have := v.loc
  have : Nontrivial (R ⧸ span {w}) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [Ne, span_singleton_eq_top]; exact v.nu)
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := span {w}))
  let H : (R ⧸ span {w})[X] := ∑ j ∈ Finset.range (d + 1), monomial j (Ideal.Quotient.mk _ (h (d - j)))
  have c : ∀ j ≤ d, H.coeff j = Ideal.Quotient.mk _ (h (d - j)) := fun j hj => by
    simp [H, coeff_monomial, hj]
  have le : H.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have c1 : H.coeff d = 1 := by simp [c, h0]
  obtain ⟨z, hz, e⟩ := U.unit_root a H (monic_of_natDegree_le_of_coeff_eq_one d le c1) (d - k)
    (by rw [natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero)]; omega)
    (by rw [c _ (by omega), Nat.sub_sub_self kd]; exact u.map _)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨z, ?_, mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  · obtain ⟨y, hy⟩ := hz.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, hb⟩ := mem_span_singleton.1 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (span {w}) (z * y) = Ideal.Quotient.mk _ 1 from
      (map_mul _ z y).trans hy))
    exact isUnit_of_mul_isUnit_left (y := y) (by rw [sub_eq_iff_eq_add'.1 hb]; exact v.jac b)
  · rw [← e, ← Finset.sum_flip, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), eval_monomial, map_mul, map_pow]
theorem Val.step (v : Val w) (a : IsAbsolutelyIntegrallyClosed₂ (R ⧸ span {w}))
    (rt : ∀ (r : R) (N k : ℕ), 1 ≤ k → r ∣ w ^ N → ∃ c, Associated (c ^ k) r)
    (g : R[X]) (d : ℕ) (le : g.natDegree ≤ d) (gd : g.coeff d = 1) (hd : 0 < d) (m n : ℕ)
    (mn : m * d ≤ n) (h : w ^ n ∣ g.coeff 0) : ∃ z, w ^ (n + 1) ∣ g.eval z ∧ w ^ m ∣ z := by
  classical
  rcases v.tot (g.coeff 0) _ (n + 1) dvd_rfl with h1 | h1
  · exact ⟨0, by rwa [← coeff_zero_eq_eval_zero], dvd_zero _⟩
  have nz := v.nz h1
  let K := (Finset.Icc 1 d).filter fun k => g.coeff k ∣ g.coeff 0
  have : ∀ k ∈ K, ∃ c, c ∣ w ^ (n + 1) ∧ Associated (g.coeff k * c ^ k) (g.coeff 0) := fun k hk => by
    obtain ⟨hk, r, hr⟩ := Finset.mem_filter.1 hk
    have k1 := (Finset.mem_Icc.1 hk).1
    have b : r ∣ w ^ (n + 1) := (Dvd.intro_left _ hr.symm).trans h1
    obtain ⟨c, hc⟩ := rt r _ k k1 b
    exact ⟨c, ((dvd_pow_self c (by omega)).trans hc.dvd).trans b, hr ▸ hc.mul_left _⟩
  choose! c hc hc' using this
  have dK : d ∈ K := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hd, le_rfl⟩, gd ▸ one_dvd _⟩
  obtain ⟨k, hk, mx⟩ := v.max c _ K ⟨d, dK⟩ hc
  have : ∀ j ≤ d, g.coeff 0 ∣ g.coeff j * c k ^ j := fun j hj => by
    by_cases b : j ∈ K
    · exact (hc' j b).symm.dvd.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (mx j b) j))
    rcases j with _ | j
    · simp
    exact ((v.tot (g.coeff (j + 1)) _ _ h1).resolve_right fun e => b
      (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hj⟩, e⟩)).mul_right _
  have cd := this d le_rfl
  choose! s hs using this
  obtain ⟨k1, kd⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
  obtain ⟨z, uz, hz⟩ := v.unit_root a d s
    ((mul_cancel_left_mem_nonZeroDivisors nz).1 (by rw [← hs 0 d.zero_le]; simp)) k k1 kd (by
      obtain ⟨y, hy⟩ := (hc' k hk).dvd
      rw [hs k kd, mul_assoc] at hy
      exact isUnit_of_dvd_one ⟨y, (mul_cancel_left_mem_nonZeroDivisors nz).1 ((mul_one _).trans hy)⟩)
  obtain ⟨y, hy⟩ := uz.exists_right_inv
  refine ⟨c k * y, (uz.pow d).dvd_mul_right.1 ?_, Dvd.dvd.mul_right ?_ _⟩
  · rw [pow_succ]
    convert mul_dvd_mul h hz using 1
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le le), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have : z ^ j * y ^ j = 1 := by rw [← mul_pow, hy, one_pow]
    rw [Nat.add_sub_cancel_left, ← mul_assoc, ← hs j hj]
    linear_combination g.coeff j * c k ^ j * z ^ i * this
  · rcases v.tot (c k) _ m dvd_rfl with b | ⟨r, b⟩
    · exact b
    rw [gd, one_mul] at cd
    obtain ⟨y, hy⟩ := ((pow_dvd_pow w mn).trans h).trans cd
    rw [pow_mul, b, mul_pow, mul_assoc] at hy
    have : r ^ d ∣ 1 := ⟨y, (mul_cancel_left_mem_nonZeroDivisors
      (pow_mem (v.nz (hc k hk)) d)).1 ((mul_one _).trans hy)⟩
    rw [b]
    exact (isUnit_of_dvd_one ((dvd_pow_self r hd.ne').trans this)).mul_right_dvd.2 dvd_rfl
theorem absolutelyIntegrallyClosed_of_ultrafilter (cp : IsAdicComplete (span {w}) R) (v : ∀ u : IdempotentUltrafilter R, Val (u.π w))
    (a : ∀ u : IdempotentUltrafilter R, IsAbsolutelyIntegrallyClosed₂ (u.S ⧸ span {u.π w}))
    (rt : ∀ (u : IdempotentUltrafilter R) (r : u.S) (N k : ℕ), 1 ≤ k → r ∣ u.π w ^ N → ∃ c : u.S, Associated (c ^ k) r) :
    IsAbsolutelyIntegrallyClosed₂ R := fun f mf hd => by
  have s1 : ∀ m n x, m * f.natDegree ≤ n → w ^ n ∣ f.eval x →
      ∃ y, w ^ (n + 1) ∣ f.eval y ∧ w ^ m ∣ y - x := fun m n x mn h => by
    have cg : ∀ e y y' : R, e * (y - y') = 0 → e * f.eval y = e * f.eval y' := fun e y y' h => by
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub y y' f
      linear_combination e * hc + c * h
    simpa using idem_ind (fun e => ∃ y, w ^ (n + 1) ∣ e * f.eval y ∧ w ^ m ∣ e * (y - x))
      ⟨x, by simp⟩ (by
        rintro e e' he - ⟨y, a, b⟩ ⟨y', a', b'⟩
        have := he.eq
        refine ⟨e * y + (1 - e) * y', ?_, ?_⟩
        · rw [add_mul, cg e _ y (by linear_combination (y - y') * this), cg ((1 - e) * e') _ y'
            (by linear_combination -e' * (y - y') * this), mul_assoc]
          exact dvd_add a (a'.mul_left _)
        · convert dvd_add b (b'.mul_left (1 - e)) using 1
          linear_combination (1 - e') * (y - y') * this) fun q => by
        let u := IdempotentUltrafilter.pr q
        obtain ⟨z, b, b'⟩ := (v u).step (a u) (rt u) ((taylor x f).map u.π) f.natDegree
          (natDegree_map_le.trans (natDegree_taylor f x).le) (by
            rw [coeff_map, ← natDegree_taylor f x, coeff_natDegree, leadingCoeff_taylor, mf, map_one])
          hd m n mn (by simpa using map_dvd u.π h)
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [eval_map, eval₂_at_apply, taylor_eval, ← map_pow] at b
        rw [← map_pow] at b'
        obtain ⟨e, he, b⟩ := u.dvd b
        obtain ⟨e', he', b'⟩ := u.dvd b'
        exact ⟨e * e', u.mul _ he _ he', z + x, by rw [mul_right_comm]; exact b.mul_right _,
          by rw [mul_assoc, add_sub_cancel_right]; exact b'.mul_left _⟩
  have s2 : ∀ m x, w ^ (m * f.natDegree) ∣ f.eval x → ∀ j,
      ∃ y, w ^ (m * f.natDegree + j) ∣ f.eval y ∧ w ^ m ∣ y - x := fun m x h j => by
    induction j with
    | zero => exact ⟨x, h, by simp⟩
    | succ j ih =>
      obtain ⟨y, b, b'⟩ := ih
      obtain ⟨y', c, c'⟩ := s1 m _ y (Nat.le_add_right _ _) b
      exact ⟨y', c, by simpa using dvd_add c' b'⟩
  choose! F h1 h2 using fun m x h => s2 m x h f.natDegree
  let x : ℕ → R := fun n => Nat.rec 0 F n
  have hx : ∀ m, w ^ (m * f.natDegree) ∣ f.eval (x m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul]; exact h1 m _ ih
  obtain ⟨L, hL⟩ := prec_dvd w x fun m => h2 m _ (hx m)
  exact ⟨L, haus_dvd w fun m => by
    simpa using dvd_add ((hL m).trans (sub_dvd_eval_sub _ _ f))
      ((pow_dvd_pow w (Nat.le_mul_of_pos_right m hd)).trans (hx m))⟩
end
end PerfectRingCohomology.U
end
section

open Ideal Polynomial PadicHodge CategoryTheory WittVector

namespace PerfectRingCohomology
noncomputable section
open U
variable {p : ℕ} [hp : Fact p.Prime]
namespace PerfectTestObject
variable (c : PerfectTestObject p) (u : IdempotentUltrafilter c.A)
def σ : c.T →* u.S := u.π.toMonoidHom.comp c.sh
theorem σ_def (x) : c.σ u x = u.π (c.sh x) := rfl
theorem σ_t : c.σ u c.t = u.π p := by rw [σ_def, sh_t]
theorem σ_tot (a b : c.T) (k : ℕ) (h : b ∣ c.t ^ k) :
    c.σ u b ∣ c.σ u a ∨ ∃ a', a' ∣ b ∧ c.σ u a' = c.σ u a := by
  obtain ⟨e, he, h1, y, h2⟩ := c.tp.td.2 a b k h
  rcases u.π_idem (he.map c.sh) with z | z
  · have := map_dvd (c.σ u) h1
    rw [map_mul, σ_def _ _ e, z, one_mul] at this
    exact .inl this
  · have o : c.σ u (1 - e) = 1 := by rw [σ_def, c.sh_one_sub e he, map_sub, z, map_one, sub_zero]
    have i := he.eq
    refine .inr ⟨(1 - e) * a + e * b, ⟨(1 - e) * y + e, ?_⟩, ?_⟩
    · linear_combination (1 - e) * h2 + (b * y + a - a * y - 2 * b) * i
    · rw [← one_mul (c.σ u _), ← o, ← map_mul, show (1 - e) * ((1 - e) * a + e * b) = (1 - e) * a by
        linear_combination (a - b) * i, map_mul, o, one_mul]
theorem rt1 : c.rt 1 c.t ^ p = c.t := c.iterateRoot_succ_pow 0 _
theorem σ_jac (y : u.S) : IsUnit (1 + u.π p * y) :=
  jac_map _ Ideal.Quotient.mk_surjective (jac_of c.cpl) y
theorem σ_base (x : u.S) : c.σ u (c.rt 1 c.t) ∣ x ∨ ∃ a, a ∣ c.rt 1 c.t ∧ Associated (c.σ u a) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, y, rfl⟩ := c.split x
  have e : c.σ u (c.rt 1 c.t) ^ p = u.π p := by rw [← map_pow, rt1, σ_t]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.out.two_le
  rw [map_add, map_mul, ← σ_def]
  change _ ∣ _ + u.π p * u.π y ∨ ∃ a', _ ∧ Associated _ (_ + u.π p * u.π y)
  rcases c.σ_tot u a (c.rt 1 c.t) 1 (by rw [pow_one]; exact (dvd_pow_self _ hp.out.ne_zero).trans c.rt1.dvd)
    with h | ⟨a', ⟨b, hb⟩, h⟩
  · exact .inl (dvd_add h ((e ▸ dvd_pow_self _ hp.out.ne_zero).mul_right _))
  refine .inr ⟨a', ⟨b, hb⟩, ?_⟩
  have hb' := congrArg (c.σ u) hb
  rw [map_mul, h] at hb'
  set ϖ := c.σ u (c.rt 1 c.t)
  have : IsUnit (1 - ϖ * (-c.σ u b * ϖ ^ m * u.π y)) := by
    refine isUnit_of_dvd_unit (sub_dvd_pow_sub_pow _ _ p) ?_
    rw [one_pow, mul_pow, e, sub_eq_add_neg, ← mul_neg]; exact c.σ_jac u _
  rw [h]
  convert associated_mul_unit_right (c.σ u a) _ this using 1
  have e' : u.π p = ϖ ^ (2 + m) := by rw [← hm, e]
  linear_combination u.π y * e' + ϖ ^ (m + 1) * u.π y * hb'
theorem σ_nf (N : ℕ) (x : u.S) :
    c.σ u (c.rt 1 c.t) ^ N ∣ x ∨ ∃ a, a ∣ c.rt 1 c.t ^ N ∧ Associated (c.σ u a) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, pow_succ]
    rcases ih with ⟨y, rfl⟩ | ⟨a, h, h'⟩
    · rcases c.σ_base u y with h | ⟨a, h, h'⟩
      · exact .inl (mul_dvd_mul_left _ h)
      · exact .inr ⟨c.rt 1 c.t ^ N * a, mul_dvd_mul_left _ h, by
          rw [map_mul, map_pow]; exact h'.mul_left _⟩
    · exact .inr ⟨a, h.mul_right _, h'⟩
theorem σ_nf' (N : ℕ) (x : u.S) : u.π p ^ N ∣ x ∨ ∃ a, a ∣ c.t ^ N ∧ Associated (c.σ u a) x := by
  have := c.σ_nf u (p * N) x
  rwa [pow_mul, pow_mul, ← map_pow, rt1, σ_t] at this
theorem exists_dvd_pow_succ_associated_of_dvd_pow {k : ℕ} {g : u.S} (h : g ∣ u.π p ^ k) :
    ∃ a, a ∣ c.t ^ (k + 1) ∧ Associated (c.σ u a) g := by
  refine (c.σ_nf' u _ g).resolve_left fun h' => ?_
  obtain ⟨y, hy⟩ := h'.trans h
  exact nonZeroDivisors.ne_zero (pow_mem (mem_nonZeroDivisors_iff_left.2 (u.nzd c.nzd)) k)
    ((c.σ_jac u (-y)).mul_left_eq_zero.1 (by linear_combination hy))
theorem val : Val (u.π p) where
  nt := inferInstance
  nzd := u.nzd c.nzd
  jac := c.σ_jac u
  tot f g k h := by
    obtain ⟨b, hb, e⟩ := c.exists_dvd_pow_succ_associated_of_dvd_pow u h
    rcases c.σ_nf' u k f with h' | ⟨a, -, e'⟩
    · exact .inl (h.trans h')
    rcases c.σ_tot u a b _ hb with d | ⟨a', d, d'⟩
    · exact .inl (e.symm.dvd.trans (d.trans e'.dvd))
    · exact .inr (e'.symm.dvd.trans ((d' ▸ map_dvd (c.σ u) d).trans e.dvd))
theorem tz : IsAdicTotallyDisconnectedClosed (p : c.A) where
  cpl := c.cpl
  td := totallyDisconnected_of_valuation_stalks c.nzd c.val
  aic := absolutelyIntegrallyClosed_of_ultrafilter c.cpl c.val (fun u => by
      let f := (Ideal.Quotient.mk (span {u.π p})).comp (u.π.comp c.θ)
      let g := c.c0.liftOfSurjective (WittVector.constantCoeff_surjective p) ⟨f, fun x hx => by
        obtain ⟨y, rfl⟩ := (c.W_dvd x).2 hx
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul,
          RingHom.comp_apply, map_natCast c.θ]
        exact mul_mem_right _ _ (mem_span_singleton_self _)⟩
      have e : g.comp c.c0 = f := RingHom.liftOfSurjective_comp _ _ _
      exact AbsolutelyIntegrallyClosed.quot c.tp.aic g (Function.Surjective.of_comp (g := c.c0) (show Function.Surjective
        (g.comp c.c0) from e ▸ Ideal.Quotient.mk_surjective.comp
          (Ideal.Quotient.mk_surjective.comp c.surj))))
    fun u r N k hk h => by
      obtain ⟨a, -, e⟩ := c.exists_dvd_pow_succ_associated_of_dvd_pow u h
      rcases subsingleton_or_nontrivial c.T with _ | _
      · exact ⟨c.σ u a, by rwa [← map_pow, Subsingleton.elim (a ^ k) a]⟩
      obtain ⟨b, hb⟩ := c.tp.aic (X ^ k - C a) (monic_X_pow_sub_C a (by omega))
        (by rw [natDegree_X_pow_sub_C]; omega)
      exact ⟨c.σ u b, by rwa [← map_pow, show b ^ k = a by simpa [sub_eq_zero] using hb]⟩
end PerfectTestObject
theorem IsAbsolutelyIntegrallyClosed₂.root {R : Type} [CommRing R] (h : IsAbsolutelyIntegrallyClosed₂ R) (a : R) {k : ℕ} (hk : 0 < k) : ∃ b, b ^ k = a := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨b, hb⟩ := h (X ^ k - C a) (monic_X_pow_sub_C a hk.ne') (by rwa [natDegree_X_pow_sub_C])
  exact ⟨b, by simpa [sub_eq_zero] using hb⟩
def U.O (p : ℕ) [Fact p.Prime] : Pf p :=
  ⟨Fl p, RingHom.id _, (frobeniusEquiv (Fl p) p).bijective, _, rfl⟩
theorem U.map_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    WittVector.map (p := p) (g.comp f) = (WittVector.map g).comp (WittVector.map f) :=
  RingHom.ext fun _ => WittVector.ext fun _ => rfl
namespace PerfectTestObject
variable (c : PerfectTestObject p)
theorem adj' (B : Pf p) (g : WittVector p B.T →+* c.A)
    (h : g.comp (WittVector.map B.s) = c.o.comp (PadicHodge.θ p)) :
    ∃! f : B ⟶ c.toPf, c.θ.comp (WittVector.map f.f) = g := by
  obtain ⟨f, hf, uq⟩ := c.adj B g
  refine ⟨⟨f, (c.adj (U.O p) (c.o.comp (PadicHodge.θ p))).unique ?_ c.ho.symm⟩, hf,
    fun f' h' => Pf.Hom.ext (uq _ h')⟩
  exact ((congrArg _ (U.map_comp B.s f)).trans
    (congrArg (·.comp (WittVector.map B.s)) hf :)).trans h
theorem hom_ext {c c' : PerfectTestObject p} {a b : c ⟶ c'} (h : a.f = b.f) : a = b :=
  PerfectTestObject.Hom.ext h (RingHom.ext fun x => by
    obtain ⟨x, rfl⟩ := c.surj x
    exact (RingHom.congr_fun a.hθ x).trans (h ▸ (RingHom.congr_fun b.hθ x).symm))
theorem full (c' : PerfectTestObject p) (f : c.toPf ⟶ c'.toPf) : ∃! a : c ⟶ c', a.f = f :=
  ⟨⟨f, c.θ.liftOfSurjective c.surj ⟨c'.θ.comp (WittVector.map f.f), by
    rw [c.ker, span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker,
      c'.ker, ← RingHom.comp_apply, ← U.map_comp, f.hs]
    exact mem_span_singleton_self _⟩, RingHom.liftOfSurjective_comp _ _ _⟩, rfl,
    fun _ h => hom_ext h⟩
theorem hom_sh {c c' : PerfectTestObject p} (a : c ⟶ c') (x) : a.g (c.sh x) = c'.sh (a.f.f x) :=
  (RingHom.congr_fun a.hθ _).trans (congrArg c'.θ (map_teichmuller _ _ _))
theorem hom_o {c c' : PerfectTestObject p} (a : c ⟶ c') : a.g.comp c.o = c'.o := RingHom.ext fun x => by
  obtain ⟨x, rfl⟩ := θ_surj x
  refine RingHom.congr_fun (show (a.g.comp c.o).comp (PadicHodge.θ p) = c'.o.comp _ from ?_) x
  rw [RingHom.comp_assoc, c.ho, ← RingHom.comp_assoc, a.hθ, RingHom.comp_assoc, ← U.map_comp,
    a.f.hs, c'.ho]
theorem sh_idem_inj {a b : c.T} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : c.sh a = c.sh b) : a = b :=
  idem_eq (jac_of c.tp.tz.cpl) ha hb (c.p_dvd_sh.1 (by simp [h]))
theorem idem (e : c.A) (he : IsIdempotentElem e) : ∃! ε, IsIdempotentElem ε ∧ c.sh ε = e := by
  obtain ⟨τ, h, uq⟩ := c.seq (fun _ => e) fun _ => he.pow_eq hp.out.ne_zero
  have i : IsIdempotentElem τ := uq _ fun n => by rw [map_mul, map_mul, h, he.eq]
  exact ⟨τ, ⟨i, h 0⟩, fun y hy => c.sh_idem_inj hy.1 i (hy.2.trans (h 0).symm)⟩
end PerfectTestObject
theorem basic (c : PerfectTestObject p) : T.Basic p c where
  tz := c.tz
  modp := by
    let ρ := c.θ.liftOfSurjective c.surj ⟨(Ideal.Quotient.mk c.tI).comp c.c0, fun x hx => by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, c.mem_ideal_iff_generator_dvd, ← c.p_dvd,
        show c.θ x = 0 from hx]
      exact dvd_zero _⟩
    have e : ∀ x, ρ (c.θ x) = Ideal.Quotient.mk _ (c.c0 x) :=
      RingHom.liftOfSurjective_comp_apply _ _ _
    refine ⟨ρ, fun y => ?_, Ideal.ext fun x => ?_, e⟩
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨c.sh y, (e _).trans (congrArg _ (c.constantCoeff_teichmuller₃ y))⟩
    · obtain ⟨x, rfl⟩ := c.surj x
      rw [RingHom.mem_ker, e, Ideal.Quotient.eq_zero_iff_mem, c.mem_ideal_iff_generator_dvd, mem_span_singleton, c.p_dvd]
  sh_t := c.sh_t
  sh_s x := by
    rw [← theta_teichmuller_eq_untilt₂, c.sh_def, ← map_teichmuller]; exact (RingHom.congr_fun c.ho _).symm
  seq := c.seq
  sh_surj x := by
    choose r hr using fun a : c.A => c.tz.aic.root a hp.out.pos
    obtain ⟨τ, h, -⟩ := c.seq (fun n => r^[n] x) fun n => by rw [Function.iterate_succ_apply', hr]
    exact ⟨τ, h 0⟩
  sh_unit τ := ⟨fun h => by
    obtain ⟨y, hy⟩ := h.exists_right_inv
    obtain ⟨a, z, rfl⟩ := c.split y
    obtain ⟨b, hb⟩ := (c.p_dvd_sh (a := τ * a) (b := 1)).1
      ⟨-(c.sh τ * z), by rw [map_mul, map_one]; linear_combination hy⟩
    exact isUnit_of_mul_isUnit_left (y := a)
      (by rw [sub_eq_iff_eq_add'.1 hb]; exact jac_of c.tp.tz.cpl b), fun h => h.map _⟩
  adj := c.adj
  adj' := c.adj'
  full := c.full
  full' c' g h := by
    obtain ⟨f, hf, uq⟩ := c'.adj' c.toPf (g.comp c.θ) (by
      rw [RingHom.comp_assoc, ← c.ho, ← RingHom.comp_assoc, h])
    exact ⟨⟨f, g, hf.symm⟩, rfl, fun a ha => PerfectTestObject.hom_ext (uq _ (a.hθ.symm.trans (congrArg (·.comp c.θ) ha)))⟩
  hom_o _ := PerfectTestObject.hom_o
  hom_sh _ := PerfectTestObject.hom_sh
  idem := c.idem
  sh_one_sub := c.sh_one_sub
instance : (PerfectTestObject.pf p).Full := ⟨fun {c c'} f => (c.full c' f).exists⟩
instance : (PerfectTestObject.pf p).Faithful := ⟨PerfectTestObject.hom_ext⟩
end
end PerfectRingCohomology
end
section

open Ideal Polynomial PadicHodge CategoryTheory WittVector

namespace PerfectRingCohomology
noncomputable section
open U
variable {p : ℕ} [hp : Fact p.Prime]
theorem Pf.tm_add_one_sub_mul_of_isIdempotentElem (B : Pf p) {e e' : B.T} (h : IsIdempotentElem e) (h' : IsIdempotentElem e') :
    B.tm (e + (1 - e) * e') = B.tm e + (1 - B.tm e) * B.tm e' :=
  idem_eq (jac_of B.WittVector_isAdicComplete) ((idem_sup h h').map _) (idem_sup (h.map _) (h'.map _))
    ((B.W_dvd _).2 (by simp only [map_sub, map_add, map_mul, map_one, B.constantCoeff_teichmuller₃, sub_self]))
namespace PerfectTestObject
variable (c : PerfectTestObject p)
def ult (q : PrimeSpectrum c.A) : IdempotentUltrafilter c.T := IdempotentUltrafilter.of c.sh c.sh_zero c.sh_one_sub q
theorem sh_sup {e e' : c.T} (h : IsIdempotentElem e) (h' : IsIdempotentElem e') :
    c.sh (e + (1 - e) * e') = c.sh e + (1 - c.sh e) * c.sh e' := by
  simp only [sh_def, c.tm_add_one_sub_mul_of_isIdempotentElem h h', map_add, map_mul, map_sub, map_one]
theorem ind (G : c.T → Prop) (h0 : G 0)
    (hs : ∀ e e', IsIdempotentElem e → IsIdempotentElem e' → G e → G e' → G (e + (1 - e) * e'))
    (hl : ∀ q, ∃ e ∈ (c.ult q).U, G e) : G 1 := by
  obtain ⟨e, h1, h2, g⟩ := idem_ind (fun a => ∃ e, IsIdempotentElem e ∧ c.sh e = a ∧ G e)
    ⟨0, IsIdempotentElem.zero, c.sh_zero, h0⟩ (by
      rintro _ _ - - ⟨e, a, rfl, g⟩ ⟨e', a', rfl, g'⟩
      exact ⟨_, idem_sup a a', c.sh_sup a a', hs _ _ a a' g g'⟩) fun q => by
      obtain ⟨e, he, g⟩ := hl q
      exact ⟨c.sh e, ⟨he.1.map _, he.2⟩, e, he.1, rfl, g⟩
  rwa [c.sh_idem_inj h1 IsIdempotentElem.one (h2.trans (map_one _).symm)] at g
section
variable {c} {S : Type} [CommRing S] {π : WittVector p c.T →+* S} {q : PrimeSpectrum c.A}
theorem Near.of {x y : S} {e} (h : e ∈ (c.ult q).U) (a : π (c.tm e) * x = π (c.tm e) * y) :
    c.Near π q x y := ⟨e, h.1, h.2, a⟩
theorem Near.refl (x : S) : c.Near π q x x := .of (c.ult q).one rfl
theorem Near.symm {x y : S} : c.Near π q x y → c.Near π q y x := fun ⟨e, a, b, h⟩ => ⟨e, a, b, h.symm⟩
theorem Near.two {x y x' y' u v : S} (h : c.Near π q x y) (h' : c.Near π q x' y')
    (k : ∃ a b, u - v = a * (x - y) + b * (x' - y')) : c.Near π q u v := by
  obtain ⟨e, h1, h2, h⟩ := h
  obtain ⟨e', h3, h4, h'⟩ := h'
  obtain ⟨a, b, k⟩ := k
  refine .of ((c.ult q).mul e ⟨h1, h2⟩ e' ⟨h3, h4⟩) ?_
  rw [map_mul, map_mul]
  linear_combination π (c.tm e) * π (c.tm e') * k + a * π (c.tm e') * h + b * π (c.tm e) * h'
theorem Near.trans {x y z : S} (h : c.Near π q x y) (h' : c.Near π q y z) : c.Near π q x z :=
  h.two h' ⟨1, 1, by ring⟩
theorem Near.add {x y x' y' : S} (h : c.Near π q x y) (h' : c.Near π q x' y') :
    c.Near π q (x + x') (y + y') := h.two h' ⟨1, 1, by ring⟩
theorem Near.mul {x y x' y' : S} (h : c.Near π q x y) (h' : c.Near π q x' y') :
    c.Near π q (x * x') (y * y') := h.two h' ⟨x', y, by ring⟩
theorem Near.pow {x y : S} (h : c.Near π q x y) (n : ℕ) : c.Near π q (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using Near.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem Near.ext {x y : S} (h : ∀ q, c.Near π q x y) : x = y := by
  simpa using c.ind (fun e => π (c.tm e) * x = π (c.tm e) * y) (by simp [teichmuller_zero])
    (fun e e' a a' g g' => by
      simp only [c.tm_add_one_sub_mul_of_isIdempotentElem a a', map_add, map_mul, map_sub, map_one]
      linear_combination g + (1 - π (c.tm e)) * g')
    fun q => by
      obtain ⟨e, a, b, h⟩ := h q
      exact ⟨e, ⟨a, b⟩, h⟩
variable (π) {ι : Type} (z : ι → S)
theorem lc_spec (f : LocallyConstant (PrimeSpectrum c.A) ι) (q) :
    c.Near π q (c.lc π z f) (z (f q)) := by
  refine Classical.epsilon_spec (p := fun x => ∀ q, c.Near π q x (z (f q))) ?_ q
  obtain ⟨x, hx⟩ := c.ind (fun e => ∃ x, ∀ q, c.sh e ∉ q.asIdeal → c.Near π q x (z (f q)))
    ⟨0, fun q h => (h (c.sh_zero ▸ zero_mem _)).elim⟩ (by
      rintro e e' a a' ⟨x, g⟩ ⟨x', g'⟩
      have i := ((a.map c.tm).map π).eq
      refine ⟨π (c.tm e) * x + (1 - π (c.tm e)) * x', fun q h => ?_⟩
      by_cases b : c.sh e ∈ q.asIdeal
      · have m := ((c.ult q).tot e a).resolve_left fun k => k.2 b
        refine (Near.of m ?_).trans (g' q fun b' => h ?_)
        · rw [c.teichmuller_one_sub_idempotent a, map_sub, map_one]; linear_combination (x' - x) * i
        · rw [c.sh_sup a a']; exact add_mem b (mul_mem_left _ _ b')
      · exact (Near.of ⟨a, b⟩ (by linear_combination (x - x') * i)).trans (g q b)) fun q => by
      obtain ⟨a, ha, e⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
        (f.isLocallyConstant.isClopen_fiber (f q))
      obtain ⟨ε, ⟨h, rfl⟩, -⟩ := c.idem a ha
      have k : ∀ q', f q' = f q ↔ c.sh ε ∉ q'.asIdeal := Set.ext_iff.1 e
      exact ⟨ε, ⟨h, (k q).1 rfl⟩, z (f q), fun q' b => (k q').2 b ▸ Near.refl _⟩
  exact ⟨x, fun q => hx q (by rw [map_one]; exact (ne_top_iff_one _).1 q.2.ne_top)⟩
variable {π z}
theorem lc_eq {f : LocallyConstant (PrimeSpectrum c.A) ι} {x : S}
    (h : ∀ q, c.Near π q x (z (f q))) : c.lc π z f = x :=
  Near.ext fun q => (lc_spec π z f q).trans (h q).symm
def Sep (π : WittVector p c.T →+* S) (z : ι → S) : Prop := ∀ e i j, IsIdempotentElem e →
  π (c.tm e) * z i = π (c.tm e) * z j → e = 0 ∨ i = j
theorem Sep.eq (s : Sep π z) {i j} (h : c.Near π q (z i) (z j)) : i = j := by
  obtain ⟨e, a, b, h⟩ := h
  exact (s e i j a h).resolve_left fun k => (c.ult q).nz (k ▸ ⟨a, b⟩)
theorem Sep.inj (s : Sep π z) : Function.Injective (c.lc π z) := fun f g h =>
  LocallyConstant.ext fun q => s.eq ((lc_spec π z f q).symm.trans (h ▸ lc_spec π z g q))
theorem Sep.ex (s : Sep π z) {x : S} (h : ∀ q, ∃ i, c.Near π q x (z i)) : ∃ f, c.lc π z f = x := by
  choose f hf using h
  refine ⟨⟨f, (IsLocallyConstant.iff_exists_open f).2 fun q => ?_⟩, lc_eq hf⟩
  obtain ⟨e, a, b, h⟩ := hf q
  exact ⟨PrimeSpectrum.basicOpen (c.sh e), PrimeSpectrum.isOpen_basicOpen, b,
    fun q' b' => s.eq ((hf q').symm.trans ⟨e, a, b', h⟩)⟩
theorem lc_zero_and_lc_add {Λ : Type} [AddMonoid Λ] {z : Λ → S} (h0 : z 0 = 1)
    (h : ∀ a b, z (a + b) = z a * z b) :
    c.lc π z 0 = 1 ∧ ∀ f g, c.lc π z (f + g) = c.lc π z f * c.lc π z g :=
  ⟨lc_eq fun _ => h0 ▸ Near.refl _, fun f g => lc_eq fun q => by
    rw [LocallyConstant.add_apply, h]; exact (lc_spec π z f q).mul (lc_spec π z g q)⟩
end
end PerfectTestObject
theorem U.fin_dvd {ι : Type} [Fintype ι] (z : ι → PadicComplexIntegers₃ p) (h : Function.Injective z) :
    ∃ N, ∀ i j, i ≠ j → z i - z j ∣ (p : PadicComplexIntegers₃ p) ^ N := by
  classical
  obtain ⟨y, hy⟩ := untilt_surj (∏ a ∈ Finset.univ.offDiag, (z a.1 - z a.2))
  obtain ⟨N, hN⟩ := exists_dvd_pFlat_pow₂ (x := y) fun e => by
    rw [e, untilt_zero] at hy
    exact Finset.prod_ne_zero_iff.2 (fun a ha => sub_ne_zero.2
      (h.ne (Finset.mem_offDiag.1 ha).2.2)) hy.symm
  have := map_dvd (PreTilt.untilt (O := PadicComplexIntegers₃ p) (p := p)) hN
  rw [map_pow, untilt_pb_eq_p, hy] at this
  exact ⟨N, fun i j ne => (Finset.dvd_prod_of_mem (fun a : ι × ι => z a.1 - z a.2)
    (a := (i, j)) (by simpa using ne)).trans this⟩
open PerfectTestObject in
theorem lc (c : PerfectTestObject p) : T.LC p c where
  spec _ _ π _ := lc_spec π
  ext _ _ _ _ _ := Near.ext
  hom S _ π Λ _ z := ⟨{
    toFun := c.lc π z
    map_one' := lc_eq fun q => by simpa using Near.refl _
    map_zero' := lc_eq fun q => by simpa using Near.refl _
    map_mul' f g := lc_eq fun q => by simpa using (lc_spec π z f q).mul (lc_spec π z g q)
    map_add' f g := lc_eq fun q => by simpa using (lc_spec π z f q).add (lc_spec π z g q) },
    fun _ => rfl⟩
  monoidHomCondition _ _ _ _ _ _ := lc_zero_and_lc_add
  nat c' a S S' _ _ π π' b h ι z f := (lc_eq fun q => by
    obtain ⟨e, h1, h2, h3⟩ := lc_spec π z f (PrimeSpectrum.comap a.g q)
    have : π' (teichmuller p (a.f.f e)) = b (π (teichmuller p e)) := by
      rw [← map_teichmuller]; exact (RingHom.congr_fun h _).symm
    exact ⟨a.f.f e, h1.map _, hom_sh a e ▸ h2, by rw [this, ← map_mul, h3, map_mul]; rfl⟩).symm
  mu n ζ hζ η hη := by
    have pos := pow_pos hp.out.pos n
    obtain ⟨N, hN⟩ := fin_dvd (fun i : Fin (p ^ n) => ζ ^ i.1) fun i j h =>
      Fin.ext (hζ.pow_inj i.2 j.2 h)
    have hN' : ∀ i j : Fin (p ^ n), i ≠ j → c.o ζ ^ i.1 - c.o ζ ^ j.1 ∣ (p : c.A) ^ N :=
      fun i j ne => by simpa using map_dvd c.o (hN i j ne)
    have : NeZero (p ^ n) := ⟨pos.ne'⟩
    have s : Sep c.θ fun a : ZMod (p ^ n) => c.o ζ ^ a.val := fun e i j he h =>
      or_iff_not_imp_right.2 fun ne => by
        obtain ⟨y, hy⟩ := hN' ⟨_, i.val_lt⟩ ⟨_, j.val_lt⟩ fun k =>
          ne (ZMod.val_injective _ (Fin.mk.inj k))
        refine c.sh_idem_inj he IsIdempotentElem.zero (c.sh_zero ▸ ?_)
        exact mem_nonZeroDivisors_iff_left.1 (pow_mem (mem_nonZeroDivisors_iff_left.2 c.nzd) N) _
          (by rw [hy, c.sh_def]; linear_combination y * h)
    obtain ⟨f, hf⟩ := s.ex (x := η) fun q => by
      let u := IdempotentUltrafilter.pr q
      obtain ⟨i, hi⟩ := (c.val u).sol (fun i : Fin (p ^ n) => u.π (c.o ζ ^ i.1)) N
        (fun i j ne => by simpa only [map_sub, map_pow u.π (p : c.A)] using map_dvd u.π (hN' i j ne))
        (u.π η) (by
          have := congrArg (eval₂ c.o η) (X_pow_sub_C_eq_prod hζ pos (one_pow _))
          rw [Finset.prod_range, eval₂_finsetProd] at this
          simp only [eval₂_sub, eval₂_X_pow, eval₂_C, eval₂_X] at this
          simp only [mul_one, map_one, hη, sub_self, map_pow] at this
          simpa only [map_zero, map_prod, map_sub] using congrArg u.π this.symm)
      obtain ⟨e, he, b⟩ := u.eq_iff.1 hi
      obtain ⟨ε, ⟨h, rfl⟩, -⟩ := c.idem e he.1
      exact ⟨(i.1 : ZMod (p ^ n)), ε, h, he.2, by rw [ZMod.val_natCast_of_lt i.2]; exact b⟩
    exact ⟨f, hf, fun g hg => s.inj (hg.trans hf.symm)⟩
  mu' n ζ hζ f := Near.ext fun q => by
    have := (lc_spec c.θ (fun a : ZMod (p ^ n) => c.o ζ ^ a.val) f q).pow (p ^ n)
    rwa [← pow_mul, mul_comm, pow_mul, ← map_pow, hζ.pow_eq_one, map_one, one_pow] at this
end
end PerfectRingCohomology
end
section

open Ideal Polynomial PadicHodge CategoryTheory WittVector

namespace PerfectRingCohomology
noncomputable section
open U
variable {p : ℕ} [hp : Fact p.Prime]
theorem U.monic_as {R : Type} [CommRing R] (a : R) : (X ^ p - C a * X : R[X]).Monic :=
  monic_X_pow_sub (degree_C_mul_X_le a |>.trans_lt (by exact_mod_cast hp.out.one_lt))
theorem as' {B : Pf p} (h : B.IsCompleteTotallyDisconnectedAIC) : T.ArtinSchreierConditions p B := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.out.two_le
  have j := jac_of h.tz.cpl
  have on : ∀ a b : B.T, ∃ y, y ^ p - a * y = b := fun a b => by
    rcases subsingleton_or_nontrivial B.T with _ | _
    · exact ⟨0, Subsingleton.elim _ _⟩
    have lt : (C a * X + C b).degree < (p : WithBot ℕ) := degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt)
    obtain ⟨y, hy⟩ := h.aic (X ^ p - (C a * X + C b)) (monic_X_pow_sub lt) (by
      rw [natDegree_pos_iff_degree_pos, degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]),
        degree_X_pow]; exact_mod_cast hp.out.pos)
    exact ⟨y, by simpa [sub_eq_zero, sub_eq_iff_eq_add'] using hy⟩
  refine ⟨on, fun k y e => ?_, fun y e => ?_, fun x => ?_⟩
  · have nz := pow_mem (mem_nonZeroDivisors_iff_left.2 h.td.1) (k * p)
    have pe : p - 1 = m + 1 := by omega
    obtain ⟨z, rfl⟩ : B.t ^ k ∣ y := dvd_loc fun u => by
      have v := u.val h.td j
      rw [map_pow]
      rcases v.tot (u.π y) _ k dvd_rfl with a | ⟨r, a⟩
      · exact a
      have e' := congrArg u.π e
      rw [map_mul, pow_mul, map_pow, map_pow, map_pow, a, pe] at e'
      have : r ∣ 1 := ⟨r ^ m, (mul_cancel_left_mem_nonZeroDivisors
        (pow_mem (v.nz ⟨r, a⟩) p)).1 (by
          have : u.π y ^ p = u.π y ^ (2 + m) := by rw [← hm]
          rw [this] at e' ⊢; linear_combination e')⟩
      rw [a]; exact (isUnit_of_dvd_one this).mul_right_dvd.2 dvd_rfl
    refine ⟨z, (mul_cancel_left_mem_nonZeroDivisors nz).1 ?_, rfl⟩
    rw [pow_mul, ← mul_pow, e, ← mul_assoc, pow_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  · have := h.tz.cpl
    obtain ⟨z, h1, h2⟩ := HenselianRing.is_henselian (I := span {B.t}) _ (monic_as (p := p) (1 : B.T)) y
      (mem_span_singleton.2 (by simpa using e)) (by simp [derivative_X_pow, B.p_zero])
    have h1 : z ^ p = z := by simpa [sub_eq_zero] using h1
    have h2 := mem_span_singleton.1 h2
    refine ⟨z, ⟨h1, h2⟩, fun z' ⟨a, b⟩ => ?_⟩
    obtain ⟨c, hc⟩ := dvd_sub b h2
    rw [sub_sub_sub_cancel_right] at hc
    have d := B.sub_pow 1 z' z
    rw [pow_one, a, h1, show (z' - z) ^ p = (z' - z) ^ (2 + m) by rw [← hm]] at d
    refine sub_eq_zero.1 ((j (-(c * (z' - z) ^ m))).mul_right_eq_zero.1 ?_)
    linear_combination (z' - z) ^ (m + 1) * hc - d
  · obtain ⟨y, hy⟩ := solve_iter (p : WittVector p B.T) (AddMonoidHom.id _ - B.Φ.toAddMonoidHom)
      (fun x => by simp [mul_sub]) (fun _ => True) (fun a _ => by
        obtain ⟨y, hy⟩ := on 1 (-B.c0 a)
        obtain ⟨b, hb⟩ := (B.W_dvd (a - (B.tm y - B.Φ (B.tm y)))).2 (by
          rw [map_sub, map_sub, B.c0_Φ, B.constantCoeff_teichmuller₃]; linear_combination hy)
        exact ⟨B.tm y, b, trivial, sub_eq_iff_eq_add'.1 hb⟩) x trivial
    exact ⟨y, hy.symm⟩
def Pf.zp (B : Pf p) : ZMod p →+* B.T := B.s.comp (ZMod.castHom dvd_rfl _)
namespace PerfectTestObject
variable (c : PerfectTestObject p)
theorem fix_loc (z : ZMod p →+* c.T) (y : c.T) (h : y ^ p = y) (q) :
    ∃ e ∈ (c.ult q).U, ∃ i, e * y = e * z i := by
  let u := c.ult q
  obtain ⟨i, hi⟩ := (u.val c.tp.td (jac_of c.tp.tz.cpl)).sol (fun i => u.π (z i)) 0
    (fun i j ne => by
      rw [← map_sub, ← map_sub]; exact (((IsUnit.mk0 _ (sub_ne_zero.2 ne)).map z).map u.π).dvd)
    (u.π y) (by
      have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_as (p := p) (1 : ZMod p)) (by
        have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
        rw [ZMod.card] at this
        rw [map_one, one_mul, this, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt]
        simp)
      have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
      rw [ZMod.card] at this
      rw [map_one, one_mul, this, ← Finset.prod_eq_multiset_prod] at e
      have := congrArg (fun P => u.π (eval₂ z y P)) e
      simpa [eval₂_finsetProd, h] using this)
  obtain ⟨e, he, b⟩ := u.eq_iff.1 hi
  exact ⟨e, he, i, b⟩
theorem exists_int_locally_of_frobenius_fixed_mod_pow (q) (n : ℕ) (y : WittVector p c.T) (h : (p : WittVector p c.T) ^ n ∣ c.Φ y - y) :
    ∃ e ∈ (c.ult q).U, ∃ m : ℤ, (p : WittVector p c.T) ^ n ∣ c.tm e * (y - m) := by
  induction n with
  | zero => exact ⟨1, (c.ult q).one, 0, by simp⟩
  | succ n ih =>
    obtain ⟨e, he, m, w, hw⟩ := ih ((pow_dvd_pow _ n.le_succ).trans h)
    obtain ⟨v, hv⟩ := h
    have a := congrArg c.Φ hw
    simp only [map_mul, map_sub, map_pow, map_natCast, map_intCast, c.frobenius_teichmuller₅,
      he.1.pow_eq hp.out.ne_zero] at a
    have b : c.Φ w - w = p * (c.tm e * v) := (mul_cancel_left_mem_nonZeroDivisors
      (pow_mem (mem_nonZeroDivisors_iff_left.2 c.wittVector_eq_zero_of_p_mul_eq_zero₂) n)).1
      (by linear_combination hw - a + c.tm e * hv)
    have d := (c.W_dvd _).1 ⟨_, b⟩
    rw [map_sub, c.c0_Φ, sub_eq_zero] at d
    obtain ⟨e', he', i, k⟩ := c.fix_loc c.zp _ d q
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨s, hs⟩ := (c.W_dvd (c.tm e' * (w - i))).2 (by
      rw [map_mul, map_sub, c.constantCoeff_teichmuller₃, mul_sub, k, map_intCast, map_intCast, sub_self])
    have i2 := (he.1.map c.tm).eq
    refine ⟨e * e', (c.ult q).mul _ he _ he', m + p ^ n * i, c.tm e * s, ?_⟩
    rw [map_mul]; push_cast
    linear_combination c.tm e * c.tm e' * hw + c.tm e * p ^ n * hs - c.tm e' * (y - m) * i2
theorem pow_dvd_int_of_pow_dvd_teichmuller_mul {e : c.T} (ne : e ≠ 0) (n : ℕ) (m : ℤ) (h : (p : WittVector p c.T) ^ n ∣ c.tm e * m) :
    (p : ℤ) ^ n ∣ m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have a := (c.W_dvd _).1 ((dvd_pow_self _ n.succ_ne_zero).trans h)
    rw [map_mul, c.constantCoeff_teichmuller₃, map_intCast, ← map_intCast c.zp] at a
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 (by
      by_contra b
      exact ne (((IsUnit.mk0 _ b).map c.zp).mul_left_eq_zero.1 a))
    obtain ⟨w, hw⟩ := h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih k ⟨w, sub_eq_zero.1 (c.wittVector_eq_zero_of_p_mul_eq_zero₂ _ (by
      push_cast at hw; linear_combination hw))⟩)
theorem lc_fix {S : Type} [CommRing S] (π : WittVector p c.T →+* S) (z : ZMod p →+* S) (f) :
    c.lc π z f ^ p = c.lc π z f := (lc_eq fun q => by
  have := (lc_spec π z f q).pow p
  rwa [← map_pow, ZMod.pow_card] at this).symm
end PerfectTestObject
open PerfectTestObject in
theorem ker (c : PerfectTestObject p) : T.Ker p c where
  kerT z := by
    have s : Sep c.c0 z := fun e i j _ h => or_iff_not_imp_right.2 fun ne =>
      ((IsUnit.mk0 _ (sub_ne_zero.2 ne)).map z).mul_left_eq_zero.1 (by
        rw [c.constantCoeff_teichmuller₃] at h; rw [map_sub]; linear_combination h)
    refine ⟨s.inj, fun y => ⟨fun h => s.ex fun q => ?_, fun ⟨f, h⟩ => h ▸ c.lc_fix _ _ _⟩⟩
    obtain ⟨e, he, i, b⟩ := c.fix_loc z y h q
    exact ⟨i, .of he (by rwa [c.constantCoeff_teichmuller₃])⟩
  kerTt z := by
    have s : Sep ((Ideal.Quotient.mk c.tI).comp c.c0) z := fun e i j he h =>
      or_iff_not_imp_right.2 fun ne => idem_eq (jac_of c.tp.tz.cpl) he IsIdempotentElem.zero (by
        rw [sub_zero, ← c.mem_ideal_iff_generator_dvd, ← Ideal.Quotient.eq_zero_iff_mem]
        exact ((IsUnit.mk0 _ (sub_ne_zero.2 ne)).map z).mul_left_eq_zero.1 (by
          rw [RingHom.comp_apply, c.constantCoeff_teichmuller₃] at h; rw [map_sub]; linear_combination h))
    refine ⟨s.inj, fun y => ⟨fun h => s.ex fun q => ?_, fun ⟨f, h⟩ => h ▸ c.lc_fix _ _ _⟩⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, ⟨h1, h2⟩, -⟩ := (as' c.tp).lift y (c.mem_ideal_iff_generator_dvd.1 (Ideal.Quotient.eq.1 h))
    obtain ⟨e, he, i, b⟩ := c.fix_loc c.zp x h1 q
    refine ⟨i, .of he ?_⟩
    rw [RingHom.comp_apply, c.constantCoeff_teichmuller₃, ← Ideal.Quotient.eq.2 (c.mem_ideal_iff_generator_dvd.2 h2), ← map_mul, b, map_mul,
      RingHom.ext_zmod z ((Ideal.Quotient.mk c.tI).comp c.zp), RingHom.comp_apply]
  kerW n S _ π k z := by
    have k' : ∀ x, π x = 0 ↔ (p : WittVector p c.T) ^ n ∣ x := fun x => by
      rw [← RingHom.mem_ker, k, mem_span_singleton]
    have s : Sep π z := fun e i j _ h => or_iff_not_imp_left.2 fun ne => by
      obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]
      refine c.pow_dvd_int_of_pow_dvd_teichmuller_mul ne n _ ((k' _).1 ?_)
      simp only [map_mul, map_intCast] at h ⊢
      push_cast; linear_combination -h
    refine ⟨s.inj, fun y => ⟨fun h => s.ex fun q => ?_, fun ⟨f, h⟩ => Near.ext (π := π) fun q => ?_⟩⟩
    · obtain ⟨e, he, m, b⟩ := c.exists_int_locally_of_frobenius_fixed_mod_pow q n y ((k' _).1 (by rw [map_sub, h, sub_self]))
      have := (k' _).2 b
      simp only [map_mul, map_sub, map_intCast] at this
      exact ⟨m, .of he (by rw [map_intCast]; linear_combination this)⟩
    · obtain ⟨e, h1, h2, b⟩ := lc_spec π z f q
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (f q)
      rw [h, ← hm, map_intCast] at b
      have a := map_dvd c.Φ ((k' (c.tm e * (y - m))).1 (by
        simp only [map_mul, map_sub, map_intCast]; linear_combination b))
      simp only [map_mul, map_sub, map_pow, map_natCast, map_intCast, c.frobenius_teichmuller₅,
        h1.pow_eq hp.out.ne_zero] at a
      have := (k' _).2 a
      simp only [map_mul, map_sub, map_intCast] at this
      exact ⟨e, h1, h2, by linear_combination this - b⟩
end
end PerfectRingCohomology
end
section

open Ideal Polynomial PadicHodge CategoryTheory WittVector

namespace PerfectRingCohomology
noncomputable section
open U
variable {p : ℕ} [hp : Fact p.Prime]
theorem U.dvd_piece {R S : Type} [CommRing R] [CommRing S] {π : R →+* S} {e : R}
    (he : IsIdempotentElem e) (s : Function.Surjective π) (k : RingHom.ker π = span {e}) {a b : R}
    (h : π a ∣ π b) : a ∣ (1 - e) * b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c, rfl⟩ := s c
  obtain ⟨y, hy⟩ := mem_span_singleton.1 (k ▸ show b - a * c ∈ RingHom.ker π by
    rw [RingHom.mem_ker, map_sub, hc, map_mul, sub_self])
  exact ⟨(1 - e) * c, by linear_combination (1 - e) * hy - y * he.eq⟩
theorem IsAdicTotallyDisconnectedClosed.quot {R S : Type} [CommRing R] [CommRing S] {w : R} (h : IsAdicTotallyDisconnectedClosed w) (π : R →+* S) {e : R}
    (he : IsIdempotentElem e) (s : Function.Surjective π) (k : RingHom.ker π = span {e}) :
    IsAdicTotallyDisconnectedClosed (π w) := by
  have z : π e = 0 := by rw [← RingHom.mem_ker, k]; exact mem_span_singleton_self _
  have o : ∀ x, π ((1 - e) * x) = π x := fun x => by simp [z]
  have := h.cpl
  refine ⟨complete_of _ (fun x hx => ?_) fun x hx => ?_, ⟨fun x hx => ?_, fun f g n hg => ?_⟩,
    AbsolutelyIntegrallyClosed.quot h.aic π s⟩
  · obtain ⟨x, rfl⟩ := s x
    simp only [span_singleton_pow, mem_span_singleton, ← map_pow] at hx
    rw [← o, haus_dvd w fun n => dvd_piece he s k (hx n), map_zero]
  · choose y hy using fun n => s (x n)
    simp only [span_singleton_pow, mem_span_singleton, ← map_pow, ← hy, ← map_sub] at hx ⊢
    obtain ⟨L, hL⟩ := prec_dvd w (fun n => (1 - e) * y n) fun n => by
      rw [← mul_sub]; exact dvd_piece he s k (by
        rw [map_sub, dvd_sub_comm, ← map_sub]; exact hx n _ n.le_succ)
    exact ⟨π L, fun n => by
      have := map_dvd π (hL n)
      rwa [map_sub, o, dvd_sub_comm] at this⟩
  · obtain ⟨x, rfl⟩ := s x
    have := dvd_piece he s k (a := 0) (b := w * x) (by rw [map_mul, hx, map_zero])
    rw [← o, h.td.1 ((1 - e) * x) (by linear_combination zero_dvd_iff.1 this), map_zero]
  · obtain ⟨f, rfl⟩ := s f
    obtain ⟨g, rfl⟩ := s g
    obtain ⟨c, hc⟩ := dvd_piece he s k (a := g) (b := w ^ n) (by rwa [map_pow])
    obtain ⟨ε, h1, h2, h3⟩ := h.td.2 f ((1 - e) * g + e) n ⟨(1 - e) * c + e * w ^ n, by
      linear_combination (1 - e) * hc + (c + g * w ^ n - 2 * w ^ n - g * c) * he.eq⟩
    exact ⟨π ε, h1.map _, by simpa [z] using map_dvd π h2, by simpa [z] using map_dvd π h3⟩
theorem IsAdicTotallyDisconnectedClosed.pi {R J : Type} {S : J → Type} [CommRing R] [∀ j, CommRing (S j)] {w : R}
    (π : ∀ j, R →+* S j) (b : Function.Bijective fun x j => π j x) (h : ∀ j, IsAdicTotallyDisconnectedClosed (π j w)) : IsAdicTotallyDisconnectedClosed w := by
  have z : ∀ {x y}, (∀ j, π j x = π j y) → x = y := fun hx => b.1 (funext hx)
  have s : ∀ y : ∀ j, S j, ∃ x, ∀ j, π j x = y j := fun y => (b.2 y).imp fun _ => congrFun
  have d : ∀ {x y}, (∀ j, π j x ∣ π j y) → x ∣ y := fun hx => by
    choose c hc using hx
    obtain ⟨c, hc'⟩ := s c
    exact ⟨c, z fun j => by rw [hc, map_mul, hc']⟩
  refine ⟨complete_of _ (fun x hx => z fun j => ?_) fun x hx => ?_,
    ⟨fun x hx => z fun j => ?_, fun f g n hg => ?_⟩, fun P m hd => ?_⟩
  · simp only [span_singleton_pow, mem_span_singleton] at hx
    have := (h j).cpl
    rw [map_zero]; exact haus_dvd (π j w) fun n => by simpa using map_dvd (π j) (hx n)
  · simp only [span_singleton_pow, mem_span_singleton] at hx ⊢
    choose L hL using fun j => have := (h j).cpl; prec_dvd (π j w) (fun n => π j (x n)) fun n => by
      rw [dvd_sub_comm]; simpa using map_dvd (π j) (hx n _ n.le_succ)
    obtain ⟨L, e⟩ := s L
    exact ⟨L, fun n => d fun j => by rw [map_pow, map_sub, e, dvd_sub_comm]; exact hL j n⟩
  · rw [map_zero]; exact (h j).td.1 _ (by rw [← map_mul, hx, map_zero])
  · choose e h1 h2 h3 using fun j => (h j).td.2 (π j f) (π j g) n (by simpa using map_dvd (π j) hg)
    obtain ⟨e, he⟩ := s e
    exact ⟨e, z fun j => by rw [map_mul, he, (h1 j).eq], d fun j => by simpa [he] using h2 j,
      d fun j => by simpa [he] using h3 j⟩
  · have : ∀ j, ∃ x, (P.map (π j)).IsRoot x := fun j => by
      rcases subsingleton_or_nontrivial (S j) with _ | _
      · exact ⟨0, Subsingleton.elim _ _⟩
      · exact (h j).aic _ (m.map _) (by rwa [m.natDegree_map])
    choose x hx using this
    obtain ⟨x, e⟩ := s x
    exact ⟨x, z fun j => by
      rw [map_zero, ← eval₂_at_apply, ← Polynomial.eval_map, e]; exact hx j⟩
theorem IsAdicTotallyDisconnectedClosed.tp {B : Pf p} (h : IsAdicTotallyDisconnectedClosed B.t) : B.IsCompleteTotallyDisconnectedAIC := ⟨B.htI ▸ h.cpl, h.td, h.aic⟩
theorem Pf.Hom.map_t {B C : Pf p} (f : B ⟶ C) : f.f B.t = C.t := RingHom.congr_fun f.hs _
def Pf.quo (B : Pf p) {e : B.T} (he : IsIdempotentElem e) : Pf p where
  T := B.T ⧸ span {e}
  s := (Ideal.Quotient.mk _).comp B.s
  perf := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      have a := map_dvd (B.rt 1) (mem_span_singleton.1 (Ideal.Quotient.eq.1
        (show Ideal.Quotient.mk (span {e}) (x ^ p) = Ideal.Quotient.mk _ (y ^ p) from h)))
      have r := B.iterateRoot_of_pow 1
      simp only [pow_one] at r
      rw [map_sub, r, r, ← he.pow_eq hp.out.ne_zero, r] at a
      exact Ideal.Quotient.eq.2 (mem_span_singleton.2 a)
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := B.perf.2 x
      exact ⟨Ideal.Quotient.mk _ y, rfl⟩
  tI := _
  htI := rfl
def Pf.prod {J : Type} (B : J → Pf p) : Pf p where
  T := ∀ j, (B j).T
  s := RingHom.pi fun j => (B j).s
  perf := Function.Bijective.piMap fun j => (B j).perf
  tI := _
  htI := rfl
theorem PerfectTestObject.hom_ker {c c' : PerfectTestObject p} (a : c ⟶ c') {x : c.A} {y : c.T} {z : c.A} (h : a.g x = 0)
    (e : x = c.sh y + p * z) : c'.t ∣ a.f.f y := by
  have := congrArg a.g e
  rw [h, map_add, PerfectTestObject.hom_sh, map_mul, map_natCast] at this
  simpa using (c'.p_dvd_sh (b := 0)).1 ⟨-a.g z, by rw [c'.sh_zero]; linear_combination -this⟩
theorem piece : T.Piece p where
  tp B C f e he s k h := IsAdicTotallyDisconnectedClosed.tp (f.map_t ▸ h.tz.quot f.f he s k)
  pi J B C f b h := IsAdicTotallyDisconnectedClosed.tp (IsAdicTotallyDisconnectedClosed.pi (fun j => (f j).f) b fun j => (f j).map_t ▸ (h j).tz)
  ob c e he := by
    obtain ⟨C, f, s, k⟩ : ∃ (C : Pf p) (f : c.toPf ⟶ C), Function.Surjective f.f ∧
        RingHom.ker f.f = span {1 - e} :=
      ⟨c.quo he.one_sub, ⟨Ideal.Quotient.mk _, rfl⟩, Ideal.Quotient.mk_surjective, mk_ker⟩
    obtain ⟨c', rfl⟩ := untilt C (IsAdicTotallyDisconnectedClosed.tp (f.map_t ▸ c.tp.tz.quot f.f he.one_sub s k))
    obtain ⟨a, rfl, -⟩ := c.full c' f
    have o : a.g (c.sh e) = 1 := by
      have : a.f.f (1 - e) = 0 := by rw [← RingHom.mem_ker, k]; exact mem_span_singleton_self _
      rw [map_sub, map_one, sub_eq_zero] at this
      rw [PerfectTestObject.hom_sh, ← this, map_one]
    refine ⟨c', a, s, k, fun y => ?_, le_antisymm (fun x hx => ?_) ?_, fun d b hb => ?_⟩
    · obtain ⟨y, rfl⟩ := (basic c').sh_surj y
      obtain ⟨y, rfl⟩ := s y
      exact ⟨_, PerfectTestObject.hom_sh a y⟩
    · have : ∀ n x, a.g x = 0 → (p : c.A) ^ n ∣ c.sh e * x := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          intro x hx
          obtain ⟨y, z, h⟩ := c.split x
          have d := dvd_piece he.one_sub s k (a.f.map_t ▸ PerfectTestObject.hom_ker a hx h)
          obtain ⟨v, hv⟩ := (c.p_dvd_sh (a := e * y) (b := 0)).2 (by simpa using d)
          rw [c.sh_zero, map_mul] at hv
          have h2 : c.sh e * x = p * (v + c.sh e * z) := by linear_combination c.sh e * h + hv
          obtain ⟨u, hu⟩ := ih (v + c.sh e * z) (c'.nzd _ (by
            rw [← map_natCast a.g, ← map_mul, ← h2, map_mul, hx, mul_zero]))
          exact ⟨u, by linear_combination p * hu + c.sh e * h2 - x * (he.map c.sh).eq⟩
      exact mem_span_singleton.2 ⟨x, by linear_combination c.haus _ fun n => this n x hx⟩
    · rw [span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, o, map_one, sub_self]
    · let g := a.f.f.liftOfSurjective s ⟨b.f.f, by
        rw [k, span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, hb, map_one, sub_self]⟩
      have hg : g.comp a.f.f = b.f.f := RingHom.liftOfSurjective_comp _ _ _
      obtain ⟨b', h, -⟩ := c'.full d ⟨g, by rw [← a.f.hs, ← RingHom.comp_assoc, hg, b.f.hs]⟩
      have h1 : a ≫ b' = b := PerfectTestObject.hom_ext (Pf.Hom.ext (show b'.f.f.comp _ = _ by rw [h]; exact hg))
      refine ⟨b', h1, fun y hy => PerfectTestObject.hom_ext (Pf.Hom.ext (RingHom.ext fun x => ?_))⟩
      obtain ⟨x, rfl⟩ := s x
      exact congrArg (fun k : c ⟶ d => k.f.f x) (hy.trans h1.symm)
  existsCommonSource J c := by
    obtain ⟨C, f, s⟩ : ∃ (C : Pf p) (f : ∀ j, C ⟶ (c j).toPf),
        Function.Bijective fun x j => (f j).f x :=
      ⟨Pf.prod fun j => (c j).toPf, fun j => ⟨Pi.evalRingHom _ j, rfl⟩, Function.bijective_id⟩
    obtain ⟨c₀, rfl⟩ := untilt C
      (IsAdicTotallyDisconnectedClosed.tp (IsAdicTotallyDisconnectedClosed.pi (fun j => (f j).f) s fun j => (f j).map_t ▸ (c j).tp.tz))
    choose a ha using fun j => (c₀.full (c j) (f j)).exists
    obtain rfl : (fun j => (a j).f) = f := funext ha
    let E := RingEquiv.ofBijective (RingHom.pi fun j => (a j).f.f) s
    refine ⟨c₀, a, s, ⟨(injective_iff_map_eq_zero (RingHom.pi fun j => (a j).g)).2 fun x hx => ?_,
      fun y => ?_⟩, fun d b => ?_⟩
    · have : ∀ n x, (∀ j, (a j).g x = 0) → (p : c₀.A) ^ n ∣ x := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          intro x hx
          obtain ⟨y, z, h⟩ := c₀.split x
          choose w hw using fun j => PerfectTestObject.hom_ker (a j) (hx j) h
          obtain ⟨w, rfl⟩ := s.2 w
          obtain ⟨v, hv⟩ := (c₀.p_dvd_sh (a := y) (b := 0)).2 ⟨w, s.1 (funext fun j => by
            simp only [sub_zero, map_mul, Pf.Hom.map_t, hw])⟩
          rw [c₀.sh_zero] at hv
          have h2 : x = p * (v + z) := by linear_combination h + hv
          obtain ⟨u, hu⟩ := ih (v + z) fun j => (c j).nzd _ (by
            rw [← map_natCast (a j).g, ← map_mul, ← h2, hx])
          exact ⟨u, by linear_combination p * hu + h2⟩
      exact c₀.haus _ fun n => this n x (congrFun hx)
    · choose τ hτ using fun j => (basic (c j)).sh_surj (y j)
      obtain ⟨τ, rfl⟩ := s.2 τ
      exact ⟨c₀.sh τ, funext fun j => (PerfectTestObject.hom_sh _ _).trans (hτ j)⟩
    · obtain ⟨b', h, -⟩ := d.full c₀ ⟨E.symm.toRingHom.comp (RingHom.pi fun j => (b j).f.f),
        RingHom.ext fun x => E.symm_apply_eq.2 (funext fun j =>
          (RingHom.congr_fun (b j).f.hs x).trans (RingHom.congr_fun (a j).f.hs x).symm)⟩
      have h1 : ∀ j, b' ≫ a j = b j := fun j => PerfectTestObject.hom_ext (Pf.Hom.ext (RingHom.ext fun x => by
        change (a j).f.f (b'.f.f x) = _
        rw [h]; exact congrFun (E.apply_symm_apply _) j))
      exact ⟨b', h1, fun y hy => PerfectTestObject.hom_ext (Pf.Hom.ext (RingHom.ext fun x => s.1 (funext fun j =>
        congrArg (fun k : d ⟶ c j => k.f.f x) ((hy j).trans (h1 j).symm))))⟩
end
end PerfectRingCohomology
end
