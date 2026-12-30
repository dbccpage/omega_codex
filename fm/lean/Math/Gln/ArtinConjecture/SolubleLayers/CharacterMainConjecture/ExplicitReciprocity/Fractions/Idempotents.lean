import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.CuttingSystem
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] {ι κ X Y V V' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace V] [TopologicalSpace V'] {D : Disc p ι X} {P f : ι → X → ℂ_[p]} {v : V → X}
  {Ψ Ψ' : V → ℂ_[p]} {e e' g u u' w w' : X → ℂ_[p]} {α : M p ι}

namespace ReciprocityFractions

section Algebra
variable {R C : Type} [CommRing R] [Nontrivial R] [CommRing C] {φ : R →+* C} (hφ : ∀ x, ∃ (k : ℕ) (r : R), p ^ k * x = φ r)
  {y : C} {n : ℕ} {r : R}
include hφ

open Polynomial in
theorem bounded (F : Polynomial R) (hF : F.Monic) (d : 0 < F.natDegree) (h : F.eval₂ φ y ^ (n + 1) = p * φ r) :
    ∃ S : Subring C, y ∈ S ∧ φ r ∈ S ∧ ∃ k : ℕ, ∀ x : S, ∃ r, p ^ k * x.1 = φ r := by
  let _ := φ.toAlgebra
  have : IsIntegral R y := .of_aeval_monic hF d.ne' (.of_pow n.succ_pos (by
    convert isIntegral_algebraMap (R := R) (A := C) (x := p * r) using 1
    rw [map_mul, map_natCast]; exact h))
  obtain ⟨s, hs⟩ := this.fg_adjoin_singleton
  choose k t ht using hφ
  refine ⟨(Algebra.adjoin R {y}).toSubring, Algebra.self_mem_adjoin_singleton R y, Subalgebra.algebraMap_mem _ r, s.sup k, ?_⟩
  have : Submodule.span R (s : Set C) ≤ (Algebra.linearMap R C).range.comap (LinearMap.mulLeft R (p ^ s.sup k : C)) :=
    Submodule.span_le.2 fun x hx => by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (s.le_sup (f := k) hx)
      refine ⟨p ^ j * t x, show φ _ = _ * x from ?_⟩
      simp [← ht, hj]; ring
  rw [hs] at this
  exact fun x => (this x.2).imp fun _ => Eq.symm

theorem almost_idem (h : (y ^ 2 - y) ^ (n + 1) = p * φ r) :
    ∃ m ≠ 0, ∃ r, ((1 - y ^ m) ^ m) ^ 2 - (1 - y ^ m) ^ m = p * φ r := by
  obtain ⟨S, hy, hr, k, hk⟩ := bounded hφ (y := y) (.X ^ 2 - .X) (by monicity!)
    (lt_of_lt_of_eq two_pos (.symm (by compute_degree!))) (by simpa using h)
  lift y to S using hy
  have : (p : S) ∣ (y ^ 2 - y) ^ (n + 1) := ⟨⟨_, hr⟩, Subtype.ext (by simpa using h)⟩
  have := pow_dvd_pow_of_dvd this (k + 1)
  rw [← pow_mul] at this
  refine ⟨(n + 1) * (k + 1), by positivity, ?_⟩
  generalize (n + 1) * (k + 1) = m at this
  obtain ⟨x, hx⟩ : (p : S) ^ (k + 1) ∣ (1 - (1 - y ^ m) ^ m) * (1 - y ^ m) ^ m := this.trans (by
    rw [show y ^ 2 - y = y * (y - 1) by ring, mul_pow]
    exact mul_dvd_mul (by simpa using one_sub_dvd_one_sub_pow (1 - y ^ m) m)
      (pow_dvd_pow_of_dvd (dvd_sub_comm.1 (sub_one_dvd_pow_sub_one y m)) m))
  obtain ⟨t, ht⟩ := hk x
  have := congrArg Subtype.val hx
  push_cast at this
  exact ⟨-t, by rw [map_neg, ← ht]; linear_combination -this⟩

theorem almost_one (h : (y - 1) ^ (n + 1) = p * φ r) (j : ℕ) : ∃ L > 0, ∀ m, ∃ r, y ^ (L * m) - 1 = p ^ j * φ r := by
  have hp : p.Prime := Fact.out
  obtain ⟨S, hy, hr, k, hk⟩ := bounded hφ (y := y) (.X - 1) (by monicity!)
    (lt_of_lt_of_eq one_pos (.symm (by compute_degree!))) (by simpa using h)
  lift y to S using hy
  have : (p : S) ∣ (y - 1) ^ (n + 1) := ⟨⟨_, hr⟩, Subtype.ext (by simpa using h)⟩
  obtain ⟨a, ha⟩ := this.trans (pow_dvd_pow _ (Nat.lt_pow_self hp.one_lt))
  obtain ⟨b, hb⟩ := exists_add_pow_prime_pow_eq hp (y - 1) 1 n
  rw [sub_add_cancel, ha, one_pow] at hb
  have := dvd_sub_pow_of_dvd_sub (p := p) (a := y ^ p ^ n) (b := 1) ⟨a + (y - 1) * b, by rw [hb]; ring⟩ (j + k)
  rw [one_pow, ← pow_mul, ← pow_add] at this
  refine ⟨p ^ (n + (j + k)), pow_pos hp.pos _, fun m => ?_⟩
  obtain ⟨x, hx⟩ := this.trans (sub_one_dvd_pow_sub_one _ m)
  obtain ⟨t, ht⟩ := hk x
  have := congrArg Subtype.val hx
  push_cast at this
  exact ⟨p * t, by rw [pow_mul, this, map_mul, map_natCast, ← ht]; ring⟩
end Algebra

theorem exists_quot (f : ι → X → ℂ_[p]) (hP : D.IsSys P) : ∃ (C : Type) (_ : CommRing C) (q : D.hol →+* C) (φ : D.int →+* C),
    (∀ x, ∃ (k : ℕ) (r : D.int), p ^ k * x = φ r) ∧
      ∀ g r (k : ℕ), q g = p ^ k * φ r ↔ g.1 - (p : ℂ_[p]) ^ k • r.1 ∈ D.ideal f ⊔ D.ideal P := by
  obtain ⟨C, _, q, s, hq⟩ : ∃ (C : Type) (_ : CommRing C) (q : D.hol →+* C), Function.Surjective q ∧
      ∀ a b, q a = q b ↔ a.1 - b.1 ∈ D.ideal f ⊔ D.ideal P :=
    ⟨_, _, Ideal.Quotient.mk (holomorphicIdeal (D.ideal f ⊔ D.ideal P)), Ideal.Quotient.mk_surjective, fun _ _ => Ideal.Quotient.eq⟩
  have m (k : ℕ) a : p ^ k * q a = q (p ^ k * a) := by simp
  refine ⟨C, ‹_›, q, q.comp (Subring.inclusion (holIn_mono le_top)), s.forall.2 fun g => ?_, fun g r k => ?_⟩
  · obtain ⟨k, r, hr, h⟩ := hP.exists_rem hP.1 g.2 fun a =>
      (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one p_lt).mul_const (D.coeff g a)).norm.eventually
        (eventually_le_nhds (b := 1) (by simp))).exists
    exact ⟨k, ⟨r, hr⟩, (m k g).trans ((hq _ _).2 (Submodule.mem_sup_right h))⟩
  · rw [RingHom.comp_apply, m, hq]; rfl

open Polynomial in
theorem hensel (r : D.int) : ∃ z ∈ D.hol, (∀ x, ‖z x‖ < 1) ∧ (1 + 4 * p * r.1) * (z ^ 2 - z) + p * r.1 = 0 := by
  obtain ⟨t, ht⟩ := (unit_int (4 * r)).exists_left_inv
  have (R : Type) [CommRing R] (I : Ideal R) [IsAdicComplete I R] (c : R) (hc : c ∈ I) : ∃ z ∈ I, z ^ 2 - z + c = 0 := by
    obtain ⟨z, h1, h2⟩ := HenselianRing.is_henselian (I := I) (.X ^ 2 - .X + .C c) (by monicity!) 0 (by simpa) (by simp)
    exact ⟨z, by simpa using h2, by simpa using h1⟩
  obtain ⟨z, hz, e⟩ := this _ (D.defIdeal (padicComplexIntegers₄ p)) (p * (r * t)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  have : (1 + 4 * p * r) * (z ^ 2 - z) + p * r = 0 := by linear_combination (1 + 4 * p * r) * e - p * r * ht
  exact ⟨z, mem_hol z.2, fun x => (mem_radical_iff z x).1 (Ideal.le_radical hz), congrArg Subtype.val this⟩

theorem uniform {G : V → ℂ_[p]} (hG : Continuous G) {K : Set V} (hK : IsCompact K) :
    ∃ N > 0, ∀ a ∈ K ∩ {a | ‖G a‖ = 1}, ‖G a ^ N - 1‖ < 1 := by
  have k {x : ℂ_[p]} (h : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 := by
    have : x ∈ padicComplexIntegers₄ p := by simpa only [sub_add_cancel] using add_mem (mem_integers_iff_norm_le_one₅.2 h.le) (one_mem _)
    rw [← geom_sum_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (mem_integers_iff_norm_le_one₅.1 (sum_mem fun i _ => pow_mem this i)) (norm_nonneg _) h
  refine (hK.inter_right (isClosed_eq hG.norm continuous_const)).induction_on
    (p := fun s => ∃ N > 0, ∀ a ∈ s, ‖G a ^ N - 1‖ < 1) ⟨1, by simp⟩ (fun s t st ⟨N, N0, h⟩ => ⟨N, N0, fun a ha => h a (st ha)⟩)
    (fun s t ⟨N, N0, h⟩ ⟨L, L0, h'⟩ => ⟨N * L, by positivity, ?_⟩) fun a ha => ?_
  · rintro a (ha | ha)
    · rw [pow_mul]; exact k (h a ha) _
    · rw [pow_mul']; exact k (h' a ha) _
  · obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (LF.tendsto_pow_factorial ha.2) 1 one_pos).exists
    exact ⟨{b | ‖G b ^ n.factorial - 1‖ < 1}, nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by rwa [dist_eq_norm] at hn)), _, n.factorial_pos, fun _ => id⟩

theorem pow_near_one (hv : D.IsZeros f v) (hP : D.IsSys P) (hg : g ∈ D.hol) (h : ∀ a, ‖g (v a)‖ = 1) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ r ∈ D.int, g ^ n.factorial - 1 - (p : ℂ_[p]) ^ j • r ∈ D.ideal f ⊔ D.ideal P := by
  obtain ⟨N, N0, hN⟩ := uniform (cont hv hg) (compact hv hP)
  obtain ⟨C, _, q, φ, hφ, hq⟩ := exists_quot f hP
  lift g to D.hol using hg
  obtain ⟨n, r, hr, e⟩ := pow_mem_pos hv hP (g ^ N - 1).2 fun a ha => hN a ⟨ha, h a⟩
  obtain ⟨L, L0, hL⟩ := almost_one hφ (y := q g ^ N)
    (by simpa using (hq ((g ^ N - 1) ^ (n + 1)) ⟨r, hr⟩ 1).2 (by rwa [pow_one])) j
  filter_upwards [eventually_ge_atTop (N * L)] with n hn
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (by positivity) hn
  obtain ⟨r, hr⟩ := hL m
  exact ⟨r, r.2, (hq (g ^ n.factorial - 1) r j).1 (by simp [← hr, hm, pow_mul])⟩

variable (D f) in
structure Idem (e : X → ℂ_[p]) : Prop where
  mem : e ∈ D.hol
  idem : e * (e - 1) ∈ D.ideal f
  supp : Supp D f e

theorem Idem.mul (h : Idem D f e) (h' : Idem D f e') : Idem D f (e * e') :=
  ⟨mul_mem h.1 h'.1, ofEq (add_mem (lmul (pow_mem h'.1 2) h.2) (lmul h.1 h'.2)) (by ring), h.3.mul h'.1⟩

theorem Idem.val (h : Idem D f e) (hv : D.IsZeros f v) (a : V) : e (v a) = 0 ∨ e (v a) = 1 := by
  simpa [sub_eq_zero] using vanish h.2 (hv.zero · a)

theorem Idem.clopen (h : Idem D f e) (hv : D.IsZeros f v) : IsClopen {a | e (v a) ≠ 0} := by
  refine ⟨?_, isOpen_ne_fun (cont hv h.1) continuous_const⟩
  convert isClosed_eq (cont hv h.1) (continuous_const (y := 1)) using 3 with a
  rcases h.val hv a with h | h <;> simp [h]

theorem Idem.isCompact (h : Idem D f e) (hv : D.IsZeros f v) : IsCompact {a | e (v a) ≠ 0} := by
  obtain ⟨P, hP, k⟩ := h.3
  exact (compact hv hP).of_isClosed_subset (h.clopen hv).1 fun a ha i => (mul_eq_zero.1 (vanish (k i) (hv.zero · a))).resolve_left ha

theorem idem_cut (hP : D.IsSys P) (h1 : e - 1 ∈ D.ideal P) (h : ∀ i, e * P i ∈ D.ideal f) : Idem D f e :=
  ⟨by simpa using add_mem (toHol h1 fun i => mem_hol (hP.1 i)) (one_mem _), kills h1 h, P, hP, h⟩

theorem separate (hv : D.IsZeros f v) (hg : g ∈ D.hol) (h : ∀ a, ‖g (v a)‖ ≤ 1) {a b : V} (ha : g (v a) = 0) (hb : g (v b) = 1) :
    ∃ e, Idem D f e ∧ e (v a) ≠ 0 ∧ e (v b) = 0 := by
  obtain ⟨P, k, hP, k1, kP, hS⟩ := cut hv (Set.toFinite {a, b}).isCompact
  obtain ⟨e, he, ea, eb, r, hr⟩ : ∃ e ∈ D.hol, e (v a) = 1 ∧ e (v b) = 0 ∧
      ∃ r : D.int, e ^ 2 - e - (p : ℂ_[p]) ^ 1 • r.1 ∈ D.ideal f ⊔ D.ideal P := by
    obtain ⟨N, N0, hN⟩ := uniform (cont hv hg) (compact hv hP)
    obtain ⟨C, _, q, φ, hφ, hq⟩ := exists_quot f hP
    lift g to D.hol using hg
    obtain ⟨n, r, hr, e⟩ := pow_mem_pos hv hP ((g ^ N) ^ 2 - g ^ N).2 fun a ha => by
      show ‖(g.1 (v a) ^ N) ^ 2 - g.1 (v a) ^ N‖ < 1
      rw [sq, ← mul_sub_one, norm_mul, norm_pow]
      rcases (h a).eq_or_lt with k | k
      · simpa [k] using hN a ⟨ha, k⟩
      · exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) k N0.ne')
          (mem_integers_iff_norm_le_one₅.1 (sub_mem (pow_mem (mem_integers_iff_norm_le_one₅.2 k.le) N) (one_mem _)))
    rw [← pow_one (p : ℂ_[p])] at e
    have := hq (((g ^ N) ^ 2 - g ^ N) ^ (n + 1)) ⟨r, hr⟩ 1
    obtain ⟨m, m0, r, hr⟩ := almost_idem hφ (y := q g ^ N) (by simpa only [q.map_pow, q.map_sub, pow_one] using this.2 e)
    let e := (1 - (g ^ N) ^ m) ^ m
    exact ⟨e, e.2, by simp [e, ha, N0.ne', m0], by simp [e, hb, m0], r, (hq (e ^ 2 - e) r 1).1 (by simpa only [e, q.map_pow, q.map_sub, q.map_one, pow_one] using hr)⟩
  obtain ⟨z, hz, z1, ez⟩ := hensel r
  have hk := idem_cut hP k1 kP
  obtain ⟨s, hs, t, ht, st⟩ := Submodule.mem_sup.1 hr
  rw [pow_one, Algebra.smul_def, map_natCast] at st
  have y : 1 - 2 * z ∈ D.hol := sub_mem (one_mem _) (mul_mem (ofNat_mem _ 2) hz)
  have E := add_mem (mul_mem he y) hz
  have I : Idem D f (k * (e * (1 - 2 * z) + z)) := ⟨mul_mem hk.1 E,
    ofEq (add_mem (lmul (pow_mem E 2) hk.2) (lmul (pow_mem y 2) (add_mem (lmul hk.1 hs) (kills ht kP))))
      (by linear_combination k * ez - k * (1 - 2 * z) ^ 2 * st), hk.3.mul E⟩
  have k1 c hc : k (v c) = 1 := sub_eq_zero.1 (vanish k1 (hS c hc))
  have z1 x (h : z x = 1) : False := by simpa [h] using z1 x
  refine ⟨_, I, fun h => z1 (v a) ?_, (I.val hv b).resolve_right fun h => z1 (v b) ?_⟩
  · simp [k1 a (by simp), ea] at h; linear_combination -h
  · simpa [k1 b (by simp), eb] using h

theorem basis (hv : D.IsZeros f v) {a : V} {W : Set V} (hW : IsOpen W) (ha : a ∈ W) :
    ∃ e, Idem D f e ∧ e (v a) ≠ 0 ∧ ∀ b, e (v b) ≠ 0 → b ∈ W := by
  let I := {e // Idem D f e ∧ e (v a) ≠ 0}
  have ne : Nonempty I := by
    obtain ⟨P, k, hP, k1, kP, hS⟩ := cut hv (isCompact_singleton (x := a))
    exact ⟨k, idem_cut hP k1 kP, ne_zero_of_eq_one (sub_eq_zero.1 (vanish k1 (hS a rfl)))⟩
  let Z := ⋂ e : I, {b | e.1 (v b) ≠ 0}
  have nb {W} (hW : IsOpen W) (h : Z ⊆ W) : ∃ e : I, {b | e.1 (v b) ≠ 0} ⊆ W :=
    exists_subset_nhds_of_isCompact' (fun e e' => ⟨⟨_, e.2.1.mul e'.2.1, mul_ne_zero e.2.2 e'.2.2⟩,
      fun _ => left_ne_zero_of_mul, fun _ => right_ne_zero_of_mul⟩) (fun e => e.2.1.isCompact hv) (fun e => (e.2.1.clopen hv).1)
      <| mem_nhdsSet_iff_forall.2 fun _ hx => hW.mem_nhds (h hx)
  have hZ : IsCompact Z := (ne.some.2.1.isCompact hv).of_isClosed_subset (isClosed_iInter fun e => (e.2.1.clopen hv).1)
    (Set.iInter_subset _ ne.some)
  have key {g} (hg : g ∈ D.hol) (ga : g (v a) = 0) {c} (hc : c ∈ Z) : g (v c) = 0 := by
    by_contra H
    obtain ⟨b, hb, mx⟩ := hZ.exists_isMaxOn ⟨c, hc⟩ (cont hv hg).norm.continuousOn
    have b0 : 0 < ‖g (v b)‖ := (norm_pos_iff.2 H).trans_le (mx hc)
    obtain ⟨e, he⟩ := nb ((IsUltrametricDist.isOpen_closedBall 0 b0.ne').preimage (cont hv hg))
      fun _ h => mem_closedBall_zero_iff.2 (mx h)
    have hb := Set.mem_iInter.1 hb
    obtain ⟨k, hk, ka, kb⟩ := separate hv (mul_mem e.2.1.1 (smul_mem_hol (g (v b))⁻¹ hg)) (fun x => by
        rcases e.2.1.val hv x with h | h
        · simp [h]
        · simpa [h, inv_mul_le_one₀ b0] using he (ne_zero_of_eq_one h))
      (a := a) (b := b) (by simp [ga]) (by simp [(e.2.1.val hv b).resolve_left (hb e), norm_pos_iff.1 b0])
    exact hb ⟨k, hk, ka⟩ kb
  obtain ⟨e, he⟩ := nb hW fun b hb => by
    rwa [show b = a from hv.inj (D.inj (funext fun i => AddChar.ext _ _ fun c =>
      sub_eq_zero.1 (key (sub_mem (T_mem i c) (cmem (D.T (v a) i c))) (sub_self _) hb)))]
  exact ⟨e, e.2.1, e.2.2, he⟩

theorem exists_idem (hv : D.IsZeros f v) {W : Set V} (hW : IsOpen W) (hc : IsCompact W) :
    ∃ e, Idem D f e ∧ (∀ a ∉ W, e (v a) = 0) ∧ ∀ a ∈ W, e (v a) = 1 := by
  refine hc.induction_on (p := fun s => ∃ e, Idem D f e ∧ (∀ a ∉ W, e (v a) = 0) ∧ ∀ a ∈ s, e (v a) = 1)
    ⟨0, ⟨zero_mem _, by simp, supp_zero⟩, by simp⟩ (fun s t st ⟨e, h, h0, h1⟩ => ⟨e, h, h0, fun a ha => h1 a (st ha)⟩)
    (fun s t ⟨e, h, h0, h1⟩ ⟨e', k, k0, k1⟩ => ?_) fun a ha => ?_
  · have m := sub_mem (one_mem _) h.1
    refine ⟨e + e' * (1 - e), ⟨add_mem h.1 (mul_mem k.1 m),
      ofEq (add_mem (lmul (pow_mem m 2) k.2) (lmul (sub_mem (one_mem _) k.1) h.2)) (by ring), h.3.add (k.3.mul m)⟩,
      fun a ha => by simp [h0 a ha, k0 a ha], ?_⟩
    rintro a (ha | ha)
    · simp [h1 a ha]
    · simp [k1 a ha]
  · obtain ⟨e, h, ea, k⟩ := basis hv hW ha
    exact ⟨_, nhdsWithin_le_nhds ((h.clopen hv).2.mem_nhds ea), e, h, fun b => not_imp_comm.1 (k b),
      fun b => (h.val hv b).resolve_left⟩

theorem weak (hv : D.IsZeros f v) (hP : D.IsSys P) {J : Submodule D.hol (X → ℂ_[p])} (hJ : D.ideal f ⊔ D.ideal P ≤ J)
    (h : ∀ a, (∀ i, P i (v a) = 0) → ∃ w ∈ D.hol, w ∈ J ∧ w (v a) ≠ 0) : 1 ∈ J := by
  obtain ⟨w, hw, wJ, w1⟩ := (compact hv hP).induction_on (p := fun s => ∃ w ∈ D.hol, w ∈ J ∧ ∀ a ∈ s, w (v a) = 1)
    ⟨0, by simp⟩ (fun s t st ⟨e, h, h0, h1⟩ => ⟨e, h, h0, fun a ha => h1 a (st ha)⟩)
    (fun s t ⟨e, h, h0, h1⟩ ⟨e', k, k0, k1⟩ => by
      have m := sub_mem (one_mem _) h
      refine ⟨_, add_mem h (mul_mem m k), add_mem h0 (lmul m k0), ?_⟩
      rintro a (ha | ha)
      · simp [h1 a ha]
      · simp [k1 a ha])
    fun a ha => by
      obtain ⟨w, hw, wJ, w1⟩ : ∃ w ∈ D.hol, w ∈ J ∧ w (v a) = 1 :=
        let ⟨w, hw, wJ, w0⟩ := h a ha; ⟨_, mul_mem (cmem (w (v a))⁻¹) hw, lmul (cmem _) wJ, inv_mul_cancel₀ w0⟩
      have m := sub_mem (one_mem _) hw
      obtain ⟨e, h, ea, k⟩ := basis hv (a := a) (isOpen_lt (cont hv m).norm (continuous_const (y := 1))) (by simp [w1])
      obtain ⟨t, ht, q⟩ := inv_small hv hP (mul_mem h.1 m) fun b _ => by
        rcases h.val hv b with h | h
        · simp [h]
        · simpa [h] using k b
      exact ⟨_, nhdsWithin_le_nhds ((h.clopen hv).2.mem_nhds ea), e, h.1, ofEq (add_mem (lmul h.1 (hJ q))
        (lmul ht (sub_mem (lmul (pow_mem h.1 2) wJ) (hJ (Submodule.mem_sup_left h.2))))) (by ring),
        fun b => (h.val hv b).resolve_left⟩
  obtain ⟨t, ht, q⟩ := inv_small hv hP (sub_mem (one_mem _) hw) fun a ha => by simp [w1 a ha]
  exact ofEq (add_mem (hJ q) (lmul ht wJ)) (by ring)

theorem combo {σ : Type} [Fintype σ] [DecidableEq σ] {F : σ → X → ℂ_[p]} (h : u ∈ D.ideal F) :
    ∃ g : σ → X → ℂ_[p], (∀ i, g i ∈ D.hol) ∧ u = ∑ i, g i * F i :=
  ind h (fun i => ⟨fun j => if j = i then 1 else 0, fun j => ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩, by simp⟩)
    ⟨0, by simp⟩ (fun _ _ ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a + b, fun i => add_mem (ha i) (hb i), by simp [h, k, add_mul, Finset.sum_add_distrib]⟩)
    fun a ha _ ⟨b, hb, k⟩ => ⟨_, fun i => mul_mem ha (hb i), by simp [k, Finset.mul_sum, mul_assoc]⟩

theorem invert (hv : D.IsZeros f v) (hP : D.IsSys P) (hw : w ∈ D.hol) (h : ∀ a, (∀ i, P i (v a) = 0) → w (v a) ≠ 0) :
    ∃ g ∈ D.hol, g * w - 1 ∈ D.ideal f ⊔ D.ideal P := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (weak hv hP (le_sup_left (b := D.ideal fun _ : Unit => w))
    fun a ha => ⟨w, hw, Submodule.mem_sup_right (gen (F := fun _ : Unit => w) ()), h a ha⟩)
  obtain ⟨g, hg, rfl⟩ := combo hb
  rw [Fintype.sum_unique] at e
  exact ⟨_, hg default, ofEq (neg_mem ha) (by linear_combination e)⟩

end ReciprocityFractions
end ArtinSoluble.C.Rec.Disc
