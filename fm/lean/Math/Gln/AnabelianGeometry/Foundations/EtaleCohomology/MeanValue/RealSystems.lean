import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.MeanValue.FibreEigenvalueBound
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem drop (p : Ideal A) [p.IsPrime] {x : A} (hx : x ≠ 0) (hp : x ∈ p) {d : ℕ} (hd : Algebra.trdeg ka A = (d + 1 : ℕ)) : ∃ d' ≤ d, Algebra.trdeg ka (A ⧸ p) = d' := by
  have := (faithfulSMul_iff_algebraMap_injective ka (A ⧸ p)).2 (algebraMap ka (A ⧸ p)).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ka (A ⧸ p)
  choose y hy using fun i : s => Ideal.Quotient.mkₐ_surjective ka p i
  have e : Ideal.Quotient.mkₐ ka p ∘ y = Subtype.val := funext hy
  have h1 : AlgebraicIndependent ka y := .of_comp (Ideal.Quotient.mkₐ ka p) (e ▸ hs.1)
  have h2 := (AlgebraicIndependent.option_iff (a := x)).2 ⟨h1, fun h => by
    obtain ⟨⟨r, hr⟩, h0, h3⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨P, rfl⟩ := hr
    have : P = 0 := hs.1.eq_zero_of_aeval_eq_zero P (by
      rw [← e]
      exact (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (p.mem_of_dvd h3 hp)))
    exact h0 (Subtype.ext (by simp [this]))⟩
  have h3 := h2.cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg, hd] at h3
  obtain ⟨d', h⟩ := Cardinal.lt_aleph0.1 ((le_self_add.trans h3).trans_lt Cardinal.natCast_lt_aleph0)
  rw [h] at h3
  exact ⟨d', by norm_cast at h3; omega, h⟩
theorem small (hP : Pts) (hb : Base ka kb l) [Algebra.FiniteType ka A] {d : ℕ} (hd : Algebra.trdeg ka A = (d + 1 : ℕ)) {x : A} (hx : x ≠ 0) :
    ∃ C : ℕ, ∀ n, 1 ≤ n → ∀ T : Set (A →ₐ[ka] kb), (∀ z ∈ T, z x = 0 ∧ Rat n z) → T.ncard ≤ C * (Nat.card ka ^ n) ^ d := by
  have := Algebra.FiniteType.isNoetherianRing ka A
  have hq := q2 hb
  have key : ∀ S : Set (Ideal A), S.Finite → (∀ p ∈ S, p.IsPrime ∧ x ∈ p) → ∃ C : ℕ, ∀ n, 1 ≤ n → ∀ T : Set (A →ₐ[ka] kb),
      (∀ z ∈ T, (∃ p ∈ S, ∀ y ∈ p, z y = 0) ∧ Rat n z) → T.ncard ≤ C * (Nat.card ka ^ n) ^ d := fun S hS => by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨0, fun n _ T h => by rw [Set.eq_empty_of_forall_notMem (s := T) fun z hz => by simpa using (h z hz).1]; simp⟩
    | @insert p S _ _ ih =>
      intro h
      obtain ⟨C, hC⟩ := ih fun p hp => h p (Or.inr hp)
      obtain ⟨h1, h2⟩ := h p (Or.inl rfl)
      obtain ⟨d', h3, h4⟩ := drop p hx h2 hd
      obtain ⟨C', hC'⟩ := exists_ncard_rational_points_le hP hb h4
      refine ⟨C' + C, fun n hn T hT => ?_⟩
      obtain ⟨a1, a2⟩ := hC' n hn {z | Rat n z} fun _ h => h
      rw [← Set.inter_union_diff T {z | ∀ y ∈ p, z y = 0}, add_mul]
      refine (Set.ncard_union_le _ _).trans (add_le_add ?_ (hC n hn _ fun z hz => ⟨?_, (hT z hz.1).2⟩))
      · refine (Set.ncard_le_ncard (fun z hz => ?_) (a1.image fun z => z.comp (Ideal.Quotient.mkₐ ka p))).trans ((Set.ncard_image_le a1).trans (a2.trans ?_))
        · exact ⟨Ideal.Quotient.liftₐ p z hz.2, Ideal.Quotient.mk_surjective.forall.2 (hT z hz.1).2, AlgHom.ext fun _ => rfl⟩
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) h3)
      · obtain ⟨p', rfl | h, h'⟩ := (hT z hz.1).1
        exacts [absurd h' hz.2, ⟨p', h, h'⟩]
  obtain ⟨C, h⟩ := key _ (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {x})) fun p hp => ⟨hp.1.1, hp.1.2 (Ideal.mem_span_singleton_self x)⟩
  refine ⟨C, fun n hn T hT => h n hn T fun z hz => ⟨?_, (hT z hz).2⟩⟩
  have := RingHom.ker_isPrime z
  exact Ideal.exists_minimalPrimes_le (J := RingHom.ker z) ((Ideal.span_singleton_le_iff_mem _).2 (hT z hz).1)
theorem shrink (hP : Pts) (hb : Base ka kb l) [Algebra.FiniteType ka A] {d : ℕ} (hd : Algebra.trdeg ka A = (d + 1 : ℕ)) {a a' : A} (h : a ∣ a') (h0 : a' ≠ 0) {X : LadicGaloisSystem l A} {io}
    (hp : IsPureOfModulus ka kb X a io 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → ‖PointTraceSum ka kb a io X n - PointTraceSum ka kb a' io X n‖ ≤ C * (Nat.card ka ^ n) ^ d := by
  obtain ⟨C, hC⟩ := small hP hb hd h0
  obtain ⟨C', hC'⟩ := exists_ncard_rational_points_le hP hb hd
  refine ⟨C * X.d, by positivity, fun n hn => ?_⟩
  have hf := (hC' n hn (RationalPointsOfBasicOpen ka kb a n) fun _ h => h.2).1
  have hs : RationalPointsOfBasicOpen ka kb a' n ⊆ RationalPointsOfBasicOpen ka kb a n := fun z hz => ⟨fun e => hz.1 (eq_zero_of_zero_dvd (e ▸ _root_.map_dvd z h)), hz.2⟩
  rw [PointTraceSum, PointTraceSum, ← Set.union_diff_cancel hs, finsum_mem_union Set.disjoint_sdiff_right (hf.subset hs) hf.diff, add_sub_cancel_left]
  refine (fs_le hf.diff fun z hz => tr_le zero_le_one fun x hx => (hp.ev hn hz.1.1 x hx).trans_le (by simp)).trans ?_
  have : ((RationalPointsOfBasicOpen ka kb a n \ RationalPointsOfBasicOpen ka kb a' n).ncard : ℝ) ≤ C * (Nat.card ka ^ n) ^ d := by
    exact_mod_cast hC n hn (RationalPointsOfBasicOpen ka kb a n \ RationalPointsOfBasicOpen ka kb a' n) fun z hz => ⟨not_not.1 fun e => hz.2 ⟨e, hz.1.2⟩, hz.1.2⟩
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
def ts (L : List (LadicGaloisSystem l A)) (n : ℕ) (z : A →ₐ[ka] kb) : PadicAlgCl l := (L.map (·.tr n z)).sum
variable (ka kb) in
def HasRealTraces (L : List (LadicGaloisSystem l A)) (a : A) (io : PadicAlgCl l →+* ℂ) : Prop := ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (io (ts L n z)).im = 0
variable (ka kb l) in
def RealTraceSystemsProperty (a : A) : Prop := ∀ L : List (LadicGaloisSystem l A), (∀ T ∈ L, T.Simple ∧ T.Unr kb ka a) → ∃ a', a' ≠ 0 ∧ a ∣ a' ∧ ∀ io, HasRealTraces ka kb L a io → ∀ T ∈ L, ∃ s, 0 < s ∧ IsPureOfModulus ka kb T a' io s
theorem sum_get_tr_eq_ts (L : List (LadicGaloisSystem l A)) (n : ℕ) (z : A →ₐ[ka] kb) : ∑ i, (L.get i).tr n z = ts L n z := Fin.sum_univ_fun_getElem L (·.tr n z)
variable (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a)
include hP hb hN
theorem realTraceSystemsProperty_of_real (h : LocalSystemEquidistribution.Real) : RealTraceSystemsProperty ka kb l a := fun L hL => by
  have hq := q2 hb
  obtain ⟨a', h1, h2, h3⟩ := h ka kb l A a _ L.get hb hN fun i => hL _ (L.get_mem i)
  refine ⟨a', h1, h2, fun io H T hT => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hT
  obtain ⟨w, hw⟩ := h3 io (fun n hn z hz => by
    by_cases e : Rat n z
    · exact (congrArg (fun x => (io x).im) (sum_get_tr_eq_ts L n z)).trans (H n hn z ⟨hz, e⟩)
    · simp [LadicGaloisSystem.ev, show ¬ ∃ g, Frb z n g from fun ⟨_, h⟩ => e (rat_of_frb h)]) i
  exact ⟨_, by positivity, isPureOfModulus_of_pure hP hb (nice_dvd hN h2 h1) (unr_dvd (hL _ hT).2 h2) hw⟩
theorem traceSum_eq_trace_of_roots_eq {X : LadicGaloisSystem l A} {L : List (LadicGaloisSystem l A)} (hu : X.Unr kb ka a) (hL : ∀ T ∈ L, T.Unr kb ka a) (h : ∀ g, rt X g = (L.map (rt · g)).sum) {n z} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) :
    ts L n z = X.tr n z := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hz
  rw [LadicGaloisSystem.tr, ev_eq hP hb hN hu hz.1 hg, h, ts, List.map_congr_left (f := (·.tr n z)) fun T hT => congrArg Multiset.sum (ev_eq hP hb hN (hL T hT) hz.1 hg)]
  exact ((map_list_sum Multiset.sumAddMonoidHom _).trans (by simp [Function.comp_def])).symm
theorem exists_simple_list_traceSum_eq (Y : List (LadicGaloisSystem l A)) (hY : ∀ T ∈ Y, T.Unr kb ka a) : ∃ L : List (LadicGaloisSystem l A), (∀ T ∈ L, T.Simple ∧ T.Unr kb ka a) ∧ ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ts L n z = ts Y n z := by
  induction Y with
  | nil => exact ⟨[], by simp, fun _ _ _ => rfl⟩
  | cons X Y ih =>
    rw [List.forall_mem_cons] at hY
    obtain ⟨L, a1, a2⟩ := ih hY.2
    obtain ⟨L', b1, b2⟩ := cons X
    refine ⟨L' ++ L, List.forall_mem_append.2 ⟨fun T h => ⟨(b1 T h).1, (b1 T h).2.unr hY.1⟩, a1⟩, fun n z hz => ?_⟩
    have := traceSum_eq_trace_of_roots_eq hP hb hN hY.1 (fun T h => (b1 T h).2.unr hY.1) b2 hz
    have := a2 n z hz
    simp_all [ts]
theorem RealTraceSystemsProperty.cons (h : RealTraceSystemsProperty ka kb l a) (X : LadicGaloisSystem l A) (Y : List (LadicGaloisSystem l A)) (hX : X.Unr kb ka a) (hY : ∀ T ∈ Y, T.Unr kb ka a) : ∃ (a' : A) (L : List (LadicGaloisSystem l A)), a' ≠ 0 ∧ a ∣ a' ∧
    (∀ T ∈ L, T.Simple ∧ Ker X T) ∧ (∀ g x, x ∈ rt X g ↔ ∃ T ∈ L, x ∈ rt T g) ∧ ∀ io, HasRealTraces ka kb (X :: Y) a io → ∀ T ∈ L, ∃ s, 0 < s ∧ IsPureOfModulus ka kb T a' io s := by
  obtain ⟨L, a1, a2⟩ := exists_simple_list_traceSum_eq hP hb hN Y hY
  obtain ⟨L', b1, b2⟩ := GenericPurity.cons X
  obtain ⟨a', c1, c2, c3⟩ := h (L' ++ L) (List.forall_mem_append.2 ⟨fun T h => ⟨(b1 T h).1, (b1 T h).2.unr hX⟩, a1⟩)
  refine ⟨a', L', c1, c2, b1, fun g x => ?_, fun io H T hT => c3 io (fun n hn z hz => ?_) T (by simp [hT])⟩
  · rw [b2]; clear b1 b2 c3; induction L' <;> simp [*]
  · have h1 := traceSum_eq_trace_of_roots_eq hP hb hN hX (fun T h => (b1 T h).2.unr hX) b2 hz
    have h2 := a2 n z hz
    rw [← H n hn z hz]
    simp only [ts, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at *
    rw [h1, h2]
theorem rc_of (h : RealC) (ht : Algebra.trdeg ka A = 1) {X : LadicGaloisSystem l A} {Y : List (LadicGaloisSystem l A)} (hs : X.Simple) (hY : ∀ T ∈ X :: Y, T.Unr kb ka a) {io} (H : HasRealTraces ka kb (X :: Y) a io) :
    ∃ s, 0 < s ∧ IsPureOfModulus ka kb X a io s := by
  have hq := q2 hb
  rw [List.forall_mem_cons] at hY
  obtain ⟨L, a1, a2⟩ := exists_simple_list_traceSum_eq hP hb hN Y hY.2
  obtain ⟨w, hw⟩ := h ka kb l A a _ (X :: L).get io hb hN ht (fun i => List.forall_mem_cons.2 ⟨⟨hs, hY.1⟩, a1⟩ _ (List.get_mem _ i)) (fun n hn z hz => by
    have h2 := a2 n z hz
    rw [sum_get_tr_eq_ts, ← H n hn z hz]
    simp only [ts, List.map_cons, List.sum_cons] at *
    rw [h2]) ⟨0, by simp⟩
  exact ⟨_, by positivity, isPureOfModulus_of_pure hP hb hN hY.1 hw⟩
end PadicSections.G.FunctionFieldLanglands.GenericPurity
