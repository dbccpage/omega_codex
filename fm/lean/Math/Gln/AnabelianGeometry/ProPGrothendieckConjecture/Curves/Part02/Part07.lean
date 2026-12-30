import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
theorem c3_per {M : Type} [AddCommGroup M] {f : ℕ → M} {q : ℕ} (h : ∀ j, f (q + j) = f j) (n : ℕ) : ∑ j ∈ Finset.range q, f (j + n) = ∑ j ∈ Finset.range q, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (Finset.sum_range_succ' (fun j => f (j + n)) q).symm.trans (Finset.sum_range_succ _ q)
    rw [h, zero_add, add_left_inj, ih] at this
    exact .trans (Finset.sum_congr rfl fun j _ => by rw [add_right_comm, add_assoc]) this
theorem c3_root {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F} {W : ValuationSubring F} (H : dsW v D L y W)
    (ur : ∀ V t, IsPlaceTrivialOnConstants (Qb p) V → IsParameterAt L V t → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation t) {q : ℕ} (q0 : q ≠ 0) {a : F} (a0 : a ≠ 0) (m : a ^ q ∈ L) :
    ∃ g ∈ L, (g * a) ^ q ∈ chartLocalRing L y W ∧ W.valuation ((g * a) ^ q - 1) < 1 := by
  obtain ⟨s, hs, hu⟩ := H.par
  have k : ∀ n (a : F), a ^ q ∈ chartLocalRing L y W → v (a ^ q) = 1 → W.valuation s ^ n ≤ W.valuation (a ^ q) → ∃ g ∈ L, (g * a) ^ q ∈ chartLocalRing L y W ∧ W.valuation ((g * a) ^ q - 1) < 1 := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro a m a1 hn
    obtain l | l := ((W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_localRing m)).eq_or_lt
    · obtain ⟨c, e⟩ := H.val m
      have c1 : ‖c.1‖ = 1 := by rw [← H.hc]; exact abv_eq_one_of_valuation_eq_one H.pt ((W.valuation.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, l])).trans l)
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c.1⁻¹ (Nat.pos_of_ne_zero q0)
      have i : ‖c.1⁻¹‖ ≤ 1 := by simp [c1]
      refine ⟨_, L.algebraMap_mem b, ?_⟩
      rw [mul_pow, ← map_pow, hb]
      refine ⟨mul_mem ((chartLocalRing L y W).algebraMap_mem ⟨_, i⟩) m, (congrArg _ ?_).trans_lt (valuation_mul_lt_one_of_lt_one_of_mem e (H.pt.2.2.1 _ i))⟩
      rw [sub_mul, mul_comm, show algebraMap _ F c = algebraMap _ F c.1 from rfl, ← map_mul, mul_inv_cancel₀ (norm_ne_zero_iff.1 (c1 ▸ one_ne_zero)), map_one]
    obtain ⟨V, pl, hV, l'⟩ := H.exists_place_containing_chartLocalRing m a1 l
    obtain ⟨c, hc⟩ := H.sz pl hV hs
    have c1 := (H.loc pl hV hs hc).2 hu.2.1
    have ut := H.unc hu c1
    have uV := H.unV hs hu pl hV hc
    have mt := sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)
    have wt := H.cs c1 (H.un1 hu)
    change s - algebraMap _ F c ∈ _ at mt
    generalize s - algebraMap _ F c = t at *
    have t1 := H.un1 ut
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (t1 ▸ one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    have y1 := ur V t pl uV a (by rwa [map_pow, pow_lt_one_iff q0] at l')
    have : ∀ k ≤ q, a ^ q / t ^ k ∈ chartLocalRing L y W := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        obtain ⟨d, b, mb, e⟩ := H.star mt ut (i (by omega))
        have : d.1 = 0 := value_unique_of_Pl pl (a := a ^ q / t ^ k) ((congrArg _ (sub_eq_iff_eq_add'.2 e)).trans_lt (valuation_mul_lt_one_of_lt_one_of_mem hc (hV b mb))) (by
          rw [map_zero, sub_zero, map_div₀, map_pow V.valuation t, div_lt_one₀ (pow_pos t2 _), map_pow]
          exact (pow_le_pow_left' y1 q).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 hc l))
        rwa [pow_succ, ← div_div, e, show algebraMap _ F d = algebraMap _ F d.1 from rfl, this, map_zero, zero_add, mul_div_cancel_left₀ _ t0]
    have w0 := H.w0 hu
    obtain _ | n := n
    · exact absurd l (not_lt.2 (by simpa using hn))
    obtain ⟨g, mg, o⟩ := ih n n.lt_succ_self (a / t) (div_pow a t q ▸ this q le_rfl) (by simp only [div_pow, map_div₀, a1, map_pow v t, t1, one_pow, div_one]) (by
      rw [div_pow, map_div₀, map_pow W.valuation t, wt, le_div_iff₀ (pow_pos w0 _), ← pow_add]
      exact (pow_le_pow_right_of_le_one' hu.2.1.le (by omega)).trans hn)
    exact ⟨g / t, div_mem mg ut.1, by rwa [div_mul_eq_mul_div, mul_div_assoc]⟩
  obtain ⟨c, -, -, c1⟩ := H.nrm' m (pow_ne_zero q a0)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero q0)
  obtain ⟨r, r1, r2⟩ := H.den (L.smul_mem m) c1.le
  have e : (b • r * a) ^ q = r ^ (q - 1) * (r * c⁻¹ • a ^ q) := by rw [mul_pow, smul_pow, hb, ← mul_assoc, pow_sub_one_mul q0, smul_mul_assoc, mul_smul_comm]
  have m' : (b • r * a) ^ q ∈ chartLocalRing L y W := e ▸ mul_mem (pow_mem (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator r1)) _) (mem_chartLocalRing_of_mem_dsB r2)
  have a1 : v ((b • r * a) ^ q) = 1 := by rw [e, map_mul, map_mul, map_pow, c1, H.vD r1, one_pow, one_mul, one_mul]
  obtain ⟨n, hn⟩ := H.ord hs hu m' a1
  obtain ⟨g, mg, o⟩ := k n _ m' a1 hn
  exact ⟨g * b • r, mul_mem mg (L.smul_mem (mem_field_of_mem_chartLocalRing (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator r1)))), by rwa [mul_assoc]⟩
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {W : ValuationSubring T.KK} {s y : T.KK} {I : Subgroup Y.Q} {R : Subring T.KK}
  {a u : T.KK} {k : ℕ} {ξ : Qb p} {T₀ : Y.Q} (z : IsPrimitiveRoot ξ (p ^ k)) (hu : ∀ d, ∃ n : ℕ, T.af d u = ξ ^ n • u) (t0 : T₀ ∈ I) (t1 : T.af T₀ u = ξ • u)
include t1 in
theorem act_generator_pow_eq_pow_smul₂ (j : ℕ) : T.af (T₀ ^ j) u = ξ ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, map_mul, RingAut.mul_apply, t1, fieldAction_smul, ih, smul_smul, pow_succ']
include z hu t0 t1
theorem trace_sum_fixed (f : ∀ d ∈ I, T.af d u = u → T.af d a = a) : ∀ d ∈ I, T.af d (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) a) = ∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) a := fun d o => by
  have key : ∀ d ∈ I, ∀ e ∈ I, T.af d u = T.af e u → T.af d a = T.af e a := fun d o e o' h => by
    have := f _ (mul_mem (inv_mem o') o) (by rw [map_mul, RingAut.mul_apply, h, map_inv]; exact (T.af e).symm_apply_apply u)
    rw [← congrArg (T.af e) this, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  obtain ⟨n, e⟩ := hu d
  rw [map_sum]
  refine .trans (Finset.sum_congr rfl fun j _ => ?_) (c3_per (f := fun j => T.af (T₀ ^ j) a) (fun j => key _ (pow_mem t0 _) _ (pow_mem t0 _) (by rw [act_generator_pow_eq_pow_smul₂ t1, act_generator_pow_eq_pow_smul₂ t1, pow_add, z.pow_eq_one, one_mul])) n)
  rw [← RingAut.mul_apply, ← map_mul]
  exact key _ (mul_mem o (pow_mem t0 _)) _ (pow_mem t0 _) (by rw [map_mul, RingAut.mul_apply, act_generator_pow_eq_pow_smul₂ t1, act_generator_pow_eq_pow_smul₂ t1, fieldAction_smul, e, smul_smul, pow_add])
omit hu t0 in
theorem c3_dec (u0 : u ≠ 0) : ∑ i ∈ Finset.range (p ^ k), (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) (a * u ^ i)) * u⁻¹ ^ i = (p ^ k : ℕ) * a := by
  have e : ∀ i j, T.af (T₀ ^ j) (a * u ^ i) * u⁻¹ ^ i = (ξ ^ j) ^ i • T.af (T₀ ^ j) a := fun i j => by
    rw [map_mul, map_pow (T.af _), act_generator_pow_eq_pow_smul₂ t1, smul_pow, mul_smul_comm, smul_mul_assoc, mul_assoc, ← mul_pow, mul_inv_cancel₀ u0, one_pow, mul_one]
  simp only [Finset.sum_mul, e]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos hp.out.pos k)) fun j m o => ?_]
  · simp
  rw [← Finset.sum_smul, geom_sum_eq (z.pow_ne_one_of_pos_of_lt o (Finset.mem_range.1 m)), pow_right_comm, z.pow_eq_one, one_pow, sub_self, zero_div, zero_smul]
theorem c3S.sr (H : c3S T v D x W s y I R) (m : u ∈ R) (m' : u⁻¹ ∈ R) (u0 : u ≠ 0) (U : c3U T D W s y (u ^ p ^ k - 1)) (h : a ∈ R) (f : ∀ d ∈ I, T.af d u = u → T.af d a = a) :
    ∃ (K : IntermediateField ℚ_[p] (Qb p)) (G : Set T.KK), FiniteDimensional ℚ_[p] K ∧ a ∈ G ∧ G ⊆ fractionsUnitDenominatorAt W R ∧ isClosedUnderDivisionWithRemainder (u - 1) (K : Set (Qb p)) G := by
  choose K G fd mG le g using fun i : Finset.range (p ^ k) => H.ser U (sum_mem fun j _ => H.st (T₀ ^ j) (mul_mem h (pow_mem m i.1))) (trace_sum_fixed z hu t0 t1 fun d o e => by rw [map_mul, map_pow, e, f d o e])
  let E := (⋃ i, G i) ∪ (algebraMap (Qb p) T.KK '' (⨆ i, K i : IntermediateField ℚ_[p] (Qb p)) ∪ {u, u⁻¹})
  have e1 : u ∈ Subring.closure E := Subring.subset_closure (.inr (.inr (.inl rfl)))
  have e2 : u⁻¹ ∈ Subring.closure E := Subring.subset_closure (.inr (.inr (.inr rfl)))
  have e3 : ∀ i, ∀ b ∈ G i, b ∈ Subring.closure E := fun i b o => Subring.subset_closure (.inl (Set.mem_iUnion.2 ⟨i, o⟩))
  refine ⟨⨆ i, K i, Subring.closure E, inferInstance, ?_, Subring.closure_le.2 ?_, c3_cl (⨆ i, K i).toSubfield (fun c o => .inr (.inl ⟨c, o, rfl⟩)) ?_⟩
  · have := mul_mem (Subring.subset_closure (s := E) (.inr (.inl ⟨_, inv_mem (natCast_mem _ (p ^ k)), rfl⟩))) (sum_mem (t := Finset.range (p ^ k))
      (f := fun i => (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) (a * u ^ i)) * u⁻¹ ^ i) fun i o => mul_mem (e3 _ _ (mG ⟨i, o⟩)) (pow_mem e2 i))
    rwa [c3_dec z t1 u0, ← map_natCast (algebraMap (Qb p) T.KK), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero k hp.out.ne_zero)), map_one, one_mul] at this
  · rintro b (o | ⟨c, -, rfl⟩ | rfl | rfl)
    exacts [let ⟨i, o⟩ := Set.mem_iUnion.1 o; le i o, mem_fractionsUnitDenominatorAt_of_mem (H.cR c), mem_fractionsUnitDenominatorAt_of_mem m, mem_fractionsUnitDenominatorAt_of_mem m']
  · rintro b (o | ⟨c, o, rfl⟩ | o | o)
    · obtain ⟨i, o⟩ := Set.mem_iUnion.1 o
      obtain ⟨c, mc, b', mb, e⟩ := g i b o
      exact ⟨c, le_iSup K i mc, _, mul_mem (sum_mem (t := Finset.range (p ^ k)) fun j _ => pow_mem e1 j) (e3 i b' mb), by rw [← mul_assoc, mul_geom_sum, ← e]⟩
    · exact ⟨c, o, 0, zero_mem _, by simp⟩
    · exact ⟨1, one_mem _, 1, one_mem _, by simp [o]⟩
    · exact ⟨1, one_mem _, _, neg_mem e2, by rw [o, map_one, mul_neg, sub_mul, mul_inv_cancel₀ u0]; ring⟩
end ProPGrothendieck.CurveTowers.C
