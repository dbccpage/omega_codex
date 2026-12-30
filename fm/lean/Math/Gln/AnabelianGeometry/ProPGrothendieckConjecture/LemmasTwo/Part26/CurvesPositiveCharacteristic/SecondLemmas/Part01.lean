import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem fg_and_trdeg_eq_one_of_genus {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] {M : IntermediateField k F} {n : ℕ} (g : IsFunctionFieldOfGenus k M n) : M.FG ∧ Algebra.trdeg k M = 1 := by
  obtain ⟨_, _, _, -⟩ := g
  have : Algebra.EssFiniteType k (RatFunc k) := fg_top_iff.1 (RatFunc.adjoin_X (K := k) ▸ fg_adjoin_of_finite (Set.finite_singleton _))
  have := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors (Polynomial k))
  refine ⟨essFiniteType_iff.1 (.comp k (RatFunc k) M), ?_⟩
  have a := lift_trdeg_add_eq k (RatFunc k) M
  have b := trdeg_add_eq k (Polynomial k) (A := RatFunc k)
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero (R := Polynomial k), add_zero] at b
  rw [← b, trdeg_eq_zero (R := RatFunc k)] at a
  simpa using a.symm
theorem u0_fd {k F : Type} [Field k] [Field F] [Algebra k F] {K M : IntermediateField k F} [al : Algebra.IsAlgebraic K F] (fg : M.FG) (h : K ≤ M) : FiniteDimensional K (extendScalars h) := by
  obtain ⟨s, hs⟩ := fg
  have fd : FiniteDimensional K (adjoin K (s : Set F)) := finiteDimensional_adjoin fun x _ => (al.1 x).isIntegral
  have lm : M ≤ (adjoin K (s : Set F)).restrictScalars k := hs ▸ adjoin_le_iff.2 (subset_adjoin K (s : Set F))
  have h3 : extendScalars h ≤ adjoin K (s : Set F) := lm
  exact FiniteDimensional.of_injective (inclusion h3).toLinearMap (inclusion_injective h3)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x : F}
theorem u0_C (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) L g) [Algebra.IsAlgebraic L F] (gd : Gd v D L x) : dsC v D L x := by
  have n := transcendental_chart_coordinate hv hc gd.1.1
  have d : Algebra.trdeg (Qb p) F = 1 := by rw [← trdeg_add_eq (Qb p) L, (fg_and_trdeg_eq_one_of_genus gn).2, trdeg_eq_zero, add_zero]
  have : Algebra.IsAlgebraic (Qb p)⟮x⟯ F := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero d _ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen _ x, fun o => n (isAlgebraic_iff.1 o :)⟩⟩)
  exact ⟨hv, hc, gd.1, gd.2.1 x (.inl rfl), u0_fd (fg_and_trdeg_eq_one_of_genus gn).1, this⟩
theorem u0_x (rd : ResidueNotPthPower v L x) (c : Qb p) : 1 ≤ v (x - algebraMap _ _ c) := by
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  rw [map_pow]
  exact rd.2.2 _ (IntermediateField.algebraMap_mem _ b)
theorem u0_val (C : dsC v D L x) {a : F} (a0 : a ≠ 0) : ∃ c : Qb p, c ≠ 0 ∧ v a = ‖c‖ := by
  have := C.alg
  refine H.hasValueOfConstant_of_isAlgebraic (y := x) ⟨⟨C.hv, C.hc⟩, fun c => le_antisymm ((s0_sub C.hv _ _).trans (max_le_max C.sm.1.2.1 (C.hc c).le)) (max_le (u0_x C.sm.1 c) ?_)⟩ a a0
  have := s0_sub C.hv x (x - algebraMap _ F c)
  rwa [sub_sub_cancel, C.hc, max_eq_right (C.sm.1.2.1.trans (u0_x C.sm.1 c))] at this
theorem u0_holds : U0 := by
  intro p hp F _ _ v D L _ hv hc g x gn ga _ gd σ S n le pn h a m
  by_contra ne
  obtain ⟨c, c0, e⟩ := u0_val (u0_C hv hc gn gd) (sub_ne_zero.2 ne)
  let d : L := algebraMap (Qb p) L c⁻¹
  obtain ⟨b, hb⟩ : ∃ b, b = d.1 * (σ a - a) := ⟨_, rfl⟩
  have b1 : v b = 1 := by
    rw [hb, map_mul, e, show v d.1 = ‖c⁻¹‖ from hc _, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 c0)]
  have k : ∀ i : ℕ, (σ ^ i) b ∈ S ∧ v (b - (σ ^ i) b) < 1 := fun i => by
    induction i with
    | zero => exact ⟨hb ▸ mul_mem (le d.2) (sub_mem (h a m).1 m), by simp⟩
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply]
      exact ⟨(h _ ih.1).1, et_tr hv ih.2 (by rw [v.map_sub]; exact (h _ ih.1).2.2 (et_int hv ih.2 b1.le))⟩
  have z : ∑ i ∈ Finset.range n, (σ ^ i) b = 0 := by
    have : ∀ i : ℕ, (σ ^ i) b = d.1 * ((σ ^ (i + 1)) a - (σ ^ i) a) := fun i => by
      rw [hb, map_mul, map_sub, pow_succ, AlgEquiv.mul_apply, show (σ ^ i) d.1 = d.1 from (σ ^ i).commutes d]
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_range_sub fun i => (σ ^ i) a, (h a m).2.1]
    simp
  have := abv_sum_lt_one_of_forall_lt_one hv (s := Finset.range n) fun i _ => (k i).2
  rw [Finset.sum_sub_distrib, z, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, b1, mul_one, ← map_natCast (algebraMap (Qb p) F), hc,
    ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 pn)] at this
  exact this.false
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
