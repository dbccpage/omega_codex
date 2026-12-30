import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.MeanValue.TraceBound
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime]
theorem mn (hP : Pts) (h1 : PushforwardRelDimOne) (hR : Res) (hRe : LocalSystemEquidistribution.Real) (hb : Base ka kb l) (io : PadicAlgCl l →+* ℂ) (d : ℕ) : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (P : LadicGaloisSystem l A),
    Nice ka A a → Algebra.trdeg ka A = d → P.Unr kb ka a → IsPureOfModulus ka kb P a io 1 → ∃ (c : ℕ) (C θ : ℝ), 1 ≤ c ∧ (∀ n, (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n)) ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n g, 1 ≤ n → Deg ka g n → ‖PointTraceSum ka kb a io P n - c * ((Nat.card ka : ℂ) ^ n) ^ d * io (ct (GeometricElements A) P g⁻¹)‖ ≤ C * ((Nat.card ka ^ n) ^ d * θ ^ n) := by
  have hq : (1 : ℝ) < Nat.card ka := by exact_mod_cast q2 hb
  induction d with
  | zero =>
    intro A _ _ _ a P hN hd hu _
    have := hN.2.1
    have := trdeg_eq_zero_iff.1 (by simpa using hd : Algebra.trdeg ka A = 0)
    have : Finite A := fin_alg hb
    obtain ⟨c, F, c1, c2, c3, c4, c5, -⟩ := fld (A := A) hP hb
    have : Finite (A →ₐ[ka] kb) := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite (A →ₐ[ka] kb)
    refine ⟨c, 0, 1 / 2, c1, fun n => ⟨by rintro ⟨m, rfl⟩; exact ⟨_, deg_pow c2 m⟩, fun ⟨g, h⟩ => c4 g n h⟩, le_rfl, by norm_num, by norm_num, fun n g _ h => ?_⟩
    rw [PointTraceSum, Set.eq_univ_of_forall (s := RationalPointsOfBasicOpen ka kb a n) fun u => ⟨fnz u hN.1, rat_of_frb (c5 g n u h)⟩, finsum_mem_univ, finsum_eq_sum_of_fintype,
      ct_eq_trace_of_trivial fun g hg => by rw [show g = 1 from AlgEquiv.ext fun x => by simpa using deg_all hb (deg0.2 hg) x, map_one]]
    simp [fun u => tr_eq hP hb hN hu (fnz u hN.1) (c5 g n u h), ← c3]
  | succ d ih =>
    intro A _ _ _ a P hN hd hu hp
    have := hN.2.1
    obtain ⟨a', _, A₀, e, a1, a2, a3, hF⟩ := fib_holds ka kb l A a d hb hN hd
    obtain ⟨r', h'⟩ := exists_isGaloisRestrictionAlong_localization_away (ka := ka) kb a2
    have hd' := (trdeg_localization_away₂ a2).trans hd
    have hv : IsScalarTower.toAlgHom ka A (Localization.Away a') a ∣ 1 := (_root_.map_dvd _ a1).trans (isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a'))
    have hu' := unr_dvd (h'.unr hu) hv
    have hp' := (h'.pu hp).dvd hv
    have e1 := sq_loc hP hb hN a1 a2 h' hu io
    have e2 := h'.ct (X := P)
    generalize pull P r' h'.cont = X at hu' hp' e1 e2
    have hF' := of_fibre_bound_trivial_system hF hu'
    obtain ⟨-, f1, f2, f3, -, f5, -⟩ := hF
    have := f2.2.1
    obtain ⟨r, h, hr⟩ := exists_isGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A₀ _) e f3 f5
    obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData hP h1 hF' h hr
    obtain ⟨b, t, b1, b2, t1, t2, b3⟩ := p.r1b hP h1 hR (fun a N => realTraceSystemsProperty_of_real hP hb N hRe) hF' h hr hd' hp'
    obtain ⟨c, C, θ, c1, c2, c3, c4, c5, c6⟩ := ih A₀ b p.R0 (nice_dvd p.nice b2 b1) a3 (unr_dvd p.u0 b2) ((p.pu hP hb h f2 one_pos hp').dvd b2)
    obtain ⟨C1, z1, s1⟩ := shrink hP hb hd a1 a2 hp
    obtain ⟨C2, z2, s2⟩ := shrink hP hb hd' (one_dvd b.1) (fun e => b1 (Subtype.ext e)) hp'
    obtain ⟨C3, s3⟩ := exists_ncard_rational_points_le hP hb a3
    obtain ⟨C4, s4⟩ := exists_ncard_rational_points_le hP hb hd'
    refine ⟨c, C1 + C2 + C + C3 * p.R1.d, max θ (t / Nat.card ka), c1, fun n => (c2 n).trans ?_, by positivity, lt_max_of_lt_left c4, max_lt c5 ((div_lt_one (by positivity)).2 t2), fun n g hn hg => ?_⟩
    · rw [h.surj.exists, h'.surj.exists]; exact exists_congr fun g => (h.deg g n).symm.trans (h'.deg g n)
    obtain ⟨g, rfl⟩ := h'.surj g
    have s5 := c6 n (r g) hn ((h.deg g n).1 ((h'.deg g n).2 hg))
    obtain ⟨hf, s3⟩ := s3 n hn (RationalPointsOfBasicOpen ka kb b n) fun _ h => h.2
    have s6 : ‖PointTraceSum ka kb b io p.R1 n‖ ≤ C3 * (Nat.card ka ^ n) ^ d * (p.R1.d * t ^ n) :=
      (fs_le hf (b3 n hn)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast s3) (by positivity))
    have e3 : PointTraceSum ka kb b.1 io X n = (Nat.card ka : ℂ) ^ n * PointTraceSum ka kb b io p.R0 n - PointTraceSum ka kb b io p.R1 n := by
      rw [PointTraceSum, sumFib (A := A₀) 1 n hf.toFinset _ (s4 n hn _ fun _ h => h.2).1 fun z => by
        rw [Set.Finite.mem_toFinset]; exact ⟨fun h => ⟨⟨by simp, h.2⟩, h.1, fun x => h.2 _⟩, fun h => ⟨h.2.1, h.1.2⟩⟩]
      simp only [PointTraceSum, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hz => ?_
      have := congrArg io (p.tr n hn u (mem_PQ_of_dvd b2 (hf.mem_toFinset.1 hz)))
      exact ((io.toAddMonoidHom.map_finsum_mem _ (s4 n hn _ fun _ h => h.2.1).1).symm.trans this).trans (by simp)
    rw [← map_inv, ← e2, p.ct h hr, map_inv]
    have s1 := s1 n hn
    have s2 := s2 n hn
    rw [e1, e3] at s2
    have i1 : θ ^ n ≤ max θ (t / Nat.card ka) ^ n := by gcongr; exact le_max_left _ _
    have i2 : t ^ n ≤ Nat.card ka ^ n * max θ (t / Nat.card ka) ^ n := by
      rw [← mul_pow]; gcongr; exact (div_le_iff₀' (by positivity)).1 (le_max_right _ _)
    have i3 := (one_le_pow₀ t1).trans i2
    generalize max θ (t / Nat.card ka) ^ n = w at i1 i2 i3
    have s7 := mul_le_mul_of_nonneg_left s5 (norm_nonneg ((Nat.card ka : ℂ) ^ n))
    rw [← norm_mul, norm_pow, Complex.norm_natCast] at s7
    refine le_trans (le_of_eq (congrArg norm (by ring))) ((norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le s1 s2) s7) s6).trans ?_)
    have hQ : (0 : ℝ) < Nat.card ka ^ n := by positivity
    generalize (Nat.card ka : ℝ) ^ n = Q at *
    have j1 := mul_le_mul_of_nonneg_left i3 (show 0 ≤ (C1 + C2) * Q ^ d by positivity)
    have j2 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ Q * C * Q ^ d by positivity)
    have j3 := mul_le_mul_of_nonneg_left i2 (show 0 ≤ C3 * p.R1.d * Q ^ d by positivity)
    rw [pow_succ]; linarith
end PadicSections.G.FunctionFieldLanglands.GenericPurity
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GenericPurity
theorem mean_of (hP : Pts) (h1 : PushforwardRelDimOne) (hR : Res) (hRe : Real) : Mean := by
  intro ka kb _ _ _ l _ A _ _ _ a d P io hb hN hd hu hp
  have hq : (1 : ℝ) < Nat.card ka := by exact_mod_cast q2 hb
  have hp : IsPureOfModulus ka kb P a io 1 := by simpa using isPureOfModulus_of_pure hP hb hN hu hp
  obtain ⟨c, C, θ, c1, c2, c3, c4, c5, c6⟩ := mn hP h1 hR hRe hb io d A a P hN hd hu hp
  obtain ⟨S, Q, x, bs, -⟩ := exists_extension_of_invariant_submodule (st_cofix_of_nl (Z := P) nl_ge)
  have := hN.2.1
  obtain ⟨m, hm, z, hz⟩ := pt_ex hb hN.1
  refine ⟨c, _, x.I, C, -Real.logb (Nat.card ka) θ, c1, fun n _ => c2 n, neg_pos.2 (Real.logb_neg hq c4 c5), (rowBasis_iff_linearIndependent_and_span_eq.1 bs).1, (rowBasis_iff_linearIndependent_and_span_eq.1 bs).2, fun n g Y hn hg e => ⟨fun y hy => ?_, ?_⟩⟩
  · obtain rfl : Y = GenericPurity.M S g⁻¹ := by rw [← x.s, ← M_eq, ← e, Matrix.mul_assoc, x.ii, Matrix.mul_one]
    obtain ⟨g', hg'⟩ := exists_frb_of_mem_PQ hP hb hN (mem_PQ_mul hz n)
    have e1 : GenericPurity.M S ((g ^ m)⁻¹ * g') = 1 := matrix_ext_vecMul fun v => bs.inj (by
      rw [vecMul_vecMul, x.hI, ← vecMul_vecMul, vecMul_one]
      exact mem_cofix_iff.1 ((bs.2 _).2 ⟨v, rfl⟩) _ (deg_geo (deg_pow hg m) (mul_comm m n ▸ deg_of_frb hP hb hN hz.1 hg')))
    have e2 : GenericPurity.M S (g⁻¹ ^ m) = GenericPurity.M S g'⁻¹ := by simpa [← map_mul] using congrArg (· * GenericPurity.M S g'⁻¹) e1
    have := hp _ (Nat.mul_pos hm hn) z hz.1 g' hg' (y ^ m) (by
      rw [x.rt, rt, ← e2, ← rt, system_eigenvalues_pow]; exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hy)))
    rwa [map_pow, norm_pow, one_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at this
  · have := c6 n g hn hg
    rw [show ct (GeometricElements A) P g⁻¹ = Y.trace from bs.tr e] at this
    rw [sub_neg_eq_add, Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.rpow_pow_comm (by positivity), Real.rpow_logb (by positivity) hq.ne' c4]
    exact this
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
