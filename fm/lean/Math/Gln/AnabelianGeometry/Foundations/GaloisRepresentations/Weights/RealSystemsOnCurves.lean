import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.ExteriorPowerWeights
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.TraceLinearity
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.RankOne.Determinant
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity.RealSystemRootBound
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter RealSheafWeights TraceLinearMaps
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem np0 (h1 : PushforwardRelDimOne) (hb : Base ka kb l) [IsIntegrallyClosed B] {b : B} (hN : Nice ka B b) (ht : Algebra.trdeg ka B = 1) {X : LadicGaloisSystem l B} (hu : X.Unr kb ka b) (io : PadicAlgCl l →+* ℂ)
    {g : FractionFieldGaloisGroup B} {N : ℕ} (N1 : 1 ≤ N) (hg : Deg ka g N) : ∃ T L : Multiset ℂ, (∀ m, 1 ≤ m → PointTraceSum ka kb b io X (N * m) = ps T m - ps L m) ∧ ∀ x ∈ T, ∃ y ∈ rt X g⁻¹, x = (Nat.card ka : ℂ) ^ N * io y := by
  have hP := pts_holds
  have := hN.2.1
  obtain ⟨A, e, a1, a2, a3, a4⟩ := FibrationArgument.const (ka := ka) (B := B)
  have := trdeg_eq_zero_iff.1 a2
  have : Finite A := fin_alg hb
  obtain ⟨r, h, hr⟩ := exists_isGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) e a3 a4
  obtain ⟨c, -, c1, -, c3, -, c5, -⟩ := fld (A := A) hP hb
  obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData hP h1 ⟨hb, a1, hN, a3, FibrationArgument.trdeg_subalgebra_eq_one_of_trdeg_succ A 0 (by simpa using a2) (by simpa using ht), a4, hu⟩ h hr
  have : Finite (A →ₐ[ka] kb) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (A →ₐ[ka] kb)
  obtain ⟨C, hC⟩ := exists_ncard_rational_points_le hP hb (d := 1) (by simpa using ht)
  refine ⟨c • ((rt p.R0 (r g)⁻¹).map io).map ((Nat.card ka : ℂ) ^ N * ·), c • (rt p.R1 (r g)⁻¹).map io, fun m hm => ?_, fun x hx => ?_⟩
  · rw [ps_nsmul, ps_nsmul, ps_smul, PointTraceSum, sumFib (A := A) b (N * m) Finset.univ _ (hC _ (Nat.mul_pos N1 hm) _ fun z hz => hz.2).1 (by simp), ← mul_sub, ← c3,
      Nat.card_eq_fintype_card (α := A →ₐ[ka] kb), ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u _ => ?_
    have u0 := fnz u p.nice.1
    have fr := c5 _ _ u ((h.deg _ _).1 hg)
    have := congrArg io (p.tr _ (Nat.mul_pos N1 hm) u (mem_PQ_mul ⟨u0, rat_of_frb fr⟩ m))
    rw [tr_pow hP hb p.nice p.u0 ⟨u0, rat_of_frb fr⟩, tr_pow hP hb p.nice p.u1 ⟨u0, rat_of_frb fr⟩, ev_eq hP hb p.nice p.u0 u0 fr, ev_eq hP hb p.nice p.u1 u0 fr] at this
    rw [ps_map, ps_map, ← pow_mul]
    exact ((io.toAddMonoidHom.map_finsum_mem _ (hC _ (Nat.mul_pos N1 hm) _ fun z hz => hz.2.1).1).symm.trans this).trans (by simp)
  · obtain ⟨_, hy0, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hx)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy0
    rw [← map_inv] at hy
    exact ⟨y, sub_root p.bs (p.eq _) hy, rfl⟩
variable (h1 : PushforwardRelDimOne) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) (ht : Algebra.trdeg ka A = 1) {X : LadicGaloisSystem l A} (hu : X.Unr kb ka a) (io : PadicAlgCl l →+* ℂ)
    {g : FractionFieldGaloisGroup A} {N : ℕ} (N1 : 1 ≤ N) (hg : Deg ka g N)
include h1 hb hN ht hu N1 hg
theorem np : ∃ T L : Multiset ℂ, (∀ m, 1 ≤ m → PointTraceSum ka kb a io X (N * m) = ps T m - ps L m) ∧ ∀ x ∈ T, ∃ y ∈ rt X g⁻¹, x = (Nat.card ka : ℂ) ^ N * io y := by
  have := dom hN.1
  have := hN.2.2
  obtain ⟨r, h⟩ := exists_isGaloisRestrictionAlong_localization_away (ka := ka) kb hN.1
  obtain ⟨g, rfl⟩ := h.surj g
  have hd : IsScalarTower.toAlgHom ka A (Localization.Away a) a ∣ 1 := isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a)
  have := np0 h1 hb (nice_loc hN) ((trdeg_localization_away₂ hN.1).trans ht) (unr_dvd (h.unr hu) hd) io N1 ((h.deg _ _).2 hg)
  simpa only [h.rt, sq_loc pts_holds hb hN dvd_rfl hN.1 h hu] using this
theorem rank (hr : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (‖io (X.tr n z)‖ : ℂ) = io (X.tr n z)) {t : ℝ} (t0 : 0 ≤ t) (h : ∀ x ∈ rt X g⁻¹, ‖io x‖ ≤ t) {z} (hz : z ∈ RationalPointsOfBasicOpen ka kb a N) :
    ∀ x ∈ X.ev N z, ‖io x‖ ≤ Nat.card ka ^ N * t := fun x hx => by
  obtain ⟨T, L, e1, e2⟩ := np h1 hb hN ht hu io N1 hg
  have := hN.2.1
  obtain ⟨C, hC⟩ := exists_ncard_rational_points_le pts_holds hb (d := 1) (by simpa using ht)
  have f := fun m (hm : 1 ≤ m) => (hC _ (Nat.mul_pos N1 hm) (RationalPointsOfBasicOpen ka kb a (N * m)) fun z hz => hz.2).1
  obtain ⟨c, hc⟩ := pringsheim_bound_powerSum_sub (ρ := Nat.card ka ^ N * t) (B := T) (C := L) (s := fun m => ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a (N * m), ‖io (X.tr (N * m) z)‖)
    (fun m => finsum_nonneg fun _ => finsum_nonneg fun _ => by positivity) (fun m hm => by
      rw [← e1 m hm, PointTraceSum, finsum_mem_eq_finite_toFinset_sum _ (f m hm), finsum_mem_eq_finite_toFinset_sum _ (f m hm), Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun z hz => hr _ (Nat.mul_pos N1 hm) z (by simpa using hz)) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := e2 x hx
      have := h y hy
      rw [norm_mul, norm_pow, Complex.norm_natCast]; gcongr) (by positivity)
  by_contra! hlt
  have := bdd (B := (X.ev N z).map io) (C := 0) (c := c) (by positivity) (fun m hm => by
    rw [ps_zero, sub_zero, ps_map, ← tr_pow pts_holds hb hN hu hz]
    refine le_trans ?_ (hc m hm)
    rw [finsum_mem_eq_finite_toFinset_sum _ (f m hm)]
    exact Finset.single_le_sum (f := fun z => ‖io (X.tr (N * m) z)‖) (fun _ _ => by positivity) (by simpa using mem_PQ_mul hz m)) hlt
  exact Multiset.count_eq_zero.1 this (Multiset.mem_map_of_mem _ hx)
theorem norm_inv_frobenius_roots_le (hr : ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → (starRingEnd ℂ) (io (M X g⁻¹).trace) = io (M X g⁻¹).trace) {t : ℝ} (t0 : 0 < t) (h : ∀ x ∈ rt X g⁻¹, ‖io x‖ ≤ t)
    {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {g'} (hg' : Frb z N g') : ∀ x ∈ rt X g'⁻¹, ‖io x‖ ≤ t := fun x hx => by
  by_contra! hlt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((Nat.card ka : ℝ) ^ N) (one_lt_pow₀ ((one_lt_div t0).2 hlt) two_ne_zero)
  obtain ⟨Y, y1, y2, y3, y4⟩ := pw X (2 * j)
  have := rank h1 hb hN ht (y1.unr hu) io N1 hg (fun n hn z hz => by
    obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ pts_holds hb hN hz
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (hr n hn z hz.1 g hg)
    rw [tr_eq pts_holds hb hN (y1.unr hu) hz.1 hg, y2, map_pow, hr]; simp [pow_mul, ← Complex.ofReal_pow]) (by positivity) (y4 _ io t h) ⟨hz, rat_of_frb hg'⟩ _
    (by rw [ev_eq pts_holds hb hN (y1.unr hu) hz hg']; exact y3 _ x hx)
  rw [← pow_mul, div_pow, lt_div_iff₀ (by positivity)] at hj
  rw [map_pow, norm_pow] at this
  exact hj.not_ge this
omit h1 hb hN ht hu N1 hg
theorem lg (s : Multiset (PadicAlgCl l)) (h : 0 ∉ s) : (s.map fun x => Real.log ‖io x‖).sum = Real.log ‖io s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.mem_cons, not_or] at h
    rw [Multiset.map_cons, Multiset.sum_cons, ih h.2, Multiset.prod_cons, map_mul, norm_mul, Real.log_mul (by simpa using Ne.symm h.1) (by simpa using h.2)]
open FrobeniusDegreeDensity in
theorem _root_.PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.realSystemsOnCurves_of_weightZeroRankOne (h1 : PushforwardRelDimOne) (hk : WeightZeroRankOne) : RealC := by
  intro ka kb _ _ _ l _ A _ _ _ a N R io hb hN ht hR h i
  have hP := pts_holds
  obtain ⟨c, F, c1, c2, -, c4⟩ := DetA.gen hb hN
  choose E e1 e2 using fun i => (R i).fin
  obtain ⟨k, hn, g₀, hg, hz⟩ := cen_holds l (FractionFieldGaloisGroup A) (G0 A) F N (fun i => (R i).d) (fun i => (R i).ρ) closed_G0
    (eq_top_iff.2 fun g _ => c4 _ (Subgroup.isClosed_topologicalClosure _) (le_sup_left.trans (Subgroup.le_topologicalClosure _))
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers F))) g) (fun i => (R i).cont)
    ⟨⨆ i, E i, inferInstance, fun i g a b => le_iSup E i (e2 i g a b)⟩ fun i => (hR i).1.2
  have hZ : Deg ka (F ^ k * g₀) (c * k) := GenericPurity.deg_mul (GenericPurity.deg_pow c2 k) (deg0.2 hg)
  have K1 : 1 ≤ c * k := Nat.mul_pos c1 hn
  generalize F ^ k * g₀ = Z, c * k = K at hz hZ K1
  choose la hla using fun i => Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (inv_mem (hz i))
  have r1 : ∀ i, rt (R i) Z⁻¹ = Multiset.replicate (R i).d (la i) := fun i => Multiset.eq_replicate.2 ⟨card_system_eigenvalues _ _, fun y hy => by
    obtain ⟨v, v0, hv⟩ := eig.1 hy
    rw [← M_eq, map_inv, ← hla] at hv
    exact smul_left_injective _ v0 (hv.symm.trans (by ext; simp [mul_comm]))⟩
  obtain ⟨S, s1, s2⟩ := smL (List.ofFn R)
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp, List.forall_mem_ofFn_iff] at s1 s2
  have su : S.Unr kb ka a := fun z hz g hg => M_one.2 (s1 g fun i => M_one.1 ((hR i).2 z hz g hg))
  have cj : ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → (rt S g⁻¹).map ((starRingEnd ℂ).comp io) = (rt S g⁻¹).map io := fun n hn z hz g hg =>
    ps_inj (by simp [zero_notMem_system_eigenvalues]) (by simp [zero_notMem_system_eigenvalues]) 1 fun m hm => by
      have := h _ (Nat.mul_pos hn hm) z (mem_PQ_mul ⟨hz, rat_of_frb hg⟩ m)
      simp only [fun i => tr_pow hP hb hN (hR i).2 ⟨hz, rat_of_frb hg⟩ m, fun i => ev_eq hP hb hN (hR i).2 hz hg, ← ps_sum, ← s2] at this
      rw [ps_map, ps_map]; exact Complex.conj_eq_iff_im.2 this
  refine IsPureOfModulus.pure hb (Real.exp_pos (Real.log ‖io (la i)‖ / K)) fun n hn z z0 g hg x hx => ?_
  have f1 := isFrobenius_pow₂ hg K
  have f2 := mul_comm K n ▸ GenericPurity.deg_pow hZ n
  have r2 : ∀ i, (rt (R i) (Z ^ n)⁻¹).map (fun x => Real.log ‖io x‖) = Multiset.replicate (R i).d (n * Real.log ‖io (la i)‖) := fun i => by
    rw [← inv_pow, system_eigenvalues_pow, r1]; simp
  have := weights_eq_of_exteriorPower_bounds (fun i => (rt (R i) (g ^ K)⁻¹).map fun x => Real.log ‖io x‖) (fun i => n * Real.log ‖io (la i)‖) (fun i => ?_) (fun s hs => ?_) i _
    (Multiset.mem_map_of_mem _ (a := x ^ K) (by rw [← inv_pow, system_eigenvalues_pow]; exact Multiset.mem_map_of_mem _ hx))
  · have x0 : 0 < ‖io x‖ := norm_pos_iff.2 ((_root_.map_ne_zero io).2 fun e => zero_notMem_system_eigenvalues _ _ (e ▸ hx))
    have K0 : (0 : ℝ) < K := by positivity
    rw [← Real.exp_nat_mul, ← mul_div_assoc, ← this, map_pow, norm_pow, Real.log_pow, mul_div_cancel_left₀ _ K0.ne', Real.exp_log x0]
  · obtain ⟨m, m1, m2⟩ := GeometricDeterminant.geo_det hk hb hN _ (hR i).2
    have := congrArg (fun x => ‖io x‖) (m2 _ (deg_geo (deg_of_frb hP hb hN z0 f1) f2))
    simp only [map_pow io, norm_pow, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (show m ≠ 0 by omega), M_eq] at this
    rw [Multiset.card_map, card_system_eigenvalues, ← nsmul_eq_mul, ← Multiset.sum_replicate, ← r2, lg _ _ (zero_notMem_system_eigenvalues _ _), lg _ _ (zero_notMem_system_eigenvalues _ _), ← det_eq_prod_rt, ← det_eq_prod_rt,
      ← one_mul ‖io (M _ (Z ^ n)⁻¹).det‖, ← this, ← norm_mul, ← map_mul, ← det_mul, ← map_mul, mul_inv_cancel_right]
  simp only [Multiset.card_map, card_system_eigenvalues, ← r2, ← multiset_map_finset_sum₃₀, ← s2] at hs ⊢
  have := Multiset.mem_powersetCard.2 ⟨hs, rfl⟩
  rw [Multiset.powersetCard_map] at this
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 this
  have hs := (Multiset.mem_powersetCard.1 hs).1
  have hk : s.card ≤ S.d := card_system_eigenvalues S _ ▸ Multiset.card_le_card hs
  obtain ⟨Y, y1, y2⟩ := ext S hk
  have hm : s.prod ∈ rt Y (g ^ K)⁻¹ := y2 _ ▸ Multiset.mem_map_of_mem _ (Multiset.mem_powersetCard.2 ⟨hs, rfl⟩)
  obtain ⟨y, hy, H⟩ := Multiset.exists_max_image (s := rt Y (Z ^ n)⁻¹) (fun x => ‖io x‖) (by
    rw [← Multiset.card_pos, card_system_eigenvalues, ← card_system_eigenvalues Y (g ^ K)⁻¹]; exact Multiset.card_pos_iff_exists_mem.2 ⟨_, hm⟩)
  have := norm_inv_frobenius_roots_le h1 hb hN ht (y1.unr su) io (Nat.mul_pos hn K1) f2 (fun n hn z hz g hg => by
    have := congrArg (·.esymm s.card) (cj n hn z hz g hg)
    rw [trace_eq_sum_eigenvalues₂, y2]
    simpa [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, map_multiset_prod] using this)
    (norm_pos_iff.2 ((_root_.map_ne_zero io).2 fun e => zero_notMem_system_eigenvalues _ _ (e ▸ hy))) H z0 f1 _ hm
  rw [y2] at hy
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  rw [Multiset.mem_powersetCard] at ht
  refine ⟨_, Multiset.map_le_map ht.1, by simp [ht.2], ?_⟩
  rw [lg _ _ fun h => zero_notMem_system_eigenvalues _ _ (Multiset.mem_of_le hs h), lg _ _ fun h => zero_notMem_system_eigenvalues _ _ (Multiset.mem_of_le ht.1 h)]
  exact Real.log_le_log (norm_pos_iff.2 ((_root_.map_ne_zero io).2 fun e => zero_notMem_system_eigenvalues _ _ (e ▸ hm))) this
end PadicSections.G.FunctionFieldLanglands.GenericPurity.RealSystemRootBound
