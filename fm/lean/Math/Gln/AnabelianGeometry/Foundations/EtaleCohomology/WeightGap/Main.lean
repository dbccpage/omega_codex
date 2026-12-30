import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CurveGap
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
omit [IsDomain A] [IsDomain B] in
theorem sumFib [Algebra A B] [IsScalarTower ka A B] (b : B) (n : ℕ) (C : Finset (A →ₐ[ka] kb)) (Z : Set (B →ₐ[ka] kb)) (hZ : Z.Finite)
    (h : ∀ z, z ∈ Z ↔ z ∈ RationalPointsOfBasicOpen ka kb b n ∧ z.comp (IsScalarTower.toAlgHom ka A B) ∈ C) (f : (B →ₐ[ka] kb) → ℂ) : ∑ᶠ z ∈ Z, f z = ∑ u ∈ C, ∑ᶠ z ∈ RationalFibrePoints b n u, f z := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ, ← Finset.sum_fiberwise_of_maps_to (g := fun z => z.comp (IsScalarTower.toAlgHom ka A B)) (t := C) fun z hz => ((h z).1 (by simpa using hz)).2]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← finsum_mem_coe_finset]
  refine finsum_mem_congr (Set.ext fun z => ?_) fun _ _ => rfl
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, h, Set.mem_setOf_eq]
  exact ⟨fun ⟨a, e⟩ => ⟨a.1.1, a.1.2, AlgHom.congr_fun e⟩, fun ⟨a1, a2, a3⟩ => have e : z.comp (IsScalarTower.toAlgHom ka A B) = u := AlgHom.ext a3; ⟨⟨⟨a1, a2⟩, e ▸ hu⟩, e⟩⟩
variable (ka kb) in
def PointTraceSum (a : A) (io : PadicAlgCl l →+* ℂ) (X : LadicGaloisSystem l A) (n : ℕ) : ℂ := ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, io (X.tr n z)
theorem sq_loc (hP : Pts) (hb : Base ka kb l) {a a' : A} (hN : Nice ka A a) (hd : a ∣ a') (h0 : a' ≠ 0) [IsDomain (Localization.Away a')] {r}
    (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A (Localization.Away a')) r) {X : LadicGaloisSystem l A} (hu : X.Unr kb ka a) (io) (n : ℕ) : PointTraceSum ka kb 1 io (pull X r h.cont) n = PointTraceSum ka kb a' io X n := by
  have := loc_bij (ka := ka) (kb := kb) a' 1 n
  rw [map_one, mul_one] at this
  exact finsum_mem_eq_of_bijOn _ this fun z hz => congrArg (fun s => io (Multiset.sum s)) (h.ev hP hb hN (nice_loc (nice_dvd hN hd h0))
    ((_root_.map_dvd _ hd).trans (isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a'))) hu hz)
variable (ka kb l) in
def WeightGapCurveProperty (a : A) (c : ℕ) (F : FractionFieldGaloisGroup A) : Prop := 1 ≤ c ∧ Deg ka F c ∧ (∀ g : FractionFieldGaloisGroup A, ∀ n, Deg ka g n → c ∣ n) ∧ ∀ (X : LadicGaloisSystem l A) (io : PadicAlgCl l →+* ℂ) (s : ℝ), 0 < s → X.Unr kb ka a →
  IsPureOfModulus ka kb X a io s → ∃ T L : Multiset ℂ, T.card = c * Module.finrank (PadicAlgCl l) (X.cofix (GeometricElements A)) ∧ (∀ x ∈ T, ‖x‖ = (Nat.card ka * s) ^ c) ∧ (∀ x ∈ L, ‖x‖ < (Nat.card ka * s) ^ c) ∧
    ∀ m, 1 ≤ m → ps T m = c * (((Nat.card ka : ℂ) ^ c) ^ m * io (ct (GeometricElements A) X (F ^ m)⁻¹)) ∧ PointTraceSum ka kb a io X (c * m) = ps T m - ps L m
theorem cu0 (hP : Pts) (h1 : PushforwardRelDimOne) (hb : Base ka kb l) [IsIntegrallyClosed B] {b : B} (hN : Nice ka B b) (ht : Algebra.trdeg ka B = 1) : ∃ c F, WeightGapCurveProperty ka kb l b c F := by
  have := hN.2.1
  obtain ⟨A, e, a1, a2, a3, a4⟩ := FibrationArgument.const (ka := ka) (B := B)
  have := trdeg_eq_zero_iff.1 a2
  have : Finite A := fin_alg hb
  obtain ⟨c, F, c1, c2, k⟩ := cs_ex hP h1 ⟨hb, a1, hN, a3, FibrationArgument.trdeg_subalgebra_eq_one_of_trdeg_succ A 0 (by simpa using a2) (by simpa using ht), a4, unr_one b⟩ ht
  obtain ⟨-, -, u, -⟩ := pt_ex hb (one_ne_zero (α := A))
  have hc := (k u).hc
  have : Finite (A →ₐ[ka] kb) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (A →ₐ[ka] kb)
  refine ⟨c, F, hc, (k u).hF, c2, fun X io s hs hu hp => ?_⟩
  obtain ⟨T, -, -, e1, e2, e3, -⟩ := (k u).pd X io s hs hu hp
  choose L l1 l2 using fun u => (k u).gap hs hu hp
  obtain ⟨C, hC⟩ := exists_ncard_rational_points_le hP hb (d := 1) (by simpa using ht)
  refine ⟨c • T.map ((Nat.card ka : ℂ) ^ c * ·), ∑ u, L u, by simp [e2], fun x hx => ?_, fun x hx => ?_, fun m hm => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hx)
    simp [e3 y hy, mul_pow]
  · obtain ⟨u, -, h⟩ := Multiset.mem_sum.1 hx; exact l1 u x h
  · rw [ps_nsmul, ps_smul, e1, PointTraceSum, sumFib (A := A) b (c * m) Finset.univ _ (hC _ (Nat.mul_pos hc hm) _ fun z hz => hz.2).1 (by simp), ps_sum]
    refine ⟨rfl, (Finset.sum_congr rfl fun u _ => l2 u m hm).trans ?_⟩
    simp [← c1]
theorem cu (hP : Pts) (h1 : PushforwardRelDimOne) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) (ht : Algebra.trdeg ka A = 1) : ∃ c F, WeightGapCurveProperty ka kb l a c F := by
  have := dom hN.1
  have := hN.2.2
  obtain ⟨r, h⟩ := exists_isGaloisRestrictionAlong_localization_away (ka := ka) kb hN.1
  obtain ⟨c, F, c1, c2, c3, c4⟩ := cu0 hP h1 hb (nice_loc hN) ((trdeg_localization_away₂ hN.1).trans ht)
  have hd : IsScalarTower.toAlgHom ka A (Localization.Away a) a ∣ 1 := isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a)
  refine ⟨c, r F, c1, (h.deg _ _).1 c2, h.surj.forall.2 fun g n H => c3 g n ((h.deg _ _).2 H), fun X io s hs hu hp => ?_⟩
  obtain ⟨T, L, e1, e2, e3, e4⟩ := c4 _ io s hs (unr_dvd (h.unr hu) hd) ((h.pu hp).dvd hd)
  refine ⟨T, L, e1.trans (congrArg (fun W : Submodule (PadicAlgCl l) (Fin X.d → PadicAlgCl l) => c * Module.finrank (PadicAlgCl l) W) h.cf), e2, e3, fun m hm => ?_⟩
  have := e4 m hm
  rwa [h.ct, sq_loc hP hb hN dvd_rfl hN.1 h hu, map_inv, map_pow] at this
end PadicSections.G.FunctionFieldLanglands.GenericPurity
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GenericPurity
theorem gap_of (hP : Pts) (h1 : PushforwardRelDimOne) : Gap := by
  intro ka kb _ _ _ l _ A _ _ _ a P io hb hN ht hu hp c B1 B2 hc ⟨g, hg⟩ h2 h3 h4 h5 x hx
  obtain ⟨c', F, c1, c2, c3, c4⟩ := cu hP h1 hb hN ht
  obtain rfl := Nat.dvd_antisymm (c3 g c hg) (h2 F c' c2)
  obtain ⟨T, L, e1, e2, e3, e4⟩ := c4 P io 1 one_pos hu (by simpa using isPureOfModulus_of_pure hP hb hN hu hp)
  have := hN.2.1
  have := q2 hb
  obtain ⟨C, hC⟩ := exists_ncard_rational_points_le hP hb (d := 1) (by simpa using ht)
  rw [mul_one] at e2 e3
  refine (cntTop (B := c' • B2.map io) (C := c' • B1.map io) (by positivity) 1 (fun m hm => ?_) (fun y hy => ?_) e2 e3 (by simp [e1, h3])).2 _
    ((Multiset.mem_nsmul_of_ne_zero (by omega)).2 (Multiset.mem_map_of_mem _ hx))
  · rw [← (e4 m hm).2, ps_nsmul, ps_nsmul, ps_map, ps_map]
    refine Eq.trans ?_ ((congrArg io (h5 m hm)).symm.trans (io.toAddMonoidHom.map_finsum_mem _ (hC _ (Nat.mul_pos hc hm) _ fun z hz => hz.2).1))
    simp [ps, mul_sub]
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hy); exact h4 w hw
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
