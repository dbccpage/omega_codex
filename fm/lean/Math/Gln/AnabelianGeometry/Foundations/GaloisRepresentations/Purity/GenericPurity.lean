import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.WeightZero
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Fibrations
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem exists_pos_pu_of_simple (hP : Pts) (hM : LocalSystemEquidistribution.Nrm) (hC : PurityGeneralLinear.P1) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) (ht : Algebra.trdeg ka A ≤ 1) {X : LadicGaloisSystem l A} (hs : X.Simple) (hu : X.Unr kb ka a)
    (io : PadicAlgCl l →+* ℂ) : ∃ s, 0 < s ∧ IsPureOfModulus ka kb X a io s := by
  obtain ⟨ga, Y, e, g0, a1, a2, a3, a4⟩ := hM ka kb l A a X hb hN hu hs
  have p := isPureOfModulus_of_pure hP hb hN a3 ((hC ka kb l A a Y hb hN ht a1 a2 a3).2.2.2 io)
  have i0 := (_root_.map_ne_zero io).2 g0
  refine ⟨‖io ga‖, by positivity, fun n hn z hz g hg x hx => ?_⟩
  have e1 : (M X g⁻¹).charpoly = (ga ^ n • M Y g⁻¹).charpoly := by
    rw [← M_eq Y, ← a4 g n (deg_of_frb hP hb hN hz hg)]; exact (charpoly_reindex (finCongr e).symm (M X g⁻¹)).symm
  rw [rt, e1] at hx
  obtain ⟨v, v0, hv⟩ := eig.1 hx
  have := p n hn z hz g hg ((ga ^ n)⁻¹ * x) (eig.2 ⟨v, v0, by rw [mul_smul, ← hv, vecMul_smul, inv_smul_smul₀ (pow_ne_zero _ g0)]⟩)
  simp only [zero_div, Real.rpow_zero, one_pow, map_mul, norm_mul, map_inv₀, norm_inv, map_pow, norm_pow] at this
  exact ((inv_mul_eq_one₀ (by positivity)).1 this).symm
theorem isPureOfModulus_of_norm_det {a : A} {io : PadicAlgCl l →+* ℂ} (hC : ∀ X : LadicGaloisSystem l A, X.Simple → X.Unr kb ka a → ∃ s, 0 < s ∧ IsPureOfModulus ka kb X a io s) {t : ℝ} (t0 : 0 < t) (Z : LadicGaloisSystem l A) : Z.Unr kb ka a →
    (∀ S, Sub S Z → ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ‖io (M S g⁻¹).det‖ = (t ^ n) ^ S.d) → IsPureOfModulus ka kb Z a io t := by
  refine ind (H := ∅) (fun Z => Z.Unr kb ka a →
    (∀ S, Sub S Z → ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ‖io (M S g⁻¹).det‖ = (t ^ n) ^ S.d) → IsPureOfModulus ka kb Z a io t) (fun Z h _ _ => isPureOfModulus_of_rank_eq_zero h t) ?_ Z (ss0 Z)
  intro Z S Q x hQ ih u hd n hn z hz g hg y hy
  obtain ⟨s, s1, s2⟩ := hC Q hQ (x.kq.unr u)
  rw [x.rt, Multiset.mem_add] at hy
  refine hy.elim (ih (x.ks.unr u) (fun T hT => hd T (hT.ex x)) n hn z hz g hg y) fun hy => ?_
  have e := hd Z (.refl Z) n hn z hz g hg
  rw [det_eq_prod_rt, x.rt, Multiset.prod_add, ← det_eq_prod_rt, ← det_eq_prod_rt, map_mul, norm_mul, hd S ((Sub.refl S).ex x) n hn z hz g hg, det_norm (s2 n hn z hz g hg), x.d, pow_add,
    mul_right_inj' (by positivity), pow_left_inj₀ (by positivity) (by positivity) (by have := hQ.1; omega)] at e
  rw [s2 n hn z hz g hg y hy, e]
variable (ka kb l A) in
def SimpleSystemsGenericallyPure : Prop := ∀ a : A, Nice ka A a → ∀ X : LadicGaloisSystem l A, X.Simple → X.Unr kb ka a → ∃ a', a' ≠ 0 ∧ a ∣ a' ∧ ∀ io, ∃ s, 0 < s ∧ IsPureOfModulus ka kb X a' io s
variable [Algebra A B] [IsScalarTower ka A B] {b : B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A} {X : LadicGaloisSystem l B}
  (hP : Pts) (h1 : PushforwardRelDimOne) (hk' : WeightZeroRankOne) (hF : PushforwardHypotheses ka kb b (LocalSystemEquidistribution.one l B) e) (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r) (hr : ∀ g x, g (e x) = e (r g x)) (hS : X.Unr kb ka b) (hA : SimpleSystemsGenericallyPure ka kb l A)
include hP h1 hk' hF h hr hS hA
theorem exists_isPureOfModulus_pow_pow {n₀ z₀ la} (h0 : 1 ≤ n₀) (hz₀ : Deg ka z₀ n₀) (hl : ∀ x ∈ rt X z₀⁻¹, x = la) (c c' : ℕ) :
    ∃ (p : PushforwardCoinvariantData ka kb b (pw (pw X c) c') e r) (a : A), a ≠ 0 ∧ ∀ (io : PadicAlgCl l →+* ℂ) (t : ℝ), 0 < t → t ^ n₀ = ‖io la‖ → IsPureOfModulus ka kb p.R0 a io ((t ^ c) ^ c') := by
  have hb := hF.1
  have kp : ∀ Z c, Ker X Z → Ker X (pw Z c) := fun Z c h => tensorPowerList_induction (L := [Z]) (Ker X) (fun _ _ => rfl) (fun _ _ => Ker.ker_tensor₂) (by simpa using h) c _ (power_mem_aux (by simp) c)
  obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData hP h1 (of_fibre_bound_trivial_system hF ((kp _ c' (kp X c fun _ h => h)).unr hS)) h hr
  obtain ⟨L, c3, c4⟩ := cons p.R0
  choose a a0 a1 a2 using fun i => hA _ p.nice (L.get i) (c3 _ (L.get_mem i)).1 ((c3 _ (L.get_mem i)).2.unr p.u0)
  have c5 : ∀ g x, x ∈ rt p.R0 g ↔ ∃ i, x ∈ rt (L.get i) g := fun g x => by
    rw [c4, show L.map (rt · g) = List.ofFn fun i => rt (L.get i) g from (congrArg _ (List.ofFn_get L).symm).trans List.map_ofFn, List.sum_ofFn, Multiset.mem_sum]; simp
  refine ⟨p, ∏ i, a i, Finset.prod_ne_zero_iff.2 fun i _ => a0 i, fun io t t0 ht n hn z hz g hg x hx => ?_⟩
  obtain ⟨i, hx⟩ := (c5 _ _).1 hx
  obtain ⟨s, s0, hs⟩ := a2 i io
  have hT := c3 _ (L.get_mem i)
  rw [hs.dvd (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) n hn z hz g hg x hx, modulus_eq_of_pure_of_norm_roots hP hk' hb (nice_dvd p.nice (a1 i) (a0 i)) (unr_dvd (hT.2.unr p.u0) (a1 i)) hT.1.1 s0
    (t := (t ^ c) ^ c') (by positivity) hs h0 ((h.deg _ _).1 hz₀) fun y hy => ?_]
  rw [← map_inv] at hy
  rw [roots_tensorPower_eq_pow (roots_tensorPower_eq_pow hl c) c' y (sub_root p.bs (p.eq _) ((c5 _ _).2 ⟨i, hy⟩)), map_pow, map_pow, norm_pow, norm_pow, ← ht]; ring
theorem generic_purity_inductive_step (hR : Res) (hM : LocalSystemEquidistribution.Nrm) (hC : PurityGeneralLinear.P1) [IsIntegrallyClosed B] (hs : X.Simple) :
    ∃ a : A, a ≠ 0 ∧ ∀ io : PadicAlgCl l →+* ℂ, ∃ t, 0 < t ∧ IsPureOfModulus ka kb X (b * algebraMap A B a) io t := by
  have hb := hF.1
  have hN := hF.2.2.1
  have := hN.2.1
  have := hF.2.1
  have kX : Ker X X := fun _ h => h
  obtain ⟨n₀, z₀, la, h0, hz₀, l0, hl⟩ := cen hP hb hs
  choose N N1 N2 using fun c => unif (pw X c) (ImageFixingElements e)
  choose p a a0 hp using fun c => exists_isPureOfModulus_pow_pow hP h1 hk' hF h hr hS hA h0 hz₀ hl c (N c)
  obtain ⟨a2, y4, hk⟩ := fd_ex hR (of_fibre_bound_trivial_system hF hS)
  refine ⟨a2 * ∏ c ∈ Finset.range (X.d + 1), a c, mul_ne_zero y4 (Finset.prod_ne_zero_iff.2 fun c _ => a0 c), fun io => ?_⟩
  have t0 : 0 < ‖io la‖ ^ (n₀ : ℝ)⁻¹ := by have := (_root_.map_ne_zero io).2 l0; positivity
  have ht := Real.rpow_inv_natCast_pow (norm_nonneg (io la)) (show n₀ ≠ 0 by omega)
  generalize ‖io la‖ ^ (n₀ : ℝ)⁻¹ = t at t0 ht
  refine ⟨t, t0, fun n hn z hz g hg => ?_⟩
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hz
  obtain ⟨D, _, _, _, f, φ, k⟩ := hk (z.comp (IsScalarTower.toAlgHom ka A B)) hz.2.1
  have y1 := k.unr hb kX hS
  obtain ⟨z', w, e'⟩ := (k.bij n hn).2.2 (show z ∈ _ from ⟨⟨hz.1, rat_of_frb hg⟩, fun _ h => h⟩)
  rw [← ev_eq hP hb hN (kX.unr hS) hz.1 hg, ← show z'.comp f = z from e', ← k.ev hb kX hP hN (kX.unr hS) w]
  refine (isPureOfModulus_of_norm_det (fun T a c => exists_pos_pu_of_simple hP hM hC hb k.hN k.td.le a c io) t0 _ y1 fun T hT n hn y _ g hg => ?_).ev hn w.1
  have hle : T.d ≤ X.d := hT.le
  obtain ⟨m, m1, m2⟩ := exists_det_pow_eq_one_on_geometric hk' hb k.hN (hT.ker.unr y1)
  obtain ⟨U, U', q1, q2⟩ := hT
  have ei := eig_det X φ (M T) U U' q1 q2
  have kp : ∀ Z c, Ker X Z → Ker X (pw Z c) := fun Z c h => tensorPowerList_induction (L := [Z]) (Ker X) (fun _ _ => rfl) (fun _ _ => Ker.ker_tensor₂) (by simpa using h) c _ (power_mem_aux (by simp) c)
  have kV := kp _ (N T.d) (kp X T.d kX)
  have one : ∀ g ∈ GeometricElements D, (M T g).det ^ N T.d = 1 := fun g hg => by
    obtain ⟨v, v0, hv⟩ := ei
    obtain ⟨h, a, c⟩ := k.im1 (kp X T.d kX) hg
    refine N2 _ v v0 m m1 (fun h hh => ?_) h a _ (c ▸ hv g)
    obtain ⟨g, a, c⟩ := k.im2 (kp X T.d kX) hh
    exact ⟨(M T g).det, m2 g a, c ▸ hv g⟩
  obtain ⟨v, v0, hv⟩ := ei.pw (N T.d)
  obtain ⟨x, rfl⟩ := ((p T.d).bs.2 v).1 (mem_cofix_iff.2 fun h hh => by
    obtain ⟨g, a, c⟩ := k.im2 kV hh
    rw [← c, hv]; simp only [one g a, one_smul])
  obtain ⟨C, -, d2, d3⟩ := k.conj hb hn (deg_of_frb hP hb k.hN (by simp) hg)
  have := hp T.d io t t0 ht n hn _ (d3 _ ((d2 ((y.comp f).comp (IsScalarTower.toAlgHom ka A B))).2 (k.comp_ne_zero_and_lies_over hb y).2) _ (hz.2.2 T.d (Finset.mem_range.2 (by omega)))).1 _
    (h.frb _ _ _ (k.frb _ _ _ hg)) ((M T g⁻¹).det ^ N T.d) (eig.2 ⟨x, fun e => v0 (by simp [e]), (p T.d).bs.inj (by
      rw [← map_inv, vecMul_vecMul, (p T.d).eq, ← vecMul_vecMul, ← (k.hm.ker kV).inv, hv, smul_vecMul])⟩)
  rwa [map_pow, norm_pow, pow_right_comm _ _ n, pow_right_comm _ _ n, pow_left_inj₀ (norm_nonneg _) (by positivity) (by have := N1 T.d; omega)] at this
omit h1 hk' hF h hr hS hA in
theorem purity_modulus_eq_one_of_finite_det (hb : Base ka kb l) (hN : Nice ka B b) (hd : 1 ≤ X.d) (hf : X.HasFiniteDeterminant) {io s} (s0 : 0 < s) (hp : IsPureOfModulus ka kb X b io s) : s = 1 := by
  have := hN.2.1
  obtain ⟨m, hm, u, hu⟩ := pt_ex hb hN.1
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hu
  have e := det_norm (hp _ hm u hu.1 g hg)
  have : (Set.range fun k : ℕ => s ^ (m * X.d * k)).Finite := (hf.image fun x => ‖io x‖).subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨g⁻¹ ^ k, rfl⟩, by
      change ‖io (M X (g⁻¹ ^ k)).det‖ = _
      simp only [map_pow, det_pow, norm_pow, e, pow_mul]⟩)
  by_contra h
  exact Set.infinite_range_of_injective ((pow_right_injective₀ s0 h).comp (mul_right_injective₀ (show m * X.d ≠ 0 by positivity))) this
omit hF h hr hS hA in
theorem generic_purity_of_trdeg (hR : Res) (hM : LocalSystemEquidistribution.Nrm) (hC : PurityGeneralLinear.P1) (hf : Fib) (hb : Base ka kb l) (d : ℕ) : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ka A],
    Algebra.trdeg ka A = d → SimpleSystemsGenericallyPure ka kb l A := by
  induction d with
  | zero => exact fun A _ _ _ hd a hN X hs hu => ⟨a, hN.1, dvd_rfl, exists_pos_pu_of_simple hP hM hC hb hN (by simp [hd]) hs hu⟩
  | succ d ih =>
    intro A _ _ _ hd a hN X hs hu
    obtain ⟨a', _, A₀, e, a1, a2, a3, hF⟩ := hf ka kb l A a d hb hN hd
    obtain ⟨r', h'⟩ := exists_isGaloisRestrictionAlong_localization_away (ka := ka) kb a2
    have := (nice_dvd hN a1 a2).2.2
    have hv : IsScalarTower.toAlgHom ka A (Localization.Away a') a ∣ 1 := (_root_.map_dvd _ a1).trans (isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a'))
    obtain ⟨r, h, hr⟩ := exists_isGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A₀ _) e hF.2.2.2.1 hF.2.2.2.2.2.1
    obtain ⟨c, c0, hc⟩ := generic_purity_inductive_step hP h1 hk' hF h hr (unr_dvd (h'.unr hu) hv) (ih A₀ a3) hR hM hC (h'.simple hs)
    obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj a' c.1
    have x0 : algebraMap A (Localization.Away a') x ≠ 0 := hx ▸ mul_ne_zero (fun e => c0 (Subtype.ext e))
      (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit a').ne_zero)
    have ev := fun n z hz => h'.ev hP hb hN hF.2.2.1 hv hu (n := n) (z := z) hz
    refine ⟨a' * x, mul_ne_zero a2 fun e => x0 (by simp [e]), a1.mul_right _, fun io => ?_⟩
    obtain ⟨t, t0, ht⟩ := hc io
    refine ⟨t, t0, fun n hn z hz g hg => ?_⟩
    have hz' : z ∈ RationalPointsOfBasicOpen ka kb (a' * x) n := ⟨hz, rat_of_frb hg⟩
    rw [← ev_eq hP hb hN hu (mem_PQ_of_dvd (a1.mul_right _) hz').1 hg]
    obtain ⟨y, hy, rfl⟩ := (loc_bij a' x n).2.2 hz'
    rw [← ev n y (mem_PQ_of_dvd (one_dvd _) hy)]
    refine ht.ev hn (mem_PQ_of_dvd ?_ hy).1
    rw [one_mul, ← hx]; exact dvd_mul_right _ _
end PadicSections.G.FunctionFieldLanglands.GenericPurity
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
theorem generic_purity_of_curve_purity : Pts → Rst → Lin → Fib → Res → PushforwardRelDimOne → WeightZeroRankOne → Nrm → Det → P1 → P2 := by
  intro hP _ _ hf hR h1 hk hM _ hC ka kb _ _ _ l _ A _ _ _ a R hb hN hs hd hu
  have := hN.2.1
  obtain ⟨d, hd'⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := ka) (S := A))
  obtain ⟨a', a1, a2, H⟩ := GenericPurity.generic_purity_of_trdeg hP h1 hk hR hM hC hf hb d A hd' a hN R hs hu
  refine ⟨a', a2, a1, hs, hd, GenericPurity.unr_dvd hu a2, fun io n hn z hz x hx => ?_⟩
  obtain ⟨s, s0, h⟩ := H io
  rw [h.ev hn hz x hx, GenericPurity.purity_modulus_eq_one_of_finite_det hP hb (FibrationGenerators.nice_dvd hN a2 a1) hs.1 hd s0 h]; simp
end PadicSections.G.PurityGeneralLinear
