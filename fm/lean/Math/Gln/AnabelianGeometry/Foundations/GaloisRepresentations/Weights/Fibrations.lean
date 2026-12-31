import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.DeterminantWeights
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem ps_ne {L : Multiset ℂ} {Q : ℂ} (h0 : Q ≠ 0) (h : ∀ x ∈ L, ‖x‖ < ‖Q‖) : ∃ m₀, ∀ m, m₀ ≤ m → ps L m ≠ Q ^ m := by
  have : Tendsto (fun m => ps L m / Q ^ m) atTop (𝓝 0) := by
    induction L using Multiset.induction_on with
    | empty => simp
    | cons x L ih =>
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := x / Q) (by rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]; exact h x (by simp))).add (ih fun y hy => h y (by simp [hy]))
      simpa [add_div, div_pow] using this
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 (this.eventually_ne zero_ne_one)
  exact ⟨m₀, fun m h e => hm m h (by rw [e, div_self (pow_ne_zero _ h0)])⟩
theorem ts_eq_tl_inv_of_Frb (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) {L : List (LadicGaloisSystem l A)} (hu : ∀ T ∈ L, T.Unr kb ka a) {n} {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {g} (hg : Frb z n g) :
    ts L n z = tl L g⁻¹ := congrArg List.sum (List.map_congr_left fun T hT => tr_eq hP hb hN (hu T hT) hz hg)
theorem tl_pow_eq_ps (L : List (LadicGaloisSystem l A)) (g) (m : ℕ) : tl L (g ^ m) = ps (L.map (rt · g)).sum m := by
  induction L with
  | nil => rfl
  | cons X L ih => simp only [tl, List.map_cons, List.sum_cons, ps_add, powerSum_eigenvalues_eq_trace_pow] at *; rw [ih]
variable [Algebra A B] [IsScalarTower ka A B] {D : Type} [CommRing D] [IsDomain D] [Algebra ka D]
variable (ka kb) in
structure FibrationFamilyData (b : B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) (S : LadicGaloisSystem l B) (L : List (LadicGaloisSystem l B)) : Prop where
  hP : Pts
  h1 : PushforwardRelDimOne
  hC : RealC
  hk : WeightZeroRankOne
  hF : PushforwardHypotheses ka kb b (LocalSystemEquidistribution.one l B) e
  h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r
  hr : ∀ g x, g (e x) = e (r g x)
  hS : S.Unr kb ka b
  hL : ∀ X ∈ L, X.Simple ∧ Ker S X
variable {b : B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A} {S : LadicGaloisSystem l B} {L : List (LadicGaloisSystem l B)} (j : FibrationFamilyData ka kb b e r S L) {io : PadicAlgCl l →+* ℂ}
  {u : A →ₐ[ka] kb} {f : B →ₐ[ka] D} {φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B}
include j
theorem FibrationFamilyData.exists_unramified_list_pushforward (W : List (LadicGaloisSystem l B)) (hW : ∀ T ∈ W, Ker S T) : ∃ (a : A) (Y : List (LadicGaloisSystem l A)), a ≠ 0 ∧ (∀ T ∈ Y, T.Unr kb ka a) ∧ ∀ g, tl Y (r g) = (W.map (ct (ImageFixingElements e) · g)).sum := by
  induction W with
  | nil => exact ⟨1, [], one_ne_zero, by simp, fun _ => rfl⟩
  | cons X W ih =>
    rw [List.forall_mem_cons] at hW
    obtain ⟨a, Y, a1, a2, a3⟩ := ih hW.2
    obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData j.hP j.h1 (of_fibre_bound_trivial_system j.hF (hW.1.unr j.hS)) j.h j.hr
    refine ⟨p.a * a, p.R0 :: Y, mul_ne_zero p.nice.1 a1, List.forall_mem_cons.2 ⟨unr_dvd p.u0 (dvd_mul_right _ _), fun T h => unr_dvd (a2 T h) (dvd_mul_left _ _)⟩, fun g => ?_⟩
    rw [List.map_cons, List.sum_cons, ← a3, ct, p.bs.tr (p.eq g)]; rfl
theorem FibrationFamilyData.fam (k : FibreEigenvalueData b S e u f φ) (H : HasRealTraces ka kb L b io) {X} (hX : X ∈ L) : ∃ Y, (∀ T ∈ fib X (k.hm.ker (j.hL X hX).2) :: Y, T.Unr kb ka 1) ∧
    HasRealTraces ka kb (fib X (k.hm.ker (j.hL X hX).2) :: Y) 1 io := by
  have hb := j.hF.1
  have ev := fun T (h : Ker S T) n z hz => congrArg Multiset.sum (k.ev hb h j.hP j.hF.2.2.1 (h.unr j.hS) (n := n) (z := z) hz)
  have key : ∀ W : List (LadicGaloisSystem l B), (∀ T ∈ W, Ker S T) → ∃ Y : List (LadicGaloisSystem l D), (∀ T ∈ Y, T.Unr kb ka 1) ∧ ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb 1 n, ts Y n z = ts W n (z.comp f) := fun W hW => by
    induction W with
    | nil => exact ⟨[], by simp, fun _ _ _ => rfl⟩
    | cons T W ih =>
      rw [List.forall_mem_cons] at hW
      obtain ⟨Y, a, c⟩ := ih hW.2
      exact ⟨_ :: Y, List.forall_mem_cons.2 ⟨k.unr hb hW.1 (hW.1.unr j.hS), a⟩, fun n z hz => congrArg₂ (· + ·) (ev T hW.1 n z hz) (c n z hz)⟩
  obtain ⟨Y, a, c⟩ := key (L.erase X) fun T h => (j.hL T (List.mem_of_mem_erase h)).2
  refine ⟨Y, List.forall_mem_cons.2 ⟨k.unr hb (j.hL X hX).2 ((j.hL X hX).2.unr j.hS), a⟩, fun n hn z hz => ?_⟩
  rw [← H n hn _ ((k.bij n hn).1 hz).1]
  exact congrArg (fun x => (io x).im) ((congrArg₂ (· + ·) (ev X (j.hL X hX).2 n z hz) (c n z hz)).trans ((List.perm_cons_erase hX).map fun T : LadicGaloisSystem l B => T.tr n (z.comp f)).sum_eq.symm)
theorem FibrationFamilyData.good (k : FibreEigenvalueData b S e u f φ) (H : HasRealTraces ka kb L b io) : ∀ X ∈ L, ∃ h : Ker S X, Good ka kb 1 io (fib X (k.hm.ker h)) := fun X hX => by
  obtain ⟨Y, a, c⟩ := j.fam k H hX
  refine ⟨(j.hL X hX).2, good_of j.hP j.hF.1 k.hN k.td j.hC (fun W hW => ?_) Y a c⟩
  obtain ⟨W', p, q⟩ := SS_of_simple (H := ImageFixingElements e) (j.hL X hX).1 (fun g h hh => by rw [nf_iff j.hr] at *; simp [hh]) W fun h hh => by
    obtain ⟨g, a, c⟩ := k.im2 (j.hL X hX).2 hh; rw [← c]; exact hW g a
  exact ⟨W', p, fun g hg => by obtain ⟨h, a, c⟩ := k.im1 (j.hL X hX).2 hg; have := q h a; rw [c] at this; exact this⟩
theorem FibrationFamilyData.ctr (k : FibreEigenvalueData b S e u f φ) (H : HasRealTraces ka kb L b io) (c c' : ℕ) {n g} (hn : 1 ≤ n) (hg : Deg ka g n) : (io ((pwL (pwL L c) c').map (ct (ImageFixingElements e) · (φ g)⁻¹)).sum).im = 0 := by
  have hb := j.hF.1
  have st := fun L => tensorPowerList_induction (L := L) (fun X => ∃ h : Ker S X, Good ka kb 1 io (fib X (k.hm.ker h))) ⟨fun _ _ => rfl, .pure 1 one_pos (unr_one 1) isPureOfModulus_one⟩
    fun X Y ⟨a, a'⟩ ⟨c, c'⟩ => ⟨a.ker_tensor₂ c, a'.good_tensor₂ c'⟩
  have key : ∀ W : List (LadicGaloisSystem l B), (∀ X ∈ W, ∃ h : Ker S X, Good ka kb 1 io (fib X (k.hm.ker h))) → Dec ka kb 1 io fun g => ((W.map (ct (ImageFixingElements e) · (φ g⁻¹)⁻¹)).sum, tl W (φ g⁻¹)⁻¹) := fun W hW => by
    induction W with
    | nil => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun _ => rfl⟩
    | cons T W ih =>
      rw [List.forall_mem_cons] at hW
      obtain ⟨⟨h, h'⟩, hW⟩ := hW
      convert h'.dec.add (ih hW) using 2 with g
      have : M T (φ g⁻¹)⁻¹ = M T (φ g) := by rw [← (k.hm.ker h).inv, inv_inv]
      exact Prod.ext (congrArg (· + _) (congrArg₂ trC (k.cf h).symm this)) (congrArg (· + _) (congrArg trace this))
  simpa using (key _ (st _ (st _ (j.good k H) c) c')).real j.hP hb k.hN k.td j.h1 (fun n hn z _ g hg => by
    have h2 := k.frb n z g hg
    have := H n hn _ ⟨(k.comp_ne_zero_and_lies_over hb z).1, rat_of_frb h2⟩
    rw [ts_eq_tl_inv_of_Frb j.hP hb j.hF.2.2.1 (fun T h => (j.hL T h).2.unr j.hS) (k.comp_ne_zero_and_lies_over hb z).1 h2, ← Complex.conj_eq_iff_im] at this
    simp only [inv_inv, tl_pwL_eq_pow, ← Complex.conj_eq_iff_im, map_pow, this]) hn hg
theorem FibrationFamilyData.up (hR : Res) (hA : ∀ a, Nice ka A a → RealTraceSystemsProperty ka kb l a) {X} (hX : X ∈ L) {n₀ z₀ la} (h0 : 1 ≤ n₀) (hz₀ : Deg ka z₀ n₀) (hl : ∀ x ∈ rt X z₀⁻¹, x = la) (c c' : ℕ) :
    ∃ (p : PushforwardCoinvariantData ka kb b (pw (pw X c) c') e r) (a : A), a ≠ 0 ∧ ∀ (io : PadicAlgCl l →+* ℂ) (t : ℝ), 0 < t → t ^ n₀ = ‖io la‖ → HasRealTraces ka kb L b io → IsPureOfModulus ka kb p.R0 a io ((t ^ c) ^ c') := by
  have hb := j.hF.1
  have hN := j.hF.2.2.1
  have hq := q2 hb
  have st := fun L => tensorPowerList_induction (L := L) (Ker S) (fun _ _ => rfl) fun _ _ => Ker.ker_tensor₂
  have hW := st _ (st _ (fun X h => (j.hL X h).2) c) c'
  have hV := power_mem_aux (power_mem_aux hX c) c'
  obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData j.hP j.h1 (of_fibre_bound_trivial_system j.hF ((hW _ hV).unr j.hS)) j.h j.hr
  obtain ⟨o⟩ := nonempty_pushforwardCoinvariantData j.hP j.h1 j.hF j.h j.hr
  obtain ⟨a1, Y, y1, y2, y3⟩ := j.exists_unramified_list_pushforward _ fun T h => hW T (List.mem_of_mem_erase (b := pw (pw X c) c') h)
  obtain ⟨a2, y4, hk⟩ := fd_ex hR (of_fibre_bound_trivial_system j.hF j.hS)
  obtain ⟨a, a0, d1, d2, d3, d4⟩ : ∃ a, a ≠ 0 ∧ p.a ∣ a ∧ o.a ∣ a ∧ a1 ∣ a ∧ a2 ∣ a := ⟨p.a * o.a * (a1 * a2), by simp [p.nice.1, o.nice.1, y1, y4],
    (dvd_mul_right _ _).mul_right _, (dvd_mul_left _ _).mul_right _, (dvd_mul_right _ _).mul_left _, (dvd_mul_left _ _).mul_left _⟩
  have N := nice_dvd p.nice d1 a0
  have uY : ∀ T ∈ p.R0 :: Y, T.Unr kb ka a := List.forall_mem_cons.2 ⟨unr_dvd p.u0 d1, fun T h => unr_dvd (y2 T h) d3⟩
  obtain ⟨a', L', c1, c2, c3, c4, c5⟩ := (hA a N).cons j.hP hb N p.R0 Y (uY _ (by simp)) fun T h => uY T (by simp [h])
  refine ⟨p, a', c1, fun io t t0 ht H n hn z hz g hg x hx => ?_⟩
  obtain ⟨T, hT, hx⟩ := (c4 _ _).1 hx
  suffices HasRealTraces ka kb (p.R0 :: Y) a io by
    obtain ⟨s, s0, hs⟩ := c5 io this T hT
    rw [hs n hn z hz g hg x hx, modulus_eq_of_pure_of_norm_roots j.hP j.hk hb (nice_dvd N c2 c1) (unr_dvd ((c3 T hT).2.unr p.u0) (d1.trans c2)) (c3 T hT).1.1 s0 (t := (t ^ c) ^ c') (by positivity) hs h0
      ((j.h.deg _ _).1 hz₀) fun y hy => ?_]
    rw [← map_inv] at hy
    rw [roots_tensorPower_eq_pow (roots_tensorPower_eq_pow hl c) c' y (sub_root p.bs (p.eq _) ((c4 _ _).2 ⟨T, hT, hy⟩)), map_pow, map_pow, norm_pow, norm_pow, ← ht]; ring
  intro n hn u hu
  obtain ⟨D, _, _, _, f, φ, k⟩ := hk u (mem_PQ_of_dvd d4 hu).1
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ j.hP hb N hu
  obtain ⟨m₀, hm₀⟩ := ps_ne (L := (o.R1.ev n u).map io) (Q := (Nat.card ka : ℂ) ^ n) (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) (by
    simpa using k.low hb (fun _ _ => rfl) j.hP j.h1 hN j.h o (unr_one b) one_pos isPureOfModulus_one hn (mem_PQ_of_dvd d2 hu))
  rw [ts_eq_tl_inv_of_Frb j.hP hb N uY hu.1 hg, ← pow_one g⁻¹, tl_pow_eq_ps, ← ps_map, ← Complex.conj_eq_iff_im, ← ps_map]
  refine ps_of_cnt (fun x => ps_cnt (m₀ + 1) fun m hm => ?_) le_rfl
  have hm' : 1 ≤ n * m := Nat.mul_pos hn (by omega)
  obtain ⟨z, z1, z2, z3⟩ : (RationalFibrePoints b (n * m) u).Nonempty := by
    by_contra! he
    have := o.tr _ hm' u (mem_PQ_mul (mem_PQ_of_dvd d2 hu) m)
    obtain ⟨g', hg'⟩ := j.h.surj (g ^ m)⁻¹
    rw [he, finsum_mem_empty, tr_pow j.hP hb o.nice o.u1 (mem_PQ_of_dvd d2 hu), tr_eq j.hP hb o.nice o.u0 (mem_PQ_of_dvd d2 hu).1 (isFrobenius_pow₂ hg m), ← hg', ← o.bs.tr (o.eq g'), ← ct,
      ct_eq_trace_of_trivial fun _ _ => rfl, tr_unit, eq_comm, sub_eq_zero] at this
    exact hm₀ m (by omega) (by rw [ps_map, ← this]; simp [pow_mul])
  obtain ⟨z, w, rfl⟩ := (k.bij _ hm').2.2 ⟨⟨z1, z2⟩, fun x hx => (z3 x).trans hx⟩
  obtain ⟨g', hg'⟩ := exists_frb_of_mem_PQ j.hP hb k.hN w
  have h2 := j.h.frb _ _ _ (k.frb _ _ _ hg')
  rw [show (z.comp f).comp (IsScalarTower.toAlgHom ka A B) = u from AlgHom.ext z3] at h2
  rw [ps_map, Complex.conj_eq_iff_im, ps_map, ← tl_pow_eq_ps, inv_pow, ← ts_eq_tl_inv_of_Frb j.hP hb N uY hu.1 (isFrobenius_pow₂ hg m), ts_eq_tl_inv_of_Frb j.hP hb N uY hu.1 h2, ← map_inv,
    ← j.ctr k H c c' hm' (deg_of_frb j.hP hb k.hN w.1 hg'), ((List.perm_cons_erase hV).map _).sum_eq, List.map_cons, List.sum_cons, ← y3, ct, p.bs.tr (p.eq _)]
  rfl
theorem FibrationFamilyData.main (hR : Res) (hA : ∀ a, Nice ka A a → RealTraceSystemsProperty ka kb l a) [IsIntegrallyClosed B] {X} (hX : X ∈ L) :
    ∃ a : A, a ≠ 0 ∧ ∀ io : PadicAlgCl l →+* ℂ, HasRealTraces ka kb L b io → ∃ t, 0 < t ∧ IsPureOfModulus ka kb X (b * algebraMap A B a) io t := by
  have hb := j.hF.1
  have hN := j.hF.2.2.1
  have := hN.2.1
  have := j.hF.2.1
  have kX := (j.hL X hX).2
  obtain ⟨n₀, z₀, la, h0, hz₀, l0, hl⟩ := cen j.hP hb (j.hL X hX).1
  choose N N1 N2 using fun c => unif (pw X c) (ImageFixingElements e)
  choose p a a0 hp using fun c => j.up hR hA hX h0 hz₀ hl c (N c)
  obtain ⟨a2, y4, hk⟩ := fd_ex hR (of_fibre_bound_trivial_system j.hF j.hS)
  refine ⟨a2 * ∏ c ∈ Finset.range (X.d + 1), a c, mul_ne_zero y4 (Finset.prod_ne_zero_iff.2 fun c _ => a0 c), fun io H => ?_⟩
  have t0 : 0 < ‖io la‖ ^ (n₀ : ℝ)⁻¹ := by have := (_root_.map_ne_zero io).2 l0; positivity
  have ht := Real.rpow_inv_natCast_pow (norm_nonneg (io la)) (show n₀ ≠ 0 by omega)
  generalize ‖io la‖ ^ (n₀ : ℝ)⁻¹ = t at t0 ht
  refine ⟨t, t0, fun n hn z hz g hg => ?_⟩
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hz
  obtain ⟨D, _, _, _, f, φ, k⟩ := hk (z.comp (IsScalarTower.toAlgHom ka A B)) hz.2.1
  obtain ⟨Y, y1, y2⟩ := j.fam k H hX
  obtain ⟨z', w, e'⟩ := (k.bij n hn).2.2 (show z ∈ _ from ⟨⟨hz.1, rat_of_frb hg⟩, fun _ h => h⟩)
  rw [← ev_eq j.hP hb hN (kX.unr j.hS) hz.1 hg, ← show z'.comp f = z from e', ← k.ev hb kX j.hP hN (kX.unr j.hS) w]
  refine (pure_of j.hP hb k.hN k.td j.hC t0 _ Y y1 y2 fun T hT n hn y _ g hg => ?_).ev hn w.1
  have hle : T.d ≤ X.d := hT.le
  obtain ⟨m, m1, m2⟩ := exists_det_pow_eq_one_on_geometric j.hk hb k.hN (hT.ker.unr (y1 _ (by simp)))
  obtain ⟨U, U', q1, q2⟩ := hT
  have ei := eig_det X φ (M T) U U' q1 q2
  have kp : ∀ Z c, Ker S Z → Ker S (pw Z c) := fun Z c h => tensorPowerList_induction (L := [Z]) (Ker S) (fun _ _ => rfl) (fun _ _ => Ker.ker_tensor₂) (by simpa using h) c _ (power_mem_aux (by simp) c)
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
  obtain ⟨C, -, d2, d3⟩ := k.conj hb hn (deg_of_frb j.hP hb k.hN (by simp) hg)
  have := hp T.d io t t0 ht H n hn _ (d3 _ ((d2 ((y.comp f).comp (IsScalarTower.toAlgHom ka A B))).2 (k.comp_ne_zero_and_lies_over hb y).2) _ (hz.2.2 T.d (Finset.mem_range.2 (by omega)))).1 _
    (j.h.frb _ _ _ (k.frb _ _ _ hg)) ((M T g⁻¹).det ^ N T.d) (eig.2 ⟨x, fun e => v0 (by simp [e]), (p T.d).bs.inj (by
      rw [← map_inv, vecMul_vecMul, (p T.d).eq, ← vecMul_vecMul, ← (k.hm.ker kV).inv, hv, smul_vecMul])⟩)
  rwa [map_pow, norm_pow, pow_right_comm _ _ n, pow_right_comm _ _ n, pow_left_inj₀ (norm_nonneg _) (by positivity) (by have := N1 T.d; omega)] at this
end PadicSections.G.FunctionFieldLanglands.GenericPurity
