import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.MeanValue.RealSystems
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem sep {B C T L : Multiset ℂ} {ρ : ℝ} (h0 : 0 < ρ) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → ps B n - ps C n = ps T n - ps L n) (hB : ∀ x ∈ B, ‖x‖ = ρ) (hT : ∀ x ∈ T, ‖x‖ = ρ)
    (hC : ∀ x ∈ C, ‖x‖ < ρ) (hL : ∀ x ∈ L, ‖x‖ < ρ) : B = T :=
  (le_total B.card T.card).elim (fun e => (cntTop h0 n₀ h hB hT hL e).1) fun e => (cntTop h0 n₀ (fun n hn => (h n hn).symm) hT hB hC e).1.symm
omit [IsDomain A] in
theorem mem_PQ_of_dvd {a a' : A} (h : a ∣ a') {n : ℕ} {z} (hz : z ∈ RationalPointsOfBasicOpen ka kb a' n) : z ∈ RationalPointsOfBasicOpen ka kb a n := ⟨fun e => hz.1 (eq_zero_of_zero_dvd (e ▸ _root_.map_dvd z h)), hz.2⟩
theorem of_fibre_bound_trivial_system [Algebra A B] {b : B} {e} (h : PushforwardHypotheses ka kb b (LocalSystemEquidistribution.one l B) (A := A) e) {X : LadicGaloisSystem l B} (hu : X.Unr kb ka b) : PushforwardHypotheses ka kb b X e :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hu⟩
section
variable [Algebra A B] [IsScalarTower ka A B] {b : B} {X : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {r} (p : PushforwardCoinvariantData ka kb b X e r)
theorem PushforwardCoinvariantData.ps (hP : Pts) (hb : Base ka kb l) (io : PadicAlgCl l →+* ℂ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {u} (hu : u ∈ RationalPointsOfBasicOpen ka kb p.a n) (hf : (RationalFibrePoints b (n * m) u).Finite) :
    ∑ᶠ z ∈ RationalFibrePoints b (n * m) u, io (X.tr (n * m) z) = ps (((p.R0.ev n u).map io).map ((Nat.card ka : ℂ) ^ n * ·)) m - ps ((p.R1.ev n u).map io) m := by
  have := congrArg io (p.tr _ (Nat.mul_pos hn hm) u (mem_PQ_mul hu m))
  rw [tr_pow hP hb p.nice p.u0 hu, tr_pow hP hb p.nice p.u1 hu] at this
  rw [ps_smul, ps_map, ps_map, ← pow_mul]
  exact ((io.toAddMonoidHom.map_finsum_mem _ hf).symm.trans this).trans (by simp)
theorem PushforwardCoinvariantData.ct (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r) (hr : ∀ g x, g (e x) = e (r g x)) (g) : ct (GeometricElements B) X g = ct (GeometricElements A) p.R0 (r g) := by
  refine p.bs.trD (p.eq g) (fun v hv => mem_cofix_iff.2 fun g hg => mem_cofix_iff.1 hv g ((h.geo g).2 (by rw [(nf_iff hr g).1 hg]; exact fun _ _ => rfl))) (fun y => ?_) (st_cofix_of_nl nl_ge _ trivial)
  rw [mem_cofix_iff, mem_cofix_iff, h.surj.forall]
  refine forall_congr' fun g => imp_congr (h.geo g).symm ?_
  rw [vecMul_vecMul, ← p.eq, ← vecMul_vecMul]
  exact ⟨fun e => by rw [e], p.bs.inj⟩
theorem PushforwardCoinvariantData.r1b (hP : Pts) (h1 : PushforwardRelDimOne) (hR : Res) (hA : ∀ a, Nice ka A a → RealTraceSystemsProperty ka kb l a) (hF : PushforwardHypotheses ka kb b X e) (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r)
    (hr : ∀ g x, g (e x) = e (r g x)) {d : ℕ} (hd : Algebra.trdeg ka B = d) {io} (hp : IsPureOfModulus ka kb X b io 1) : ∃ (a : A) (t : ℝ), a ≠ 0 ∧ p.a ∣ a ∧ 1 ≤ t ∧ t < Nat.card ka ∧
      ∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (p.R1.tr n u)‖ ≤ p.R1.d * t ^ n := by
  obtain ⟨aR, a0, hk⟩ := fd_ex hR hF
  obtain ⟨hb, f1, hN, f3, f4, f5, hu⟩ := hF
  have hu' := Ker.dual.unr hu
  obtain ⟨p'⟩ := nonempty_pushforwardCoinvariantData hP h1 ⟨hb, f1, hN, f3, f4, f5, hu'⟩ h hr
  have hq := q2 hb
  have := hN.2.1
  obtain ⟨C, hC⟩ := exists_ncard_rational_points_le hP hb hd
  have d1 : p.a ∣ p.a * p'.a * aR := Dvd.intro _ (mul_assoc _ _ _).symm
  have d2 : p'.a ∣ p.a * p'.a * aR := (dvd_mul_left _ _).mul_right _
  have d3 : aR ∣ p.a * p'.a * aR := dvd_mul_left _ _
  have N1 := nice_dvd p.nice d1 (mul_ne_zero (mul_ne_zero p.nice.1 p'.nice.1) a0)
  generalize p.a * p'.a * aR = a1 at d1 d2 d3 N1
  have hp' : IsPureOfModulus ka kb (dual X) b io 1 := by simpa using hp.dual
  have low : ∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen ka kb a1 n, (∀ x ∈ p.R1.ev n u, ‖io x‖ < Nat.card ka ^ n) ∧ ∀ x ∈ p'.R1.ev n u, ‖io x‖ < Nat.card ka ^ n := fun n hn u hz => by
    obtain ⟨D, _, _, _, f, φ, k⟩ := hk u (mem_PQ_of_dvd d3 hz).1
    simpa using And.intro (k.low hb (fun _ h => h) hP h1 hN h p hu one_pos hp hn (mem_PQ_of_dvd d1 hz)) (k.low hb Ker.dual hP h1 hN h p' hu' one_pos hp' hn (mem_PQ_of_dvd d2 hz))
  obtain ⟨a, L, c1, c2, c3, c4, c5⟩ := (hA _ N1).cons hP hb N1 p.R1 [p'.R1] (unr_dvd p.u1 d1) (by simpa using unr_dvd p'.u1 d2)
  have N2 := nice_dvd N1 c2 c1
  replace c5 := c5 io fun n hn u hz => by
    have e1 : ∀ m, 1 ≤ m → GenericPurity.ps ((((p.R0.ev n u).map io).map ((Nat.card ka : ℂ) ^ n * ·)).map (starRingEnd ℂ)) m - GenericPurity.ps (((p.R1.ev n u).map io).map (starRingEnd ℂ)) m =
        GenericPurity.ps (((p'.R0.ev n u).map io).map ((Nat.card ka : ℂ) ^ n * ·)) m - GenericPurity.ps ((p'.R1.ev n u).map io) m := fun m hm => by
      have hf := (hC _ (Nat.mul_pos hn hm) (RationalFibrePoints b (n * m) u) fun z hz => hz.2.1).1
      rw [ps_map, ps_map (starRingEnd ℂ), ← map_sub, ← p.ps hP hb io hn hm (mem_PQ_of_dvd d1 hz) hf, ← p'.ps hP hb io hn hm (mem_PQ_of_dvd d2 hz) hf]
      refine ((starRingEnd ℂ).toAddMonoidHom.map_finsum_mem _ hf).trans (finsum_mem_congr rfl fun z hz => ?_)
      simpa using tr_dual hP hb hN hu hp (Nat.mul_pos hn hm) ⟨hz.1, hz.2.1⟩
    have e2 := sep (ρ := Nat.card ka ^ n) (by positivity) 1 e1
      (by simp only [Multiset.forall_mem_map_iff]; intro x hx; simp [(p.pu hP hb h hN one_pos hp).ev hn (mem_PQ_of_dvd d1 hz).1 x hx])
      (by simp only [Multiset.forall_mem_map_iff]; intro x hx; simp [(p'.pu hP hb h hN one_pos hp').ev hn (mem_PQ_of_dvd d2 hz).1 x hx])
      (by simpa using (low n hn u hz).1) (by simpa using (low n hn u hz).2)
    have e3 := e1 1 le_rfl
    rw [e2, sub_right_inj, ps_map, ps_map, ps_map, ps_one, ps_one] at e3
    simp [ts, LadicGaloisSystem.tr, ← e3]
  have c6 : ∀ T ∈ L, ∃ s : ℝ, 0 < s ∧ s < Nat.card ka ∧ IsPureOfModulus ka kb T a io s := fun T hT => by
    obtain ⟨s, s1, s2⟩ := c5 T hT
    refine ⟨s, s1, ?_, s2⟩
    obtain ⟨n, hn, u, hz⟩ := pt_ex hb c1
    obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb N2 hz
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 ((c3 T hT).1.1.trans (card_system_eigenvalues T g⁻¹).ge)
    have := (low n hn u (mem_PQ_of_dvd c2 hz)).1 x (by rw [ev_eq hP hb p.nice p.u1 (mem_PQ_of_dvd (d1.trans c2) hz).1 hg]; exact (c4 _ _).2 ⟨T, hT, hx⟩)
    rw [s2 n hn u hz.1 g hg x hx] at this
    exact lt_of_pow_lt_pow_left₀ n (by positivity) this
  obtain ⟨t, t1, t2, t3⟩ : ∃ t : ℝ, 1 ≤ t ∧ t < Nat.card ka ∧ ∀ T ∈ L, ∃ s, 0 < s ∧ s ≤ t ∧ IsPureOfModulus ka kb T a io s := by
    clear c3 c4 c5
    induction L with
    | nil => exact ⟨1, le_rfl, by exact_mod_cast hq, by simp⟩
    | cons T L ih =>
      rw [List.forall_mem_cons] at c6
      obtain ⟨⟨s, s1, s2, s3⟩, c6⟩ := c6
      obtain ⟨t, t1, t2, t3⟩ := ih c6
      exact ⟨max t s, le_max_of_le_left t1, max_lt t2 s2, List.forall_mem_cons.2 ⟨⟨s, s1, le_max_right _ _, s3⟩, fun T h => (t3 T h).imp fun _ h => ⟨h.1, le_max_of_le_left h.2.1, h.2.2⟩⟩⟩
  refine ⟨a, t, c1, d1.trans c2, t1, t2, fun n hn u hz => tr_le (by positivity) fun x hx => ?_⟩
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb N2 hz
  rw [ev_eq hP hb p.nice p.u1 (mem_PQ_of_dvd (d1.trans c2) hz).1 hg] at hx
  obtain ⟨T, hT, hx⟩ := (c4 _ _).1 hx
  obtain ⟨s, s1, s2, s3⟩ := t3 T hT
  rw [s3 n hn u hz.1 g hg x hx]; gcongr
end
end PadicSections.G.FunctionFieldLanglands.GenericPurity
