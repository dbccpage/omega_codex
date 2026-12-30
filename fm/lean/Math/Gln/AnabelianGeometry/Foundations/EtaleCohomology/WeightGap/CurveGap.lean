import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CurveCase
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem ct_eq_trace_of_trivial {H : Set (FractionFieldGaloisGroup A)} {X : LadicGaloisSystem l A} (h : ∀ g ∈ H, M X g = 1) (g) : ct H X g = (M X g).trace := by
  rw [ct, show X.cofix H = ⊤ from eq_top_iff.2 fun v _ => mem_cofix_iff.2 fun g hg => by simp [h g hg], traceOnSubmodule_top]
theorem tr_dual (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) {X : LadicGaloisSystem l A} (hu : X.Unr kb ka a) {io s} (hp : IsPureOfModulus ka kb X a io s) {n : ℕ} (hn : 1 ≤ n) {z}
    (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : (starRingEnd ℂ) (io (X.tr n z)) = ((s ^ n) ^ 2 : ℝ) * io ((dual X).tr n z) := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hz
  rw [LadicGaloisSystem.tr, LadicGaloisSystem.tr, ev_eq hP hb hN hu hz.1 hg, ev_eq hP hb hN (Ker.dual.unr hu) hz.1 hg, system_eigenvalues_dual, system_eigenvalues_inv X g⁻¹]
  simp only [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun x hx => ?_)
  have h0 : io x ≠ 0 := (_root_.map_ne_zero io).2 fun e => zero_notMem_system_eigenvalues _ _ (e ▸ hx)
  rw [← hp n hn z hz.1 g hg x hx, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [Function.comp, map_inv₀]; field_simp
theorem tr_ten_eq_mul_of_unramified (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) {X Y : LadicGaloisSystem l A} (hu : X.Unr kb ka a) (hu' : Y.Unr kb ka a) {n : ℕ} {z}
    (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : (tensorSystem X Y).tr n z = X.tr n z * Y.tr n z := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hz
  rw [tr_eq hP hb hN (unramified_tensor₅ hu hu') hz.1 hg, tr_eq hP hb hN hu hz.1 hg, tr_eq hP hb hN hu' hz.1 hg, trace_tensorSystem₂]
theorem tr_one' (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) {n : ℕ} {z} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : (LocalSystemEquidistribution.one l A).tr n z = 1 := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hz
  rw [tr_eq hP hb hN (unr_one a) hz.1 hg, tr_unit]
theorem ExtensionSplitOnSubset.tr2 (hP : Pts) (hb : Base ka kb l) {a : A} (hN : Nice ka A a) {H} {Z S Q : LadicGaloisSystem l A} (x : ExtensionSplitOnSubset H Z S Q) (hu : Z.Unr kb ka a) {n : ℕ} {z}
    (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : Z.tr n z = S.tr n z + Q.tr n z := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hz
  rw [tr_eq hP hb hN hu hz.1 hg, tr_eq hP hb hN (x.ks.unr hu) hz.1 hg, tr_eq hP hb hN (x.kq.unr hu) hz.1 hg, x.tr]
theorem simple_one : (LocalSystemEquidistribution.one l A).Simple := ⟨le_rfl, eq_top_iff.2 fun Y _ => by
  have : Y = Y (0 : Fin 1) (0 : Fin 1) • M (LocalSystemEquidistribution.one l A) 1 := by
    ext (i : Fin 1) (j : Fin 1); rw [Subsingleton.elim i 0, Subsingleton.elim j 0, map_one]; exact (mul_one _).symm
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩
variable [Algebra A B] [IsScalarTower ka A B] {b : B} {u : A →ₐ[ka] kb} {c : ℕ} {F : FractionFieldGaloisGroup B} (k : CurveCaseTraceData l b u c F) {io : PadicAlgCl l →+* ℂ} {s : ℝ} {X : LadicGaloisSystem l B}
include k
theorem CurveCaseTraceData.fin {m : ℕ} (hm : 1 ≤ m) : (RationalFibrePoints b (c * m) u).Finite := (k.bd.choose_spec m hm).1
theorem CurveCaseTraceData.traceSum_eq_sum_toFinset {m : ℕ} (hm : 1 ≤ m) (X : LadicGaloisSystem l B) : su b u c io X m = ∑ z ∈ (k.fin hm).toFinset, io (X.tr (c * m) z) := finsum_mem_eq_finite_toFinset_sum _ _
omit k in
theorem CurveCaseTraceData.pq (_ : CurveCaseTraceData l b u c F) {m : ℕ} {hf : (RationalFibrePoints b (c * m) u).Finite} {z} (hz : z ∈ hf.toFinset) : z ∈ RationalPointsOfBasicOpen ka kb b (c * m) := have := (Set.Finite.mem_toFinset _).1 hz; ⟨this.1, this.2.1⟩
variable (io) in
theorem CurveCaseTraceData.unit : ∃ L : Multiset ℂ, ∀ m, 1 ≤ m → su b u c io (LocalSystemEquidistribution.one l B) m = ps {(Nat.card ka : ℂ) ^ c} m - ps L m := by
  obtain ⟨T, L, h1, h2, -⟩ := k.pd _ io 1 one_pos (unr_one b) isPureOfModulus_one
  exact ⟨L, fun m hm => by rw [h1 m hm, h2, ct_eq_trace_of_trivial fun _ _ => rfl, tr_unit]; simp⟩
theorem CurveCaseTraceData.count_le_count_of_norm_ge (hs : 0 < s) (hX : X.Simple) (hu : X.Unr kb ka b) (hp : IsPureOfModulus ka kb X b io s) {B2 B1 : Multiset ℂ} (h : ∀ m, 1 ≤ m → su b u c io X m = ps B2 m - ps B1 m)
    (h2 : ∀ x ∈ B2, ‖x‖ = (Nat.card ka * s) ^ c) {β : ℂ} (hβ : (Nat.card ka * s) ^ c ≤ ‖β‖) : B1.count β ≤ B2.count β := by
  have hq : (0 : ℝ) < Nat.card ka := by have := q2 k.hb; positivity
  rcases hβ.lt_or_eq with hβ | hβ
  · obtain ⟨C, hC⟩ := k.bd
    refine (bdd (c := C * X.d) (by positivity) (fun m hm => ?_) hβ).ge
    rw [← h m hm]
    refine (fs_le (hC m hm).1 fun z hz => tr_le (t := s ^ (c * m)) (by positivity) fun x hx => (hp.ev (Nat.mul_pos k.hc hm) hz.1 x hx).le).trans ?_
    have : ((RationalFibrePoints b (c * m) u).ncard : ℝ) ≤ C * (Nat.card ka ^ c) ^ m := by exact_mod_cast (hC m hm).2
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    ring
  by_contra! hlt
  have β0 : β ≠ 0 := norm_pos_iff.1 (hβ ▸ by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Nat.card ka ^ c := ⟨_, rfl⟩
  have hQ' : (Nat.card ka : ℂ) ^ c = Q := by simp [hQ]
  have Q0 : 0 < Q := hQ ▸ by positivity
  rw [mul_pow, ← hQ] at hβ h2
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, γ * β = Q := ⟨Q / β, div_mul_cancel₀ _ β0⟩
  have γ1 : ‖γ‖ * s ^ c = 1 := by
    have := congrArg norm hγ
    rw [norm_mul, ← hβ, Complex.norm_real, Real.norm_of_nonneg Q0.le] at this
    exact mul_left_cancel₀ Q0.ne' (by linarith)
  have γ0 : γ ≠ 0 := by rintro rfl; simp at γ1
  obtain ⟨L1, e1⟩ := k.unit io
  obtain ⟨T, L, e2, -, -, e3, e4⟩ := k.pd _ io _ (by positivity) (unramified_tensor₅ hu (Ker.dual.unr hu)) (hp.pure_tensor hp.dual)
  obtain ⟨la, l1, l2⟩ := exists_invariant_functional_tensor_dual X hX
  have e4 := e4 la l1 l2
  rw [hQ'] at e1 e2
  have c1 : ∀ D : Multiset ℂ, (D.map (γ * ·)).count (Q : ℂ) = D.count β := fun D => hγ ▸ Multiset.count_map_eq_count' _ D (mul_right_injective₀ γ0) β
  have c2 : ∀ D : Multiset ℂ, (D.map (starRingEnd ℂ)).count (Q : ℂ) = D.count (Q : ℂ) := fun D => by
    simpa using Multiset.count_map_eq_count' _ D (starRingEnd ℂ).injective Q
  have c3 : (T.map ((Q : ℂ) * ·)).count (Q : ℂ) = T.count 1 := by
    simpa using Multiset.count_map_eq_count' _ T (mul_right_injective₀ (Complex.ofReal_ne_zero.2 Q0.ne')) 1
  have n1 : ∀ x ∈ B2, ‖γ‖ * ‖x‖ = Q := fun x hx => by rw [h2 x hx, mul_left_comm, γ1, mul_one]
  have key := fun n => eq_zero_of_nonneg_powerSum_pringsheim (ρ := Q) (n := n) (s := fun m => ∑ᶠ z ∈ RationalFibrePoints b (c * m) u, ‖1 + γ ^ m * io (X.tr (c * m) z)‖ ^ 2)
    (B := {(Q : ℂ)} + B2.map (γ * ·) + (B2.map (γ * ·)).map (starRingEnd ℂ) + T.map ((Q : ℂ) * ·)) (C := L1 + B1.map (γ * ·) + (B1.map (γ * ·)).map (starRingEnd ℂ) + L)
    (fun m => finsum_nonneg fun _ => finsum_nonneg fun _ => by positivity) (fun m hm => by
      have : su b u c io (LocalSystemEquidistribution.one l B) m + γ ^ m * su b u c io X m + starRingEnd ℂ (γ ^ m * su b u c io X m) + su b u c io (tensorSystem X (dual X)) m =
          ((∑ z ∈ (k.fin hm).toFinset, ‖1 + γ ^ m * io (X.tr (c * m) z)‖ ^ 2 : ℝ) : ℂ) := by
        simp only [k.traceSum_eq_sum_toFinset hm, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have d := tr_dual k.hP k.hb k.hN hu hp (Nat.mul_pos k.hc hm) (k.pq hz)
        have g1 : γ ^ m * starRingEnd ℂ (γ ^ m) * ((s ^ (c * m)) ^ 2 : ℝ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← mul_pow, norm_pow, pow_mul, ← mul_pow, γ1]; simp
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, tr_one' k.hP k.hb k.hN (k.pq hz), tr_ten_eq_mul_of_unramified k.hP k.hb k.hN hu (Ker.dual.unr hu) (k.pq hz)]
        simp only [map_add, map_mul, map_one, d]
        linear_combination (-io (X.tr (c * m) z) * io ((dual X).tr (c * m) z)) * g1
      rw [finsum_mem_eq_finite_toFinset_sum _ (k.fin hm), ← this, e1 m hm, h m hm, e2 m hm]
      simp only [ps_add, ps_map, ps_smul, map_mul, map_sub]; ring)
    (by
      simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton]
      rintro _ (((rfl | ⟨x, hx, rfl⟩) | ⟨_, ⟨x, hx, rfl⟩, rfl⟩) | ⟨x, hx, rfl⟩)
      · simp [Q0.le]
      · simp [n1 x hx]
      · simp [n1 x hx]
      · simp [e3 x hx, Q0.le, hs.ne'])
    (by simp only [Multiset.count_add, c1, c2, c3, Multiset.count_singleton_self]; omega)
  obtain ⟨m, hm, z, hz⟩ := k.pt
  have := ps_cnt (B := {1} + ((X.ev (c * m) z).map io).map (γ ^ m * ·)) (C := 0) 1 (fun j hj => by
    have h3 := key (m * j) (Nat.mul_pos hm hj)
    have hz' := mem_PQ_mul (show z ∈ RationalPointsOfBasicOpen ka kb b (c * m) from ⟨hz.1, hz.2.1⟩) j
    simp only [finsum_mem_eq_finite_toFinset_sum _ (k.fin (Nat.mul_pos hm hj))] at h3
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h3 z ((Set.Finite.mem_toFinset _).2 ⟨hz.1, mul_assoc c m j ▸ hz'.2, hz.2.2⟩)
    rw [← mul_assoc, tr_pow k.hP k.hb k.hN hu ⟨hz.1, hz.2.1⟩] at this
    rw [ps_add, ps_smul, ps_map, ← pow_mul]
    simpa using this) one_ne_zero
  simp at this
variable (io) in
theorem CurveCaseTraceData.unit2 : ∃ L : Multiset ℂ, (∀ x ∈ L, ‖x‖ < Nat.card ka ^ c) ∧ ∀ m, 1 ≤ m → su b u c io (LocalSystemEquidistribution.one l B) m = ((Nat.card ka : ℂ) ^ c) ^ m - ps L m := by
  obtain ⟨L, h⟩ := k.unit io
  refine ⟨L, fun x hx => not_le.1 fun hle => ?_, by simpa using h⟩
  have h1 := k.count_le_count_of_norm_ge one_pos simple_one (unr_one b) isPureOfModulus_one h (by simp) (β := x) (by simpa using hle)
  have h2 := Multiset.count_pos.2 hx
  obtain rfl := Multiset.mem_singleton.1 (Multiset.count_pos.1 (h2.trans_le h1))
  obtain ⟨m, hm, z, hz⟩ := k.pt
  have := eq_zero_of_nonneg_powerSum_pringsheim (ρ := Nat.card ka ^ c) (s := fun m => (RationalFibrePoints b (c * m) u).ncard) (fun _ => by positivity) (fun m hm => by
    rw [← h m hm, k.traceSum_eq_sum_toFinset hm, Finset.sum_congr rfl fun z hz => congrArg io (tr_one' k.hP k.hb k.hN (k.pq hz)), Set.ncard_eq_toFinset_card _ (k.fin hm)]; simp)
    (by simp) (by simpa using Nat.succ_le_of_lt h2) hm
  exact (Set.ncard_ne_zero_of_mem hz (k.fin hm)) (by exact_mod_cast this)
theorem CurveCaseTraceData.eff (hs : 0 < s) (X : LadicGaloisSystem l B) : X.Unr kb ka b → IsPureOfModulus ka kb X b io s → ∃ B2 B1 : Multiset ℂ, (∀ x ∈ B2, ‖x‖ = (Nat.card ka * s) ^ c) ∧
    (∀ x ∈ B1, ‖x‖ < (Nat.card ka * s) ^ c) ∧ ∀ m, 1 ≤ m → su b u c io X m = ps B2 m - ps B1 m := by
  refine ind (H := ∅) (fun X => X.Unr kb ka b → IsPureOfModulus ka kb X b io s → ∃ B2 B1 : Multiset ℂ, (∀ x ∈ B2, ‖x‖ = (Nat.card ka * s) ^ c) ∧
    (∀ x ∈ B1, ‖x‖ < (Nat.card ka * s) ^ c) ∧ ∀ m, 1 ≤ m → su b u c io X m = ps B2 m - ps B1 m) (fun Z h _ _ => ⟨0, 0, by simp, by simp, fun m hm => ?_⟩) ?_ X (ss0 X)
  · simp [su, LadicGaloisSystem.tr, fun z => Multiset.card_eq_zero.1 (Nat.le_zero.1 (h ▸ ev_card (ka := ka) (kb := kb) Z (c * m) z))]
  intro Z S Q x hQ ih hu hp
  obtain ⟨B2, B1, a1, a2, a3⟩ := ih (x.ks.unr hu) (hp.le fun g => by simp [x.rt])
  have hp' : IsPureOfModulus ka kb Q b io s := hp.le fun g => by simp [x.rt]
  obtain ⟨T, L, e1, -, -, e2, -⟩ := k.pd Q io s hs (x.kq.unr hu) hp'
  simp only [← ps_smul] at e1
  have e3 : ∀ y ∈ T.map ((Nat.card ka : ℂ) ^ c * ·), ‖y‖ = (Nat.card ka * s) ^ c := by
    simp only [Multiset.forall_mem_map_iff]; intro y hy; simp [e2 y hy, mul_pow]
  generalize T.map ((Nat.card ka : ℂ) ^ c * ·) = T at e1 e3
  refine ⟨B2 + (T - L), B1 + (L - T), fun y hy => (Multiset.mem_add.1 hy).elim (a1 y) fun h => e3 y (Multiset.mem_of_le tsub_le_self h),
    fun y hy => (Multiset.mem_add.1 hy).elim (a2 y) fun h => not_le.1 fun hle => ?_, fun m hm => ?_⟩
  · have := k.count_le_count_of_norm_ge hs hQ (x.kq.unr hu) hp' e1 e3 hle
    have := Multiset.count_pos.2 h
    rw [Multiset.count_sub] at this; omega
  · have : su b u c io Z m = su b u c io S m + su b u c io Q m := by
      simp only [k.traceSum_eq_sum_toFinset hm, ← Finset.sum_add_distrib, ← map_add]
      exact Finset.sum_congr rfl fun z hz => congrArg io (x.tr2 k.hP k.hb k.hN hu (k.pq hz))
    rw [this, a3 m hm, e1 m hm, ← ps_sub T L, ps_add, ps_add]; ring
theorem CurveCaseTraceData.gap (hs : 0 < s) (hu : X.Unr kb ka b) (hp : IsPureOfModulus ka kb X b io s) : ∃ L : Multiset ℂ, (∀ x ∈ L, ‖x‖ < (Nat.card ka * s) ^ c) ∧
    ∀ m, 1 ≤ m → su b u c io X m = ((Nat.card ka : ℂ) ^ c) ^ m * io (ct (GeometricElements B) X (F ^ m)⁻¹) - ps L m := by
  have hq : (0 : ℝ) < Nat.card ka := by have := q2 k.hb; positivity
  obtain ⟨T, L, e1, e2, -, e3, -⟩ := k.pd X io s hs hu hp
  refine ⟨L, ?_, fun m hm => by rw [e1 m hm, e2]⟩
  obtain ⟨S, Q, x, bs, -⟩ := exists_extension_of_invariant_submodule (st_cofix_of_nl (Z := X) nl_ge)
  obtain ⟨B2, B1, a1, a2, a3⟩ := k.eff hs Q (x.kq.unr hu) (hp.le fun g => by simp [x.rt])
  obtain ⟨L1, b1, b2⟩ := k.unit2 io
  refine (cntTop (B := 0) (T := B2) (L := B1 + mm T L1) (by positivity) 1 (fun m hm => ?_) (by simp) a1 (fun y hy => (Multiset.mem_add.1 hy).elim (a2 y) fun h => ?_) (by simp)).2
  · have : su b u c io X m = ps T m * su b u c io (LocalSystemEquidistribution.one l B) m + su b u c io Q m := by
      simp only [k.traceSum_eq_sum_toFinset hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ k.hP k.hb k.hN (k.pq hz)
      rw [x.tr2 k.hP k.hb k.hN hu (k.pq hz), tr_one' k.hP k.hb k.hN (k.pq hz), e2, ct_ge_inv_eq_of_deg_eq X (deg_pow k.hF m) (deg_of_frb k.hP k.hb k.hN (k.pq hz).1 hg), ct, bs.tr (x.hI _),
        tr_eq k.hP k.hb k.hN (x.ks.unr hu) (k.pq hz).1 hg]; simp
    rw [e1 m hm, a3 m hm, b2 m hm] at this
    rw [ps_add, powerSum_pairwiseMul, ps_zero]; linear_combination this
  · obtain ⟨w, hw, z, hz, rfl⟩ := mem_pairwiseMul.1 h
    rw [norm_mul, e3 w hw, mul_pow, mul_comm]
    exact mul_lt_mul_of_pos_right (b1 z hz) (by positivity)
end PadicSections.G.FunctionFieldLanglands.GenericPurity
