import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.MeanValue.TraceBound
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Subquotients
import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem cen (hP : Pts) (hb : Base ka kb l) [Algebra.FiniteType ka B] [IsIntegrallyClosed B] {X : LadicGaloisSystem l B} (hs : X.Simple) :
    ∃ (n : ℕ) (z : FractionFieldGaloisGroup B) (la : PadicAlgCl l), 1 ≤ n ∧ Deg ka z n ∧ la ≠ 0 ∧ ∀ x ∈ rt X z⁻¹, x = la := by
  obtain ⟨A, e, a1, a2, a3, a4⟩ := FibrationArgument.const (ka := ka) (B := B)
  have := trdeg_eq_zero_iff.1 a2
  have : Finite A := fin_alg hb
  obtain ⟨r, h, -⟩ := exists_isGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) e a3 a4
  obtain ⟨c, F, c1, c2, -, -, -, c6⟩ := fld (A := A) hP hb
  obtain ⟨F, rfl⟩ := h.surj F
  have : T1Space (FractionFieldGaloisGroup A) := (FibrationGenerators.t2 (A := A)).t1Space
  obtain ⟨n, hn, g, hg, H⟩ := LocalSystemEquidistribution.cen_holds l (FractionFieldGaloisGroup B) r.ker F 1 (fun _ => X.d) (fun _ => X.ρ) (isClosed_singleton.preimage h.cont) (by
    have := c6 ((r.ker ⊔ Subgroup.zpowers F).topologicalClosure.map r) (h.cont.isClosedMap _ (Subgroup.isClosed_topologicalClosure _))
      ⟨F, Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers F)), rfl⟩
    rw [← Subgroup.comap_map_eq_self (le_sup_left.trans (Subgroup.le_topologicalClosure (r.ker ⊔ Subgroup.zpowers F))), this, Subgroup.comap_top])
    (fun _ => X.cont) (X.fin.imp fun _ h => ⟨h.1, fun _ => h.2⟩) fun _ => hs.2
  obtain ⟨la, hl⟩ := scal hs.2 (M X (F ^ n * g)⁻¹) (by
    rintro _ ⟨k, rfl⟩
    have := congrArg Units.val (Subgroup.mem_center_iff.1 (inv_mem (H 0)) (X.ρ k))
    rw [← map_inv] at this; exact this)
  have h2 : ∀ x ∈ rt X (F ^ n * g)⁻¹, x = la := fun x hx => by
    obtain ⟨v, h0, hv⟩ := eig.1 hx
    rw [hl, vecMul_smul, vecMul_one] at hv
    exact (smul_left_injective _ h0 hv).symm
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (hs.1.trans (card_system_eigenvalues X (F ^ n * g)⁻¹).ge)
  refine ⟨c * n, F ^ n * g, la, Nat.mul_pos c1 hn, (h.deg _ _).2 ?_, fun e => zero_notMem_system_eigenvalues _ _ (e ▸ h2 x hx ▸ hx), h2⟩
  rw [map_mul, show r g = 1 from hg, mul_one, map_pow]; exact deg_pow c2 n
theorem det_norm {X : LadicGaloisSystem l A} {g} {io : PadicAlgCl l →+* ℂ} {t : ℝ} (h : ∀ x ∈ rt X g, ‖io x‖ = t) : ‖io (M X g).det‖ = t ^ X.d := by
  rw [det_eq_prod_rt, ← card_system_eigenvalues X g]
  generalize rt X g = s at h
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [h x (by simp), ih fun y hy => h y (by simp [hy]), pow_succ']
variable {a : A} {io : PadicAlgCl l →+* ℂ}
theorem exists_det_pow_eq_one_on_geometric (hk : WeightZeroRankOne) (hb : Base ka kb l) (hN : Nice ka A a) {X : LadicGaloisSystem l A} (hu : X.Unr kb ka a) : ∃ m, 1 ≤ m ∧ ∀ g ∈ GeometricElements A, (M X g).det ^ m = 1 := by
  obtain ⟨Y, a1, a2, a3⟩ := exists_determinant_system X
  have : Finite ((GeS A).map Y.ρ) := hk ka kb l A a Y hb hN (a2.unr hu) a1
  refine ⟨Nat.card ((GeS A).map Y.ρ), Nat.card_pos, fun g hg => ?_⟩
  have := congrArg (fun x : (GeS A).map Y.ρ => x.1.1.det) (pow_card_eq_one' (x := (⟨_, g, hg, rfl⟩ : (GeS A).map Y.ρ)))
  simpa [← a3, M_eq] using this
theorem modulus_eq_of_pure_of_norm_roots (hP : Pts) (hk : WeightZeroRankOne) (hb : Base ka kb l) (hN : Nice ka A a) {X : LadicGaloisSystem l A} (hu : X.Unr kb ka a) (hd : 1 ≤ X.d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : IsPureOfModulus ka kb X a io s)
    {n z} (hn : 1 ≤ n) (hz : Deg ka z n) (h : ∀ x ∈ rt X z⁻¹, ‖io x‖ = t ^ n) : s = t := by
  have := hN.2.1
  obtain ⟨m, hm, u, hu'⟩ := pt_ex hb hN.1
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN (mem_PQ_mul hu' n)
  obtain ⟨k, k1, k2⟩ := exists_det_pow_eq_one_on_geometric hk hb hN hu
  have e1 := congrArg (fun x => ‖io x‖) (k2 _ (deg_geo (deg_pow hz m) (mul_comm m n ▸ deg_of_frb hP hb hN hu'.1 hg)))
  simp only [map_pow, norm_pow, map_one, norm_one] at e1
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at e1
  have e2 := det_norm (hp _ (Nat.mul_pos hm hn) u hu'.1 g hg)
  have e3 : M X z⁻¹ ^ m = M X ((z ^ m)⁻¹ * g) * M X g⁻¹ := by simp [← map_mul, ← map_pow]
  have e4 := congrArg (fun x => ‖io x.det‖) e3
  simp only [det_pow, det_mul, map_pow io, map_mul io, norm_pow, norm_mul, e1, e2, det_norm h, one_mul, ← pow_mul] at e4
  rw [show n * X.d * m = m * n * X.d by ring] at e4
  exact ((pow_left_inj₀ ht.le hs.le (by positivity)).1 e4).symm
variable (ka kb a io) in
inductive Good : LadicGaloisSystem l A → Prop
  | pure {X} (s : ℝ) : 0 < s → X.Unr kb ka a → IsPureOfModulus ka kb X a io s → Good X
  | ext {Z S Q} : ExtensionSplitOnSubset (GeometricElements A) Z S Q → Good S → Good Q → Good Z
theorem Good.good_tensor₂ {X Y : LadicGaloisSystem l A} (h : Good ka kb a io X) (h' : Good ka kb a io Y) : Good ka kb a io (tensorSystem X Y) := by
  induction h with
  | ext x _ _ a b => exact .ext (x.tr' Y) a b
  | pure s a b c =>
    induction h' with
    | ext x _ _ a b => exact .ext (x.tl _) a b
    | pure s' a' b' c' => exact .pure _ (mul_pos a a') (unramified_tensor₅ b b') (c.pure_tensor c')
variable (ka kb a io) in
def Dec (f : FractionFieldGaloisGroup A → PadicAlgCl l × PadicAlgCl l) : Prop := ∃ (ι : Type) (_ : Fintype ι) (T : ι → LadicGaloisSystem l A) (s : ι → ℝ), (∀ i, 0 < s i ∧ (T i).Unr kb ka a ∧ IsPureOfModulus ka kb (T i) a io (s i)) ∧
  ∀ g, f g = ∑ i, (ct (GeometricElements A) (T i) g, (M (T i) g).trace)
theorem Dec.add {f f'} (h : Dec ka kb a io f) (h' : Dec ka kb a io f') : Dec ka kb a io fun g => f g + f' g := by
  obtain ⟨ι, _, T, s, a, b⟩ := h
  obtain ⟨ι', _, T', s', a', b'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim T T', Sum.elim s s', Sum.forall.2 ⟨a, a'⟩, fun g => by rw [Fintype.sum_sum_type]; exact congrArg₂ _ (b g) (b' g)⟩
theorem Good.dec {X : LadicGaloisSystem l A} (h : Good ka kb a io X) : Dec ka kb a io fun g => (ct (GeometricElements A) X g, (M X g).trace) := by
  induction h with
  | ext x _ _ a b => simp only [x.ct nl_ge, x.tr]; exact a.add b
  | pure s a b c => exact ⟨Unit, inferInstance, fun _ => _, fun _ => s, fun _ => ⟨a, b, c⟩, by simp⟩
theorem conj_eq {E : Multiset ℂ} (h0 : 0 ∉ E) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → (ps E n).im = 0) : E.map (starRingEnd ℂ) = E :=
  ps_inj (by simpa using h0) h0 n₀ fun n hn => by rw [ps_map, Complex.conj_eq_iff_im.2 (h n hn)]
theorem conj_im {E : Multiset ℂ} (h : E.map (starRingEnd ℂ) = E) (n : ℕ) : (ps E n).im = 0 := Complex.conj_eq_iff_im.1 (by rw [← ps_map, h])
variable (hP : Pts) (hb : Base ka kb l) (hN : Nice ka A a) (ht : Algebra.trdeg ka A = 1)
include hP hb hN ht
theorem Dec.real (h1 : PushforwardRelDimOne) {f} (h : Dec ka kb a io f) (H : ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → (io (f g⁻¹).2).im = 0) {n g} (hn : 1 ≤ n) (hg : Deg ka g n) :
    (io (f g⁻¹).1).im = 0 := by
  obtain ⟨ι, _, T, s, h, e⟩ := h
  have hq := q2 hb
  have := hN.2.1
  obtain ⟨C, hC⟩ := exists_ncard_rational_points_le hP hb (d := 1) (by simpa using ht)
  obtain ⟨c, F, c1, c2, c3, c4⟩ := cu hP h1 hb hN ht
  choose U L _ u2 u3 u4 using fun i => c4 (T i) io (s i) (h i).1 (h i).2.1 (h i).2.2
  obtain ⟨m, rfl⟩ := c3 g n hg
  rw [e, Prod.fst_sum, ← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ.image s) (by simp), map_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  have t0 : 0 < t := by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact (h i).1
  have k1 : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (∑ i with s i = t, io ((T i).tr n z)).im = 0 := fun n hn z hz => by
    obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hz
    have := conj_eq (E := ∑ i, (rt (T i) g⁻¹).map io) (by simp [zero_notMem_system_eigenvalues]) 1 fun j hj => by
      have := H _ (Nat.mul_pos hn hj) z hz.1 _ (isFrobenius_pow₂ hg j)
      rw [e, Prod.snd_sum, map_sum] at this
      simpa only [ps_sum, ps_map, powerSum_eigenvalues_eq_trace_pow, inv_pow] using this
    have e2 : (∑ i, (rt (T i) g⁻¹).map io).filter (‖·‖ = t ^ n) = ∑ i with s i = t, (rt (T i) g⁻¹).map io := by
      ext x
      simp only [Multiset.count_filter, Multiset.count_sum', Finset.sum_filter, ← Finset.sum_ite_irrel, apply_ite (Multiset.count x)]
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι)), ← Finset.sum_ite_irrel]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ (rt (T i) g⁻¹).map io
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        simp [(h i).2.2 n hn z hz.1 g hg y hy, pow_left_inj₀ (h i).1.le t0.le (show n ≠ 0 by omega)]
      · simp [Multiset.count_eq_zero_of_notMem hx]
    have e3 := congrArg (Multiset.filter (‖·‖ = t ^ n)) this
    rw [Multiset.filter_map] at e3
    simp only [Function.comp_def, Complex.norm_conj, e2] at e3
    have := conj_im e3 1
    simpa only [ps_sum, ps_map, powerSum_eigenvalues_eq_trace_pow, pow_one, ← fun i => tr_eq hP hb hN (h i).2.1 hz.1 hg] using this
  have v2 : ∀ x ∈ ∑ i with s i = t, U i, ‖x‖ = (Nat.card ka * t) ^ c := fun x hx => by
    obtain ⟨i, hi, hx⟩ := Multiset.mem_sum.1 hx; rw [u2 i x hx, (Finset.mem_filter.1 hi).2]
  have v3 : ∀ x ∈ ∑ i with s i = t, L i, ‖x‖ < (Nat.card ka * t) ^ c := fun x hx => by
    obtain ⟨i, hi, hx⟩ := Multiset.mem_sum.1 hx; rw [← (Finset.mem_filter.1 hi).2]; exact u3 i x hx
  have k2 := sep (B := (∑ i with s i = t, U i).map (starRingEnd ℂ)) (C := (∑ i with s i = t, L i).map (starRingEnd ℂ)) (by positivity) 1 (fun j hj => by
    rw [ps_map, ps_map, ← map_sub, Complex.conj_eq_iff_im, ps_sum, ps_sum, ← Finset.sum_sub_distrib]
    have hf := (hC _ (Nat.mul_pos c1 hj) (RationalPointsOfBasicOpen ka kb a (c * j)) fun _ h => h.2).1
    simp only [← fun i => (u4 i j hj).2, PointTraceSum, finsum_mem_eq_finite_toFinset_sum _ hf]
    rw [Finset.sum_comm, Complex.im_sum]
    exact Finset.sum_eq_zero fun z hz => k1 _ (Nat.mul_pos c1 hj) z (hf.mem_toFinset.1 hz))
    (Multiset.forall_mem_map_iff.2 fun x hx => (Complex.norm_conj x).trans (v2 x hx)) v2 (Multiset.forall_mem_map_iff.2 fun x hx => (Complex.norm_conj x).trans_lt (v3 x hx)) v3
  have k3 := conj_im k2 m
  simp only [ps_sum, fun i => (u4 i m (Nat.pos_of_mul_pos_left hn)).1, ← Finset.mul_sum, ← map_sum, ← mul_assoc] at k3
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Complex.ofReal_natCast, Complex.im_ofReal_mul, mul_eq_zero] at k3
  simpa only [fun i => ct_ge_inv_eq_of_deg_eq (T i) hg (deg_pow c2 m)] using k3.resolve_left (by positivity)
omit ht in
theorem ExtensionSplitOnSubset.rl {H} {Z S Q : LadicGaloisSystem l A} (x : ExtensionSplitOnSubset H Z S Q) {Y} (hu : Z.Unr kb ka a) (h : HasRealTraces ka kb (Z :: Y) a io) : HasRealTraces ka kb (S :: Q :: Y) a io ∧ HasRealTraces ka kb (Q :: S :: Y) a io := by
  constructor <;> (intro n hn z hz; rw [← h n hn z hz]; simp only [ts, List.map_cons, List.sum_cons, x.tr2 hP hb hN hu hz]; ring_nf)
omit hP hb hN ht in
theorem isPureOfModulus_of_rank_eq_zero {Z : LadicGaloisSystem l A} (h : Z.d = 0) (s) : IsPureOfModulus ka kb Z a io s := fun _ _ _ _ g _ x hx => by simp [Multiset.card_eq_zero.1 ((card_system_eigenvalues Z g⁻¹).trans h)] at hx
theorem good_of (hC : RealC) {Z : LadicGaloisSystem l A} (hs : HasStableComplements₅ (GeometricElements A) Z) : ∀ Y, (∀ T ∈ Z :: Y, T.Unr kb ka a) → HasRealTraces ka kb (Z :: Y) a io → Good ka kb a io Z := by
  refine ind (fun Z => ∀ Y, (∀ T ∈ Z :: Y, T.Unr kb ka a) → HasRealTraces ka kb (Z :: Y) a io → Good ka kb a io Z) (fun Z h Y u _ => .pure 1 one_pos (u _ (by simp)) (isPureOfModulus_of_rank_eq_zero h 1)) ?_ Z hs
  intro Z S Q x hQ ih Y u h
  rw [List.forall_mem_cons] at u
  obtain ⟨a1, a2⟩ := x.rl hP hb hN u.1 h
  obtain ⟨s, s1, s2⟩ := rc_of hP hb hN hC ht hQ (by simpa [x.ks.unr u.1, x.kq.unr u.1] using u.2) a2
  exact .ext x (ih _ (by simpa [x.ks.unr u.1, x.kq.unr u.1] using u.2) a1) (.pure s s1 (x.kq.unr u.1) s2)
theorem pure_of (hC : RealC) {t : ℝ} (t0 : 0 < t) (Z : LadicGaloisSystem l A) : ∀ Y, (∀ T ∈ Z :: Y, T.Unr kb ka a) → HasRealTraces ka kb (Z :: Y) a io →
    (∀ S, Sub S Z → ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ‖io (M S g⁻¹).det‖ = (t ^ n) ^ S.d) → IsPureOfModulus ka kb Z a io t := by
  refine ind (H := ∅) (fun Z => ∀ Y, (∀ T ∈ Z :: Y, T.Unr kb ka a) → HasRealTraces ka kb (Z :: Y) a io →
    (∀ S, Sub S Z → ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ‖io (M S g⁻¹).det‖ = (t ^ n) ^ S.d) → IsPureOfModulus ka kb Z a io t) (fun Z h _ _ _ _ => isPureOfModulus_of_rank_eq_zero h t) ?_ Z (ss0 Z)
  intro Z S Q x hQ ih Y u h hd n hn z hz g hg y hy
  rw [List.forall_mem_cons] at u
  obtain ⟨a1, a2⟩ := x.rl hP hb hN u.1 h
  obtain ⟨s, s1, s2⟩ := rc_of hP hb hN hC ht hQ (by simpa [x.ks.unr u.1, x.kq.unr u.1] using u.2) a2
  rw [x.rt, Multiset.mem_add] at hy
  refine hy.elim (ih _ (by simpa [x.ks.unr u.1, x.kq.unr u.1] using u.2) a1 (fun T hT => hd T (hT.ex x)) n hn z hz g hg y) fun hy => ?_
  have e := hd Z (.refl Z) n hn z hz g hg
  rw [det_eq_prod_rt, x.rt, Multiset.prod_add, ← det_eq_prod_rt, ← det_eq_prod_rt, map_mul, norm_mul, hd S ((Sub.refl S).ex x) n hn z hz g hg, det_norm (s2 n hn z hz g hg), x.d, pow_add,
    mul_right_inj' (by positivity), pow_left_inj₀ (by positivity) (by positivity) (by have := hQ.1; omega)] at e
  rw [s2 n hn z hz g hg y hy, e]
end PadicSections.G.FunctionFieldLanglands.GenericPurity
