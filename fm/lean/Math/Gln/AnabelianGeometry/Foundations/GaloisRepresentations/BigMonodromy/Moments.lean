import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Duality
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.UnramifiedFunctions
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.MomentTerm
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.TraceMoments
open HE TestFunctionExceptionalSet TestFunctionFixedPoints TestFunctionIndependence TestFunctionOrthogonality ComplexPowerSumRoots ArtinSchreierMonodromy LocalSystemNormalization VariableExtension DualExistence ContinuousUnramifiedFunctions LocalSystemEquidistribution WittVector
variable {l : ℕ} [Fact l.Prime] {ka kb K : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
theorem one_top {E : Type} [Field E] {d : ℕ} (hd : d = 1) (M : Matrix (Fin d) (Fin d) E) : M = M.det • 1 := by
  subst hd; ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
variable (hO : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (hA : PointsAndPlaces l ka C S) (hM : Mrg l C S) {ta : Sys C l S} (t1 : ta.c = 1) (t2 : ta.d = 1) (t4 : ∀ g, ta.ρ g ^ 4 = 1)
  (io : PadicAlgCl l →+* ℂ)
include h t1 t2 t4
theorem norm_tr_eq_one_of_mem_rationalChartPoints {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) : ‖io (ta.tr n z)‖ = 1 := by
  obtain ⟨s, g, hs, hg⟩ := ex_g h le_rfl hn (one_dvd n) hz
  obtain ⟨k, hk, e⟩ := (ofOne ta four_pos t4 t1.dvd).ord
  rw [← one_tr h ta t2 four_pos t4 t1.dvd hz hs hg]
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, e, map_one]) hk.ne'
theorem trace_mul_conj_eq_one {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) : io (ta.tr n z) * (starRingEnd ℂ) (io (ta.tr n z)) = 1 := by
  rw [Complex.mul_conj', norm_tr_eq_one_of_mem_rationalChartPoints h t1 t2 t4 io hn hz]; simp
include hA
theorem tateSystem_simple_and_pure : ta.Simple ∧ ta.Pure := by
  refine ⟨⟨t2.ge, eq_top_iff.2 fun M _ => ?_⟩, fun io n z hz a ha => ?_⟩
  · rw [one_top t2 M]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, ⟨trivial, fun _ _ => rfl⟩, by simp⟩)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ev_zero'] at ha
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 ((((hA.2.2.2.2 ta).1 n hn z hz).1 (t1 ▸ one_dvd n)).1.trans t2)
    have := norm_tr_eq_one_of_mem_rationalChartPoints h t1 t2 t4 io hn hz
    rw [Sys.tr, hb] at this
    rw [hb] at ha
    simpa [Multiset.mem_singleton.1 ha] using this
include hO hl
theorem card_lim {c : ℕ} (hc : 1 ≤ c) : Tendsto (fun n => ((RationalChartPoints C S (c * (n + 1))).ncard : ℝ) / ConstantFieldCardinality₂ C (c * (n + 1))) atTop (𝓝 1) := by
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  refine ((Complex.continuous_re.tendsto 1).comp (tendsto_inner_self_one_of_simple_pure hO h hl (tateSystem_simple_and_pure h hA t1 t2 t4) io hc (t1 ▸ one_dvd c))).congr fun n => ?_
  have hn := Nat.mul_pos hc n.succ_pos
  rw [Function.comp, ip, finsum_mem_congr rfl fun z hz => trace_mul_conj_eq_one h t1 t2 t4 io hn hz, finsum_mem_eq_finite_toFinset_sum _ (hA.1 _ hn).1, Set.ncard_eq_toFinset_card _ (hA.1 _ hn).1,
    Complex.div_ofReal_re]
  simp
theorem indep {D b : ℕ} {u : Fin D → MvPolynomial (Fin C.m) ka}
    (hu : ∀ n (x : Fin b → ClosureCoordinateTuple C), 1 ≤ n → Function.Injective x → (∀ k, x k ∈ RationalChartPoints C S n) → LinearIndependent (Cl K) fun k i => aeval (x k) (u i))
    {n} (hn : 1 ≤ n) (s : Finset (RationalChartPoints C S n)) (hs : s.card ≤ b) : LinearIndependent (Cl K) fun (x : s) i => aeval x.1.1 (u i) := by
  obtain ⟨m, h1, h2⟩ := ((((card_lim hO h hl hA t1 t2 t4 hn).pos_mul_atTop one_pos (tendsto_constantFieldCardinality_atTop h hn)).eventually_ge_atTop b).and ((tendsto_constantFieldCardinality_atTop h hn).eventually_gt_atTop 0)).exists
  have hm := Nat.mul_pos hn m.succ_pos
  rw [div_mul_cancel₀ _ h2.ne', Set.ncard_eq_toFinset_card _ (hA.1 _ hm).1, Nat.cast_le] at h1
  obtain ⟨t, k1, k2, k3⟩ := Finset.exists_subsuperset_card_eq (s := s.image Subtype.val) (fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact (Set.Finite.mem_toFinset _).2 (((hA.1 n hn).2 _ y.2).2.1 _)) (Finset.card_image_le.trans hs) h1
  let e := (Finset.equivFinOfCardEq k3).symm
  have := (hu _ (fun k => e k) hm (Subtype.val_injective.comp e.injective) fun k => (Set.Finite.mem_toFinset _).1 (k2 (e k).2)).comp
    (fun x : s => e.symm ⟨x.1.1, k1 (Finset.mem_image_of_mem _ x.2)⟩) fun x y e' => Subtype.ext (Subtype.ext (congrArg (fun y : t => y.1) (e.symm.injective e')))
  simpa [Function.comp_def] using this
include hM
omit hA in
theorem two {R R' : Sys C l S} (hR : R.Simple ∧ R.Pure) (hR' : R'.Simple ∧ R'.Pure) {s} {g : ConstantExtensionFixingSubgroup C ta.c} (hs : s ≠ ⊤) (hg : InertAt g.1 s) (g2 : ta.ρ g ^ 2 ≠ 1)
    (r1 : ∀ h, R.ρ ⟨g, h⟩ = 1) (r2 : ∀ h, R'.ρ ⟨g, h⟩ = 1) {c : ℕ} (hc : 1 ≤ c) (d1 : R.c ∣ c) (d2 : R'.c ∣ c) :
    Tendsto (fun n => (∑ᶠ z ∈ RationalChartPoints C S (c * (n + 1)), io (R.tr (c * (n + 1)) z * ta.tr (c * (n + 1)) z) * io (R'.tr (c * (n + 1)) z * ta.tr (c * (n + 1)) z)) / ConstantFieldCardinality₂ C (c * (n + 1))) atTop (𝓝 0) := by
  obtain ⟨Y, y1, -, y2, y3, y4⟩ := hM.2.2 R' 1 S norm_one subset_rfl (-1)
  have y5 : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, Y.ev n z = (R'.ev n z).map (·⁻¹) := fun n hn z hz => by simpa using y4 n hn z hz
  have dd : ta.c ∣ R.c := t1 ▸ one_dvd _
  let χ := ofOne ta four_pos t4 dd
  let Z := ArtinSchreierMonodromy.tw (ArtinSchreierMonodromy.tw R R.hc dvd_rfl χ) R.hc dvd_rfl χ
  have hb := inert_bar h hl hs hg
  refine (tendsto_inner_zero_of_not_geoEq hO h hl (R := Z) (R' := Y) ⟨tw_simple _ _ (tw_simple _ _ hR.1), tw_pure _ h _ _ _ (tw_pure _ h _ _ _ hR.2)⟩ ⟨y2 hR'.1, fun io n z hz a ha => ?_⟩ (fun e => ?_) io hc d1 (y1 ▸ d2)).congr fun n => ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ev_zero'] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 (y5 n hn z hz ▸ ha)
    simp [hR'.2 io n z hz b hb]
  · have e1 := (e ⟨g, bar_gc h R.hc hb⟩ hb ⟨g, bar_gc h Y.hc hb⟩ rfl).trans (y3 ⟨g, bar_gc h R'.hc hb⟩ hb _ rfl)
    change ((ta.ρ g).val.det • (ta.ρ g).val.det • (R.ρ ⟨g, bar_gc h R.hc hb⟩).val).trace = _ at e1
    have e2 : (ta.ρ g).val.det * (ta.ρ g).val.det = -1 := by
      refine (mul_self_eq_one_iff.1 ?_).resolve_left fun e => g2 (Units.ext ?_)
      · have := congrArg (fun x => x.val.det) (t4 g)
        simp only [Units.val_pow_eq_pow_val, Matrix.det_pow, Units.val_one, Matrix.det_one] at this
        linear_combination this
      · rw [one_top t2 (ta.ρ g ^ 2).val, Units.val_pow_eq_pow_val, Matrix.det_pow, pow_two, e, one_smul]; rfl
    rw [map_zpow, r1, r2, smul_smul, e2] at e1
    simp only [Units.val_one, neg_smul, one_smul, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, one_zpow, neg_eq_iff_add_eq_zero, ← Nat.cast_add, Nat.cast_eq_zero] at e1
    have := hR.1.1
    omega
  · have hn := Nat.mul_pos hc n.succ_pos
    rw [ip]
    congr 1
    refine finsum_mem_congr rfl fun z hz => ?_
    obtain ⟨s, g, hs, hg⟩ := ex_g h R.hc hn (d1.mul_right _) hz
    rw [show Z.tr (c * (n + 1)) z = _ from tw_tr h (ArtinSchreierMonodromy.tw R R.hc dvd_rfl χ) R.hc dvd_rfl χ hz hs hg, tw_tr h _ _ _ _ hz hs hg, one_tr h ta t2 four_pos t4 dd hz hs hg, tr_inv hR'.2 io hz (y5 _ hn z hz), Complex.conj_conj]
    simp only [map_mul]; ring
omit hO h hl hA hM t1 t2 t4
abbrev ParameterSpaceRing (ka : Type) [Field ka] (D : ℕ) := MvPolynomial (Fin D) ka ⧸ (⊥ : Ideal (MvPolynomial (Fin D) ka))
def co {D : ℕ} (z : ParameterSpaceRing ka D →ₐ[ka] kb) (i : Fin D) : kb := z (Ideal.Quotient.mk _ (X i))
theorem co_ev {D : ℕ} (z : ParameterSpaceRing ka D →ₐ[ka] kb) (P) : aeval (co z) P = z (Ideal.Quotient.mk _ P) :=
  (DFunLike.congr_fun (aeval_unique (z.comp (Ideal.Quotient.mkₐ ka ⊥))) P).symm
theorem co_bij {D : ℕ} : Function.Bijective (co : (ParameterSpaceRing ka D →ₐ[ka] kb) → _) :=
  ⟨fun z z' e => AlgHom.ext fun x => by obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [← co_ev, ← co_ev, e],
    fun y => ⟨Ideal.Quotient.liftₐ _ (aeval y) fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero], funext fun i => by rw [co, Ideal.Quotient.liftₐ_apply]; exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X (R := ka) y i)⟩⟩
include h in
theorem mem_PQ_iff_aeval_ne_zero (j : kb →ₐ[ka] Cl K) {D n : ℕ} (a : MvPolynomial (Fin D) ka) (z : ParameterSpaceRing ka D →ₐ[ka] kb) :
    z ∈ RationalPointsOfBasicOpen ka kb (Ideal.Quotient.mk _ a) n ↔ aeval (j ∘ co z) a ≠ 0 ∧ ∀ i, Fx C n (j (co z i)) := by
  have fx : ∀ x : kb, Fx C n (j x) ↔ x ^ Nat.card ka ^ n = x := fun x => by rw [Fx, ← map_pow, (show Function.Injective j from j.injective).eq_iff, h.2.1, pow_mul]
  have e : ∀ P, aeval (j ∘ co z) P = j (z (Ideal.Quotient.mk _ P)) := fun P => by rw [← co_ev, comp_aeval_apply]; rfl
  refine and_congr (by rw [e, map_ne_zero j]) ⟨fun H i => (fx _).2 (H _), fun H x => ?_⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (fx _).1 (e P ▸ fixed_aeval_of_fixed h H P)
theorem sz {F L : Type} [Field F] [Field L] [Algebra F L] {D : ℕ} {a : MvPolynomial (Fin D) F} (ha : a ≠ 0) (Φ : Subfield L) [Fintype Φ] :
    ((Finset.univ.filter fun g : Fin D → Φ => aeval (fun i => (g i : L)) a = 0).card : ℝ) / Fintype.card (Fin D → Φ) ≤ a.totalDegree / Fintype.card Φ := by
  have h1 := schwartz_zippel_totalDegree (p := MvPolynomial.map (algebraMap F L) a) ((map_ne_zero_iff _ (map_injective _ (algebraMap F L).injective)).2 ha) (Finset.univ.map ⟨Subtype.val, Φ.subtype_injective⟩)
  rw [Finset.card_map, Finset.card_univ, ← NNRat.cast_le (K := ℝ)] at h1
  push_cast at h1
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun g i => (g i : L)) (fun g hg => ?_) fun g _ g' _ e => funext fun i => Subtype.ext (congrFun e i))) (by positivity))
    (h1.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.sup_mono (support_map_subset _ _))) (by positivity)))
  exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_map.2 ⟨g i, Finset.mem_univ _, rfl⟩, by simpa [eval_map, ← aeval_def] using hg⟩

include hO h hl hA hM t1 t2 t4 in
theorem tendsto_moment_card_perm (hMo : CompactMatrixGroups.TestFunctionMomentBound) {ψ χ₁} (hψ : IsAddCharWithWittLift C ψ χ₁) {D b : ℕ} {u : Fin D → MvPolynomial (Fin C.m) ka} {v} (hc : Cut C S v)
    (hu : ∀ n (x : Fin b → ClosureCoordinateTuple C), 1 ≤ n → Function.Injective x → (∀ k, x k ∈ RationalChartPoints C S n) → LinearIndependent (Cl K) fun k i => aeval (x k) (u i))
    (j : kb →ₐ[ka] Cl K) (hj : ∀ n, 1 ≤ n → ∀ x, Fx C n x → ∃ y, j y = x) (jq : HR.Qb →+* PadicAlgCl l) {I : Type} [Fintype I] (R : I → Sys C l S) (hR : IsSimplePureDistinctList R)
    (h2 : C.p = 2 → ∃ (s : _) (g : ConstantExtensionFixingSubgroup C ta.c), s ≠ ⊤ ∧ InertAt g.1 s ∧ ta.ρ g ^ 2 ≠ 1 ∧ ∀ i h, (R i).ρ ⟨g, h⟩ = 1) {c : ℕ} (c1 : 1 ≤ c) (c2 : ∀ i, (R i).c ∣ c)
    {a : MvPolynomial (Fin D) ka} (ha : a ≠ 0) (s : ℕ → I → (ParameterSpaceRing ka D →ₐ[ka] kb) → ℂ)
    (hs : ∀ n i z, s n i z = io (∑ᶠ x ∈ RationalChartPoints C S n, (R i).tr n x * ta.tr n x * jq (ψ (Tr C (C.f * n) (TestFunctionValue u v (j ∘ co z) x))))) {k : ℕ} (hk : 4 * k ≤ b) (w w' : Fin k → I) :
    Tendsto (fun m => (∑ z ∈ fs ka kb (Ideal.Quotient.mk ⊥ a) (c * (m + 1)), ∏ t, (s (c * (m + 1)) (w t) z * star (s (c * (m + 1)) (w' t) z) / ConstantFieldCardinality₂ C (c * (m + 1)))) / (ConstantFieldCardinality₂ C (c * (m + 1)) : ℂ) ^ D)
      atTop (𝓝 (Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w'})) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  have hn : ∀ m, 1 ≤ c * (m + 1) := fun m => Nat.mul_pos c1 m.succ_pos
  choose Φ fΦ hΦ cΦ using fun m => fld h (hn m)
  let fX : ∀ m, Fintype (RationalChartPoints C S (c * (m + 1))) := fun m => (hA.1 _ (hn m)).1.fintype
  let tr : ℕ → Cl K →+ Cl K := fun N => ⟨⟨Tr C N, by simp [Tr, h.1.ne_zero]⟩, fun x y => by simp [Tr, add_pow_char_pow, Finset.sum_add_distrib]⟩
  let lv : ∀ m, ClosureCoordinateTuple C → (Fin D → Φ m) →+ Cl K := fun m x => ⟨⟨fun g => TestFunctionValue u v (fun i => g i) x, by simp [TestFunctionValue]⟩, fun g g' => by simp [TestFunctionValue, add_mul, Finset.sum_add_distrib, add_div]⟩
  let ψ' : ℕ → AddChar (Cl K) ℂ := fun N => (io.comp jq).toMonoidHom.compAddChar (ψ.compAddMonoidHom (tr N))
  let e : ∀ m, RationalChartPoints C S (c * (m + 1)) → AddChar (Fin D → Φ m) ℂ := fun m x => (ψ' (C.f * (c * (m + 1)))).compAddMonoidHom (lv m x)
  have sm : ∀ m {β : Type} [AddCommMonoid β] (F : ClosureCoordinateTuple C → β), ∑ᶠ x ∈ RationalChartPoints C S (c * (m + 1)), F x = ∑ x : RationalChartPoints C S (c * (m + 1)), F x := fun m _ _ F => by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  have qc : ∀ m, (Fintype.card (Φ m) : ℝ) = ConstantFieldCardinality₂ C (c * (m + 1)) := fun m => by rw [cΦ]; rfl
  refine (MonodromyMomentTerm.good hMo h.1.two_le e (fun m i x => io ((R i).tr (c * (m + 1)) x * ta.tr (c * (m + 1)) x)) (B := ∑ i, ((R i).d : ℝ)) (fun m i x => ?_) _ (tendsto_constantFieldCardinality_atTop h c1)
    ((card_lim hO h hl hA t1 t2 t4 c1).congr fun m => by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]) (fun m d hd => ?_) (fun i i' => ?_) (fun e2 i i' => ?_)
    (fun m => Finset.univ.filter fun g => aeval (fun i => (g i : Cl K)) a = 0)
    (squeeze_zero (fun _ => by positivity) (fun m => (sz ha (Φ m)).trans_eq (by rw [qc])) ((tendsto_constantFieldCardinality_atTop h c1).const_div_atTop _)) hk w w').congr fun m => ?_
  · rw [map_mul, norm_mul, norm_tr_eq_one_of_mem_rationalChartPoints h t1 t2 t4 io (hn m) x.2, mul_one]
    have := norm_powerSum_le_card (((R i).ev (c * (m + 1)) x).map io) (fun a ha => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha; exact ((hR.1 i).2 io _ _ x.2 y hy).le) 1
    rw [powerSum_map_ringHom, Multiset.card_map, (((hA.2.2.2.2 (R i)).1 _ (hn m) _ x.2).1 ((c2 i).mul_right _)).1] at this
    exact le_trans (by simpa [psm, Sys.tr] using this) (Finset.single_le_sum (f := fun i => ((R i).d : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
  · have ev : ∀ g, (d.prod fun x n => e m x ^ n) g = ψ' (C.f * (c * (m + 1))) (∑ x ∈ d.support, d x * lv m x g) := fun g => by
      rw [Finsupp.prod]
      induction d.support using Finset.induction_on with
      | empty => simp
      | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, AddChar.mul_apply, ih, AddChar.map_add_eq_mul, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, AddChar.zpow_apply]; rfl
    refine ⟨fun H x => ?_, fun H => AddChar.ext _ _ fun g => by rw [ev, Finset.sum_eq_zero fun x _ => by rw [(CharP.intCast_eq_zero_iff _ C.p _).2 (H x), zero_mul]]; simp⟩
    by_cases hx : x ∈ d.support
    swap
    · rw [Finsupp.notMem_support_iff.1 hx]; exact dvd_zero _
    have := Fintype.linearIndependent_iff.1 (indep hO h hl hA t1 t2 t4 hu (hn m) d.support hd) (fun x => d x / aeval x.1.1 v) (funext fun i => ?_) ⟨x, hx⟩
    · exact (CharP.intCast_eq_zero_iff _ C.p _).1 ((div_eq_zero_iff.1 this).resolve_right (v_ne v hc x.2))
    let lam : Φ m := ⟨∑ x ∈ d.support, d x / aeval x.1 v * aeval x.1 (u i), sum_mem fun x _ =>
      mul_mem (div_mem (intCast_mem _ _) ((hΦ m _).2 (fixed_aeval_of_fixed h x.2.2 v))) ((hΦ m _).2 (fixed_aeval_of_fixed h x.2.2 _))⟩
    have k1 := hψ.2.2.2 (Φ m) _ (Nat.mul_pos (f_pos h) (hn m)) (cΦ m) lam
    replace k1 := (Finset.sum_congr rfl (g := fun _ => 1) fun y _ => ?_).symm.trans k1
    · have : lam = 0 := by_contra fun e => by simp [e] at k1
      rw [Finset.sum_apply, Finset.sum_coe_sort d.support fun x => (((d x : Cl K) / aeval x.1 v) • fun i => aeval x.1 (u i)) i]
      exact congrArg Subtype.val this
    · apply (io.comp jq).injective
      rw [map_one, ← AddChar.one_apply (M := ℂ) (Pi.single i y : Fin D → Φ m), ← H, ev]
      refine congrArg (ψ' _) ?_
      show y.1 * ∑ x ∈ _, _ = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      show _ = _ * ((∑ i', ((Pi.single i y : Fin D → Φ m) i' : Cl K) * _) / _)
      rw [Finset.sum_eq_single i (fun i' _ e => by simp [e]) (by simp), Pi.single_eq_same]; ring
  · have : Tendsto (fun m => ip io (R i) (R i') (c * (m + 1))) atTop (𝓝 (if i = i' then 1 else 0)) := by
      split_ifs with e
      · subst e; exact tendsto_inner_self_one_of_simple_pure hO h hl (hR.1 i) io c1 (c2 i)
      · exact tendsto_inner_zero_of_not_geoEq hO h hl (hR.1 i) (hR.1 i') (fun e' => e (hR.2 _ _ e')) io c1 (c2 i) (c2 i')
    refine this.congr fun m => ?_
    rw [ip, sm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_mul, Complex.star_def]
    linear_combination (-(io ((R i).tr (c * (m + 1)) x) * (starRingEnd ℂ) (io ((R i').tr (c * (m + 1)) x)))) * trace_mul_conj_eq_one h t1 t2 t4 io (hn m) x.2
  · obtain ⟨s, g, g1, g2, g3, g4⟩ := h2 e2
    exact (two hO h hl hM t1 t2 t4 io (hR.1 i) (hR.1 i') g1 g2 g3 (g4 i) (g4 i') c1 (c2 i) (c2 i')).congr fun m => by rw [sm]
  · have hb : Set.BijOn (fun z : ParameterSpaceRing ka D →ₐ[ka] kb => j ∘ co z) (RationalPointsOfBasicOpen ka kb (Ideal.Quotient.mk ⊥ a) (c * (m + 1))) ((fun (g : Fin D → Φ m) i => (g i : Cl K)) '' {g | aeval (fun i => (g i : Cl K)) a ≠ 0}) := by
      refine ⟨fun z hz => ⟨fun i => ⟨_, (hΦ m _).2 (((mem_PQ_iff_aeval_ne_zero h j a z).1 hz).2 i)⟩, ((mem_PQ_iff_aeval_ne_zero h j a z).1 hz).1, rfl⟩, (j.injective.comp_left.comp co_bij.1).injOn, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      choose y hy using fun i => hj _ (hn m) _ ((hΦ m _).1 (g i).2)
      obtain ⟨z, rfl⟩ := (co_bij (ka := ka)).2 y
      exact ⟨z, (mem_PQ_iff_aeval_ne_zero h j a z).2 ⟨by rwa [show j ∘ co z = _ from funext hy], fun i => hy i ▸ (hΦ m _).1 (g i).2⟩, funext hy⟩
    have hf := hb.finite_iff_finite.2 (Set.toFinite _)
    rw [fs, dif_pos hf, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← qc, Complex.ofReal_natCast]
    congr 1
    refine (Finset.sum_bij (fun z hz i => ⟨_, (hΦ m _).2 (((mem_PQ_iff_aeval_ne_zero h j a z).1 (hf.mem_toFinset.1 hz)).2 i)⟩) (fun z hz => ?_) (fun z hz z' hz' e => ?_) (fun g hg => ?_) fun z hz => ?_).symm
    · simpa [Function.comp_def] using ((mem_PQ_iff_aeval_ne_zero h j a z).1 (hf.mem_toFinset.1 hz)).1
    · exact co_bij.1 (funext fun i => j.injective (congrArg Subtype.val (congrFun e i)))
    · obtain ⟨z, hz, e⟩ := hb.2.2 ⟨g, by simpa using hg, rfl⟩
      exact ⟨z, hf.mem_toFinset.2 hz, funext fun i => Subtype.ext (congrFun e i)⟩
    · simp only [MonodromyMomentTerm.Y, hs, sm, map_sum, map_mul io (_ * _), ← qc, Complex.ofReal_natCast]; rfl
end PadicSections.G.FunctionFieldLanglands.TraceMoments
