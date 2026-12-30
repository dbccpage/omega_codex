import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
theorem exists_finite_ringHom_ext {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) :
    ∃ T : Set M, T.Finite ∧ ∀ (E : Type) [Field E] (φ ψ : M →+* E), (∀ a, φ (algebraMap k M a) = ψ (algebraMap k M a)) → (∀ z ∈ T, φ z = ψ z) → φ = ψ := by
  obtain ⟨_, _, _, -⟩ := h
  let b := Module.finBasis (RatFunc k) M
  refine ⟨insert (algebraMap (RatFunc k) M RatFunc.X) (Set.range b), (Set.finite_range b).insert _, fun E _ φ ψ h1 h2 => ?_⟩
  have h3 : φ.comp (algebraMap (RatFunc k) M) = ψ.comp (algebraMap (RatFunc k) M) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simpa [IsScalarTower.algebraMap_apply k (RatFunc k) M] using h1 a
    · simpa using h2 _ (.inl rfl)
  ext z
  rw [← b.sum_repr z]
  simp only [map_sum, Algebra.smul_def, map_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [h2 _ (.inr ⟨i, rfl⟩)]; exact congrArg (· * _) (RingHom.congr_fun h3 _)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem exists_finite_fx_conj_mem (S : NodalCurveWithGroup p Y.Q Y.g) (N : OpenSubgroup Y.Q) (f : Y.Q) (v : Fin (S.r + 1)) :
    ∃ T : Set S.X.Ω, T.Finite ∧ ∀ γ ∈ S.X.PointwiseFixingSubgroup (T ∪ S.X.ConstantField₃), γ ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ f * S.π v γ * f⁻¹ ∈ N := by
  obtain ⟨T, t1, t2⟩ := exists_finite_ringHom_ext (S.curveCondition v).2
  obtain ⟨R, r1, r2⟩ := S.con v (N.comap (MulAut.conj f).toMonoidHom (by show Continuous fun u => f * u * f⁻¹; fun_prop))
  refine ⟨R ∪ Subtype.val '' T, r1.union (t1.image _), fun γ h => ?_⟩
  rw [mem_pointwiseFixer_iff] at h
  have h1 : γ ∈ S.X.PointwiseFixingSubgroup (S.M v) := mem_pointwiseFixer_iff.2 fun z hz =>
    RingHom.congr_fun (t2 _ ((γ : S.X.Ω →+* S.X.Ω).comp (S.M v).val.toRingHom) (S.M v).val.toRingHom (fun a => h _ (.inr ⟨a, rfl⟩)) fun z hz => h _ (.inl (.inr ⟨z, hz, rfl⟩))) ⟨z, hz⟩
  exact ⟨h1, r2 γ (by rw [Fx_union_eq_inf]; exact ⟨mem_pointwiseFixer_iff.2 fun z hz => h _ (.inl (.inl hz)), h1⟩)⟩
theorem cv_congr_of_eqOn (hc : CornerGermSemilinear) (S : NodalCurveWithGroup p Y.Q Y.g) (N : OpenSubgroup Y.Q) {ψ c ψ' c' : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup ψ c) (h : ∀ u ∈ N, ψ' u = ψ u ∧ c' u = c u)
    (f : Y.Q) (v : Fin (S.r + 1)) {V : S.X.ValuationRings} (hV : V ∈ S.X.PP S.t S.Bᶜ) : S.cv ψ' c' f v V = S.cv ψ c f v V := by
  obtain ⟨T, t1, t2⟩ := exists_finite_fx_conj_mem S N f v
  have o (a : ℂ_[p]) : S.X.res 1 • a = a := by rw [map_one]; exact one_smul (padicAbsGaloisGroup p) a
  have := hc p Y S N ψ c f v z V hV 1 T (fun s => ψ' (f * S.π v s * f⁻¹)) (fun s => c' (f * S.π v s * f⁻¹)) rfl t1 fun γ hγ => by
    rw [o, o]; simpa using h _ (t2 γ hγ).2
  rw [o] at this
  rw [← this]; simp [NodalCurveWithGroup.cv]
theorem cv_eq_zero_of_kappa_eq_smul (ev : PlaceValuesAndConjugacy) (hc : CornerGermSemilinear) (wk : WeightSpaceProperties) {Z : Ac Y} {A : Subgroup Z.E} (lo : Z.Lo A) (S : NodalCurveWithGroup p Y.Q Y.g) (ar : Z.IsVertexArithmeticGroupNearOne A S) (N : OpenSubgroup Y.Q) {l : Y.Q → ℂ_[p]}
    (z : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l) (h : Z.HoldsNearOne A fun e => ∀ u ∈ N, l (Z.κ e u) = Z.pr e • l u)
    (f : Y.Q) (v : Fin (S.r + 1)) {V : S.X.ValuationRings} (hV : V ∈ S.X.PP S.t S.Bᶜ) : S.cv 1 l f v V = 0 := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨T, t1, t2⟩ := exists_finite_fx_conj_mem S N f v
  obtain ⟨R, r1, r2⟩ := ar v (U.comap (MulAut.conj (Z.j f)).toMonoidHom (by show Continuous fun u => Z.j f * u * (Z.j f)⁻¹; fun_prop))
  obtain ⟨U0, h0⟩ := ((ev p S.X Y.odd).1 V hV.1).2.2.2 (insert S.t R) (r1.insert _)
  refine (wk p Y Z A lo).1 _ ⟨U0.comap Z.pr Z.con.2.2, fun e0 _ he u hu => ?_⟩
  obtain ⟨s, s1, s2, s3⟩ := h0 _ he
  obtain ⟨s0, s1⟩ := mem_Fx_insert_iff.1 s1
  obtain ⟨e, e1, e2, e3, e4⟩ := r2 s s1
  have jf : Z.j f ∈ A := lo.2.1 ⟨f, rfl⟩
  have k := hU (Z.j f * e * (Z.j f)⁻¹) (mul_mem (mul_mem jf e1) (inv_mem jf)) e2
  have := hc p Y S N 1 l f v z V hV s T (fun _ => 1) (fun s => l (f * S.π v s * f⁻¹)) s0 t1 fun γ hγ => ⟨(smul_one (S.X.res s : padicAbsGaloisGroup p)).symm, by
    have k1 := k _ (t2 γ hγ).2
    have k2 : Z.κ (Z.j f * e * (Z.j f)⁻¹) (f * S.π v γ * f⁻¹) = f * Z.κ e (S.π v γ) * f⁻¹ := by
      apply Z.con.2.1
      simp only [map_mul Z.j, map_inv Z.j, (Z.inn _ _).1]
      group
    rw [k2] at k1
    rw [(e4 γ (t2 γ hγ).1).2, k1]
    simp only [map_mul, map_inv, (Z.inn e f).2, one_mul, inv_one, mul_one, e3]⟩
  rw [s2] at this
  rw [hu, ← s3]
  exact this.symm
theorem zc_mono_of_eqOn {O N : Subgroup Y.Q} (h : N ≤ O) {ψ c ψ' : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ N, ψ' u = ψ u) : NodalCurveWithGroup.IsCharacterCocyclePair N ψ' c :=
  ⟨(z.1.mono h).congr e, z.2.1.mono h, (e 1 N.one_mem).trans z.2.2.1, fun a ha b hb => by
    rw [e a ha, e b hb, e _ (mul_mem ha hb)]; exact z.2.2.2 a (h ha) b (h hb)⟩
theorem exists_openNormalSubgroup_subset_of_mem_nhds (O : Set Y.Q) (h : O ∈ nhds 1) : ∃ N : OpenNormalSubgroup Y.Q, ∀ u ∈ N, u ∈ O := by
  obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u2 u3
  exact ⟨N, fun u hu => u1 (hN hu)⟩
theorem ker_mem_nhds_one_of_pow_eq_one (sy' : SystemsCocyclesSecondHomology) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) {ψ c : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {n : ℕ} (hn : 0 < n) (e : ∀ i, ψ (x i) ^ n = 1) :
    {u | u ∈ O ∧ ψ u = 1} ∈ nhds 1 := by
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ^ n) 0 := ⟨z.1.pow n, continuousOn_const, by simp [z.2.2.1], fun a ha b hb => by simp [(z.2.2.2 a ha b hb).1, mul_pow]⟩
  have z2 : NodalCurveWithGroup.IsCharacterCocyclePair O (1 : Y.Q → ℂ_[p]) 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  have k := (((sy' p Y O).2 h x hx).2.2.1 _ _ _ _ z1 z2 (funext e)).1
  have o := hx.1.mem_nhds O.one_mem
  have f : ((Polynomial.nthRootsFinset n (1 : ℂ_[p]) : Set ℂ_[p]) \ {1}).Finite := (Finset.finite_toSet _).subset Set.diff_subset
  filter_upwards [o, (z.1.continuousAt o).preimage_mem_nhds (f.isClosed.isOpen_compl.mem_nhds (by simp [z.2.2.1]))] with u h1 h2
  refine ⟨h1, by_contra fun h3 => h2 ⟨?_, h3⟩⟩
  exact (Polynomial.mem_nthRootsFinset hn _).2 (k h1)
theorem isLinearMap_sy {R : Type} [CommRing R] {h : ℕ} (y : Ix h → R) : IsLinearMap R (sy y) :=
  ⟨fun a b => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring,
   fun a b => by simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
variable [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]]
theorem exists_linearMap_cv_eq (ht : CornerIsLinearForm) (hc : CornerGermSemilinear) (sy' : SystemsCocyclesSecondHomology) (S : NodalCurveWithGroup p Y.Q Y.g) (N : OpenNormalSubgroup Y.Q) (f : Y.Q) (v : Fin (S.r + 1)) {V : S.X.ValuationRings} (hV : V ∈ S.X.PP S.t S.Bᶜ) :
    ∃ L : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → S.cv 1 l f v V = L l := by
  obtain ⟨h, x, hx⟩ := (sy' p Y N.toSubgroup).1 N.isOpen
  obtain ⟨k1, -, k2, -⟩ := (sy' p Y N.toSubgroup).2 h x hx
  obtain ⟨-, z, z1, z2⟩ := hx
  obtain rfl : x = fun i => (z i).1 := funext z1
  obtain ⟨c, ht⟩ := ht p Y.odd
  obtain ⟨h1, h2, -⟩ := ht Y.Q Y.g h S N z Y.pro z2 k1
  obtain ⟨y, hy⟩ := h2 f v V hV
  refine ⟨((isLinearMap_sy y).mk' _).comp (LinearMap.funLeft _ _ fun i => (z i).1), fun l hl => ?_⟩
  refine .trans ?_ (hy (l ∘ fun i => (z i).1)).symm
  exact cv_congr_of_eqOn hc S N.toOpenSubgroup (h1 _).1 (fun u hu => ⟨rfl, (k2 _ _ _ _ hl (h1 _).1 rfl).2 (h1 _).2.symm hu⟩) f v hV
theorem w0_le_fl (ev : PlaceValuesAndConjugacy) (ht : CornerIsLinearForm) (hc : CornerGermSemilinear) (sy' : SystemsCocyclesSecondHomology) (wk : WeightSpaceProperties) {Z : Ac Y} {A : Subgroup Z.E} (lo : Z.Lo A) (S : NodalCurveWithGroup p Y.Q Y.g) (ar : Z.IsVertexArithmeticGroupNearOne A S)
    {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) {m : ℕ} {ζ : Ix h → SeriesGrowthTranscendence.Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) : Z.W0 A O x ζ ≤ S.CocycleValueSpan O x ζ := by
  refine Submodule.span_mono ?_
  rintro w ⟨ψ, c, z, e1, e2, N', hN⟩
  refine ⟨ψ, c, z, e1, e2, fun f v V hV => ?_⟩
  obtain ⟨N, n⟩ := exists_openNormalSubgroup_subset_of_mem_nhds _ (Filter.inter_mem (ker_mem_nhds_one_of_pow_eq_one sy' hx z (pow_pos (Fact.out : p.Prime).pos m) fun i => by
    rw [show ψ (x i) = _ from congrFun e1 i, Function.comp, ← map_pow, hζ i, map_one]) N'.mem_nhds_one)
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c := zc_mono_of_eqOn (fun u hu => (n u hu).1.1) z fun u hu => (n u hu).1.2.symm
  obtain ⟨L, hL⟩ := exists_linearMap_cv_eq ht hc sy' S N f v hV
  rw [cv_congr_of_eqOn hc S N.toOpenSubgroup z1 (fun u hu => ⟨(n u hu).1.2, rfl⟩) f v hV, hL c z1]
  have k : Z.WeightHomSpan₂ A N.toSubgroup 0 ≤ LinearMap.ker L := Submodule.span_le.2 fun l ⟨l1, U, l2⟩ => by
    refine (hL l l1).symm.trans (cv_eq_zero_of_kappa_eq_smul ev hc wk lo S ar N.toOpenSubgroup l1 ⟨U, fun e a b u hu => ?_⟩ f v hV)
    simpa using (l2 e a b u hu).2
  exact k (((wk p Y Z A lo).2 N').2.2.1 N.toOpenSubgroup (fun u hu => (n u hu).2) 0 hN)
omit [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] in
theorem cornerKernelWeightZero_of_weightSpaceProperties : PlaceValuesAndConjugacy → CornerIsLinearForm → CocycleSpanRankAndBound → CornerGermSemilinear → SystemsCocyclesSecondHomology → WeightSpaceProperties → WeightSpaceDimension → CornerKernelWeightZero := by
  intro ev ht fb hc sy' wk dw p _ Y Z A lo _ O h x S hx we h2 ar
  have k : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, S.CocycleValueSpan O x ζ = Z.W0 A O x ζ := fun m ζ hζ => by
    refine le_antisymm (Submodule.span_mono ?_) (w0_le_fl ev ht hc sy' wk lo S ar hx hζ)
    rintro w ⟨ψ, c, z, e1, e2, e3⟩
    refine ⟨ψ, c, z, e1, e2, ?_⟩
    obtain ⟨N, n⟩ := exists_openNormalSubgroup_subset_of_mem_nhds _ (ker_mem_nhds_one_of_pow_eq_one sy' hx z (pow_pos (Fact.out : p.Prime).pos m) fun i => by
      rw [show ψ (x i) = _ from congrFun e1 i, Function.comp, ← map_pow, hζ i, map_one])
    have z1 : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c := zc_mono_of_eqOn (fun u hu => (n u hu).1) z fun u hu => (n u hu).2.symm
    obtain ⟨g, y, hy⟩ := (sy' p Y N.toSubgroup).1 N.isOpen
    obtain ⟨-, d1, d2⟩ := dw p Y Z A lo _ g y hy we h2
    have le := w0_le_fl ev ht hc sy' wk lo S ar hy (m := 0) (ζ := 1) fun i => one_pow _
    have k1 := ((sy' p Y N.toSubgroup).2 g y hy).1
    obtain ⟨-, w, w1, w2⟩ := hy
    obtain rfl : y = fun i => (w i).1 := funext w1
    obtain ⟨_, fb⟩ := fb p Y.odd
    refine ⟨N.toOpenSubgroup, (d2 c z1).1 ?_⟩
    rw [Submodule.eq_of_le_of_finrank_le le ((fb Y.Q Y.g g S N w Y.pro w2 k1).1.trans_le d1)]
    refine Submodule.subset_span ⟨1, c, z1, funext fun i => (map_one _).symm, rfl, fun f v V hV => ?_⟩
    rw [← cv_congr_of_eqOn hc S N.toOpenSubgroup z1 (fun u hu => ⟨(n u hu).2, rfl⟩) f v hV, e3 f v V hV]
  refine ⟨k, fun m ζ hζ h1 => ?_⟩
  rw [k m ζ hζ, k m ζ⁻¹ fun i => by rw [Pi.inv_apply, inv_pow, hζ i, inv_one]]
  exact (dw p Y Z A lo O h x hx we h2).1 m ζ hζ h1
end ProPGrothendieck.SurfaceActionWeightCriterion
