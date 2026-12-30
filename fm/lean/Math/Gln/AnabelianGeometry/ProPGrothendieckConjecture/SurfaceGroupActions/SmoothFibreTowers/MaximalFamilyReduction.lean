import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.NormalisedFormsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Filtration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
variable {p : ℕ} [Fact p.Prime]
section
variable {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem zc_one_zero : NodalCurveWithGroup.IsCharacterCocyclePair O (1 : Y.Q → ℂ_[p]) 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
theorem zc_hm_and_hm_comp (sy' : SystemsCocyclesSecondHomology) (hx : Y.IsSurfaceSystemOf O x) (α : Ix h → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (NodalCurveWithGroup.hm O x α) ∧ NodalCurveWithGroup.hm O x α ∘ x = α := by
  obtain ⟨-, k1, k2, -⟩ := (sy' p Y O).2 h x hx
  obtain ⟨ψ, c, z, e1, e2⟩ := (k1 1 0 (fun i => by simp) α).1 (by simp [sy])
  exact Classical.epsilon_spec (p := fun l => NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ l ∘ x = α) ⟨c, zc_mono_of_eqOn le_rfl z fun u hu => ((k2 _ _ _ _ z zc_one_zero e1).1 hu).symm, e2⟩
theorem hm_comp_apply_of_zc (sy' : SystemsCocyclesSecondHomology) (hx : Y.IsSurfaceSystemOf O x) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {u : Y.Q} (hu : u ∈ O) : NodalCurveWithGroup.hm O x (l ∘ x) u = l u :=
  (((sy' p Y O).2 h x hx).2.2.1 _ _ _ _ (zc_hm_and_hm_comp sy' hx _).1 z rfl).2 (zc_hm_and_hm_comp sy' hx _).2 hu
theorem zc_conj_of_normal [n : O.Normal] {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (q : Y.Q) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 fun u => l (q⁻¹ * u * q) :=
  ⟨continuousOn_const, z.2.1.comp (f := fun u => q⁻¹ * u * q) (by fun_prop) fun u hu => n.conj_mem' u hu q, rfl, fun a ha b hb => ⟨by simp, by
    have := (z.2.2.2 _ (n.conj_mem' a ha q) _ (n.conj_mem' b hb q)).2
    rw [show q⁻¹ * a * q * (q⁻¹ * b * q) = q⁻¹ * (a * b) * q by group] at this
    exact this⟩⟩
theorem apply_conj_eq_of_zc {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {o u : Y.Q} (ho : o ∈ O) (hu : u ∈ O) : l (o⁻¹ * u * o) = l u := by
  have a := (z.2.2.2 _ ho _ (mul_mem (mul_mem (inv_mem ho) hu) ho)).2
  have b := (z.2.2.2 _ hu _ ho).2
  rw [show o * (o⁻¹ * u * o) = u * o by group, b] at a
  simp only [Pi.one_apply, one_mul] at a
  linear_combination -a
theorem exists_matrix_mulVec_eq_conj (sy' : SystemsCocyclesSecondHomology) (hx : Y.IsSurfaceSystemOf O x) [n : O.Normal] (q : Y.Q) : ∃ M : Matrix (Ix h) (Ix h) ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → M *ᵥ (l ∘ x) = fun i => l (q⁻¹ * x i * q) := by
  have xo : ∀ i, x i ∈ O := fun i => by obtain ⟨-, z, z1, -⟩ := hx; rw [z1]; exact (z i).2
  choose m hm using fun i => ((sy' p Y O).2 h x hx).2.2.2 _ (n.conj_mem' _ (xo i) q)
  exact ⟨fun i j => zC p (m i j), fun l z => funext fun i => (hm i l z).symm⟩
theorem exists_matrixRep_mulVec_eq_conj (sy' : SystemsCocyclesSecondHomology) {G : Type} [Group G] (r : Y.Q →* G) (hr : Function.Surjective r) (hx : Y.IsSurfaceSystemOf r.ker x) :
    ∃ ρ : G →* Matrix (Ix h) (Ix h) ℂ_[p], ∀ q l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → ρ (r q) *ᵥ (l ∘ x) = fun i => l (q⁻¹ * x i * q) := by
  have xo : ∀ i, x i ∈ r.ker := fun i => by obtain ⟨-, z, z1, -⟩ := hx; rw [z1]; exact (z i).2
  choose M hM using exists_matrix_mulVec_eq_conj sy' hx
  have ext : ∀ A B : Matrix (Ix h) (Ix h) ℂ_[p], (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → A *ᵥ (l ∘ x) = B *ᵥ (l ∘ x)) → A = B := fun A B e =>
    Matrix.ext_iff_mulVec.2 fun α => by simpa only [(zc_hm_and_hm_comp sy' hx α).2] using e _ (zc_hm_and_hm_comp sy' hx α).1
  have k : ∀ q q', r q = r q' → M q = M q' := fun q q' e => ext _ _ fun l z => by
    rw [hM _ _ z, hM _ _ z]
    funext i
    have := apply_conj_eq_of_zc z (o := q⁻¹ * q') (by simp [MonoidHom.mem_ker, e]) (r.normal_ker.conj_mem' _ (xo i) q)
    rw [← this]; congr 1; group
  have m : ∀ q q', M (q * q') = M q * M q' := fun q q' => ext _ _ fun l z => by
    rw [← Matrix.mulVec_mulVec, hM _ _ z, hM _ _ z]
    refine .trans ?_ (hM q _ (zc_conj_of_normal z q')).symm
    funext i; congr 1; group
  have s := Function.surjInv_eq hr
  refine ⟨⟨⟨fun g => M (Function.surjInv hr g), (k _ 1 (by simp [s])).trans (ext _ _ fun l z => by rw [hM _ _ z]; simp [Function.comp_def])⟩,
    fun a b => (k _ _ (by simp [s])).trans (m _ _)⟩, fun q l z => ?_⟩
  exact (congrArg (· *ᵥ _) (k _ q (s _))).trans (hM _ _ z)
end
section
variable {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g h : ℕ} {S : NodalCurveWithGroup p Q g} {r : Q →* G} {ω : Fin h → Q → Fin (S.r + 1) → S.X.Ω}
  {ρ : G →* Matrix (Fin h) (Fin h) (Qb p)} {F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)}
theorem sum_smul_mem_and_ev_sum_smul (c : IsLayerChowData S r ω ρ F) (a : Fin h → Qb p) (f : Q) (v : Fin (S.r + 1)) {V : S.X.ValuationRings} (hV : V ∈ S.X.PP S.t S.Bᶜ) :
    (∑ i, a i • ω i f v) ∈ V ∧ S.X.ev V (∑ i, a i • ω i f v) = ∑ i, a i * S.X.ev V (ω i f v) := by
  have m : ∀ i, ω i f v ∈ V := fun i => (((c.sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).1 f v).2.2.1 V hV
  have m' : ∀ i, S.X.c (a i) * ω i f v ∈ V := fun i => mul_mem (c_mem_valuationSubring hV.1 _) (m i)
  simp only [Algebra.smul_def, ← c_eq_algebraMap₂]
  exact ⟨sum_mem fun i _ => m' i, by rw [place_ev_sum hV.1 _ _ fun i _ => m' i]; exact Finset.sum_congr rfl fun i _ => place_ev_c_mul hV.1 _ (m i)⟩
theorem eq_of_sum_mul_ev_eq (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (c : IsLayerChowData S r ω ρ F) {a b : Fin h → ℂ_[p]}
    (e : ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, ∑ i, a i * S.X.ev V (ω i f v) = ∑ i, b i * S.X.ev V (ω i f v)) : a = b := by
  funext j
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (Qb p)]
  intro φ
  refine Fintype.linearIndependent_iff.1 c.li (fun i => φ (a i - b i)) ?_ j
  funext f v
  by_contra n
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at n
  obtain ⟨-, e1, e2⟩ := (ev p S.X hp).2 S.t S.tr
  obtain ⟨z, z1, z2⟩ := ((e2 _ n).and S.fin.1.compl_mem_cofinite).exists
  obtain ⟨V, hV⟩ := (e1 z).1
  have hV' : V ∈ S.X.PP S.t S.Bᶜ := ⟨hV.1, hV.2.1, by rw [show S.X.ev V S.t = z from hV.2.2]; exact z2⟩
  obtain ⟨m1, m2⟩ := sum_smul_mem_and_ev_sum_smul c (fun i => φ (a i - b i)) f v hV'
  refine (z1 V hV).not_lt ((ev_eq_zero_iff_valuation_lt_one hV.1 m1).1 (m2.trans ?_))
  have := congrArg φ (sub_eq_zero.2 (e f v V hV'))
  rw [← Finset.sum_sub_distrib, map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, mul_comm, mul_comm (a i - b i), ← smul_eq_mul, ← map_smul, Algebra.smul_def]
  rfl
end
theorem coe_eq_algebraMap_padicComplex (a : Qb p) : (a : ℂ_[p]) = algebraMap (Qb p) ℂ_[p] a := rfl
theorem periodMatrixExists_of_pullbacks : NormalisedPullbacksExist → SenTheoryCharts.PlaceValuesAndConjugacy → PadicSimpsonCocycles.CornerIsLinearForm → PadicSimpsonCocycles.CocycleSpanRankAndBound → SurfaceActionWeightCriterion.CornerGermSemilinear → SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → PeriodMatrixExists := by
  intro pux ev ht fb hc sy' p _ _ Q G _ _ _ _ _ _ _ g h r x pro ⟨hr, op, ⟨z, z1, z2⟩, k1, dp⟩ ⟨a, b, sf⟩
  have hp : p ≠ 2 := dp.2.1
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := pro, sf := sf }
  have hx : Y.IsSurfaceSystemOf r.ker x := ⟨op, z, z1, z2⟩
  let N : OpenNormalSubgroup Q := ⟨⟨r.ker, op⟩, r.normal_ker⟩
  obtain ⟨ρ₀, h0⟩ := exists_matrixRep_mulVec_eq_conj (Y := Y) sy' r hr hx
  have hm := zc_hm_and_hm_comp sy' hx
  have h1 : ∀ q α, ∀ u ∈ r.ker, NodalCurveWithGroup.hm r.ker x (ρ₀ (r q) *ᵥ α) u = NodalCurveWithGroup.hm r.ker x α (q⁻¹ * u * q) := fun q α u hu => by
    have := h0 q _ (hm α).1
    rw [(hm α).2] at this
    rw [this]
    exact hm_comp_apply_of_zc (Y := Y) sy' hx (zc_conj_of_normal (hm α).1 q) hu
  refine ⟨ρ₀, fun q α u hu => ?_, fun S ω ρ F c => ?_⟩
  · rw [MulAut.conj_apply, h1 _ _ _ (r.normal_ker.conj_mem _ hu q)]; congr 1; group
  obtain rfl : x = fun i => (z i).1 := funext z1
  obtain ⟨_, ht⟩ := ht p hp
  obtain ⟨-, t2, t3⟩ := ht Q g h S N z pro z2 k1
  obtain ⟨_, fb⟩ := fb p hp
  have f1 : Module.finrank ℂ_[p] (S.CocycleValueSpan r.ker (fun i => (z i).1) 1) = h := (fb Q g h S N z pro z2 k1).1
  generalize (fun i => (z i).1) = x at *
  clear ht fb
  have t4 : ∀ α, ∃ w : Fin h → ℂ_[p], ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv 1 (NodalCurveWithGroup.hm r.ker x α) f v V = ∑ i, w i * S.X.ev V (ω i f v) := fun α => by
    obtain ⟨n, a, H, a1, a2⟩ := t3 α
    choose d hd using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 ((c.sp _).1 (a1 i))
    refine ⟨fun j => ∑ i, a i * d i j, fun f v V hV => (a2 f v V hV).trans ?_⟩
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hd i]
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [(sum_smul_mem_and_ev_sum_smul c _ f v hV).2]
    simp only [coe_eq_algebraMap_padicComplex, map_sum, map_mul, Finset.mul_sum, mul_assoc]
  choose w hw using t4
  have lin : IsLinearMap ℂ_[p] w := ⟨fun α β => eq_of_sum_mul_ev_eq ev hp c fun f v V hV => by
      obtain ⟨y, hy⟩ := t2 f v V hV
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hw _ f v V hV]
      exact (hy _).symm.trans (((isLinearMap_sy y).1 _ _).trans (by rw [hy, hy])),
    fun s β => eq_of_sum_mul_ev_eq ev hp c fun f v V hV => by
      obtain ⟨y, hy⟩ := t2 f v V hV
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← hw _ f v V hV]
      exact (hy _).symm.trans (((isLinearMap_sy y).2 _ _).trans (by rw [hy]; rfl))⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin h) (Ix h) ℂ_[p], IsPeriodMatrix₂ S r ω x A := ⟨LinearMap.toMatrix' (lin.mk' _), fun α f v V hV => by
    rw [LinearMap.toMatrix'_mulVec]; exact hw α f v V hV⟩
  have ker : LinearMap.ker A.mulVecLin = S.CocycleValueSpan r.ker x 1 := by
    refine le_antisymm (fun α e => ?_) (Submodule.span_le.2 ?_)
    · unfold NodalCurveWithGroup.CocycleValueSpan
      refine Submodule.subset_span ⟨1, _, (hm α).1, funext fun i => (map_one _).symm, (hm α).2, fun f v V hV => ?_⟩
      rw [hA α f v V hV, show A *ᵥ α = 0 from e]; simp
    rintro _ ⟨ψ, l, y, e1, rfl, e3⟩
    have e4 := (((sy' p Y r.ker).2 h x hx).2.2.1 _ _ _ _ y zc_one_zero (e1.trans (funext fun i => map_one _))).1
    refine eq_of_sum_mul_ev_eq ev hp c (a := A *ᵥ _) fun f v V hV => ?_
    rw [← hA _ f v V hV, cv_congr_of_eqOn (Y := Y) hc S N.toOpenSubgroup y (fun u hu => ⟨(e4 hu).symm,
      hm_comp_apply_of_zc (Y := Y) sy' hx (zc_mono_of_eqOn le_rfl y fun u hu => (e4 hu).symm) hu⟩) f v hV, e3 f v V hV]
    simp
  have sur : Function.Surjective A.mulVec := by
    have := A.mulVecLin.finrank_range_add_finrank_ker
    rw [ker, f1] at this
    exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := A.mulVecLin.range) (by simpa using this))
  obtain ⟨-, ⟨F', pu⟩, p3⟩ := pux p h _ F A c.bi sur
  refine ⟨A, F', hA, pu, by convert (p3 F' pu).1 using 1; omega, sur, fun α => by rw [← ker]; rfl, fun q => ?_⟩
  obtain ⟨q, rfl⟩ := hr q
  refine Matrix.ext_iff_mulVec.2 fun α => .trans (eq_of_sum_mul_ev_eq ev hp c fun f v V hV => ?_) (Matrix.mulVec_mulVec α _ A)
  rw [← Matrix.mulVec_mulVec, ← hA _ f v V hV,
    cv_congr_of_eqOn (Y := Y) hc S N.toOpenSubgroup (zc_conj_of_normal (Y := Y) (O := r.ker) (l := NodalCurveWithGroup.hm r.ker x α) (hm α).1 q) (fun u hu => ⟨rfl, h1 q α u hu⟩) f v hV]
  have e : S.cv 1 (fun u => NodalCurveWithGroup.hm r.ker x α (q⁻¹ * u * q)) f v V = S.cv 1 (NodalCurveWithGroup.hm r.ker x α) (q⁻¹ * f) v V := by
    simp only [NodalCurveWithGroup.cv, Pi.one_apply, mul_assoc, mul_inv_rev, inv_inv]
  refine e.trans ((hA _ _ v V hV).trans ?_)
  generalize A *ᵥ α = β
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c.ac]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [(sum_smul_mem_and_ev_sum_smul c _ f v hV).2]
  simp only [coe_eq_algebraMap_padicComplex, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
end ProPGrothendieck.SurfaceActionLimitTower.J
