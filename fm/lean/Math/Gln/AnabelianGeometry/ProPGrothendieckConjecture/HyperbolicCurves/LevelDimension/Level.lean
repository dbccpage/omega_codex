import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise Matrix
section
variable {k K I : Type} [Field k] [Field K] [Algebra k K] {y : I → K} {z : I → k} (sp : ∀ f : MvPolynomial I k, aeval y f = 0 → eval z f = 0)
include sp
theorem eq_sum_mul_of_eq_sum_algebraMap_mul {n : ℕ} {u : I} {w : Fin n → I} {d : Fin n → k} (e : y u = ∑ i, algebraMap k K (d i) * y (w i)) : z u = ∑ i, d i * z (w i) := by
  have := sp (X u - ∑ i, C (d i) * X (w i)) (by simp [e])
  simpa [sub_eq_zero] using this
theorem mem_zs_of_eval_map_eq_zero {n : ℕ} (w : Fin n → I) (F : MvPolynomial (Fin n ⊕ Fin n) k)
    (e : ∀ a b : Fin n → K, ∑ i, a i * y (w i) = 0 → ∑ i, b i * y (w i) = 0 → eval (Sum.elim a b) (map (algebraMap k K) F) = 0) (j : Fin n) (hj : z (w j) ≠ 0) :
    (fun i => z (w i)) ∈ C.FormCurvePoints F := by
  refine ⟨fun h => hj (congrFun h j), fun a b ha hb => ?_⟩
  let P : (Fin n → k) → Fin n → MvPolynomial I k := fun a i => C (a i * (z (w j))⁻¹) * X (w j) - (∑ m, C (a m) * X (w m)) * C (Pi.single (M := fun _ => k) j (z (w j))⁻¹ i)
  have h1 : ∀ a, ∑ i, aeval y (P a i) * y (w i) = 0 := fun a => by
    simp only [P, map_sub, map_mul, aeval_C, aeval_X, map_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, Finset.sum_eq_single j (f := fun i => algebraMap k K (Pi.single (M := fun _ => k) j (z (w j))⁻¹ i) * y (w i)) (fun i _ hi => by simp [hi]) (by simp),
      Finset.sum_mul, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.single_eq_same]; ring
  have h2 : ∀ a, a ⬝ᵥ (fun i => z (w i)) = 0 → ∀ i, eval z (P a i) = a i := fun a ha i => by
    simp only [P, map_sub, map_mul, eval_C, eval_X, map_sum]
    rw [show ∑ m, a m * z (w m) = 0 from ha, mul_assoc, inv_mul_cancel₀ hj]; simp
  have := sp (aeval (Sum.elim (P a) (P b)) F) (by
    rw [comp_aeval_apply, ← e _ _ (h1 a) (h1 b), eval_map, aeval_def]
    congr 1; funext i; cases i <;> rfl)
  rw [← coe_aeval_eq_eval, RingHom.coe_coe, comp_aeval_apply] at this
  rw [← this, ← coe_aeval_eq_eval, RingHom.coe_coe]
  congr 2; funext i
  cases i with
  | inl i => exact (h2 a ha i).symm
  | inr i => exact (h2 b hb i).symm
end
theorem exists_minor_ne_zero_of_linearIndependent₂ {K P : Type} [Field K] {n : ℕ} (b : Fin n → P → K) (c : Fin 3 → Fin n → K) (li : LinearIndependent K fun m V => ∑ i, c m i * b i V) :
    ∃ i j V W, b i V * b j W - b i W * b j V ≠ 0 := by
  by_contra! H
  obtain ⟨W, hW⟩ := Function.ne_iff.1 (li.ne_zero 0)
  refine hW (Fintype.linearIndependent_iff.1 li ![-∑ i, c 1 i * b i W, ∑ i, c 0 i * b i W, 0] (funext fun V => ?_) 1)
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, zero_mul, add_zero, Pi.zero_apply, neg_mul]
  rw [neg_add_eq_zero, mul_comm, Finset.sum_mul_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by linear_combination c 0 i * c 1 j * H i j V W
theorem exists_linearMap_apply_eq_of_forall_finset {k M N I : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (u : I → M) (g : I → N)
    (H : ∀ s : Finset I, ∃ β : M →ₗ[k] N, ∀ i ∈ s, β (u i) = g i) : ∃ β : M →ₗ[k] N, ∀ i, β (u i) = g i := by
  have le : LinearMap.ker (Finsupp.linearCombination k u) ≤ LinearMap.ker (Finsupp.linearCombination k g) := fun c hc => by
    obtain ⟨β, hβ⟩ := H c.support
    have := congrArg β (LinearMap.mem_ker.1 hc)
    rw [map_zero] at this
    rw [LinearMap.mem_ker, ← this, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul, hβ i hi]
  obtain ⟨β, hβ⟩ := LinearMap.exists_extend ((Submodule.liftQ _ _ le).comp (LinearMap.quotKerEquivRange _).symm.toLinearMap)
  refine ⟨β, fun i => ?_⟩
  have := LinearMap.congr_fun hβ ⟨_, LinearMap.mem_range_self _ (Finsupp.single i 1)⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image] at this
  simpa using this
theorem exists_linearMap_apply_eq_of_linearIndependent {k M N I : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {u : I → M} (li : LinearIndependent k u) (g : I → N) :
    ∃ β : M →ₗ[k] N, ∀ i, β (u i) = g i := by
  obtain ⟨β, hβ⟩ := LinearMap.exists_extend ((Finsupp.linearCombination k g).comp li.repr)
  refine ⟨β, fun i => ?_⟩
  have := LinearMap.congr_fun hβ ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, li.repr_eq_single i _ rfl] at this
  simpa using this
variable {p : ℕ} [Fact p.Prime]
theorem sum_smul_mem_and_ev_sum_smul₂ {X : ClosedCurveField p} {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {n : ℕ} {g : Fin n → X.Ω} (m : ∀ i, g i ∈ V) (a : Fin n → Qb p) :
    (∑ i, a i • g i) ∈ V ∧ X.ev V (∑ i, a i • g i) = ∑ i, a i * X.ev V (g i) := by
  have m' : ∀ i, X.c (a i) * g i ∈ V := fun i => mul_mem (c_mem_valuationSubring v _) (m i)
  simp only [Algebra.smul_def, ← c_eq_algebraMap₂]
  exact ⟨sum_mem fun i _ => m' i, by rw [place_ev_sum v _ _ fun i _ => m' i]; exact Finset.sum_congr rfl fun i _ => place_ev_c_mul v _ (m i)⟩
theorem iz_of_imp_off_zeros (hp : p ≠ 2) {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t) {B : Set (Qb p)} {R R' : X.PP t Bᶜ → Prop} (H : InfinitelyManyParameterValues X t B R) {u : X.Ω} (hu : u ≠ 0)
    (e : ∀ V, R V → X.ev V u ≠ 0 → R' V) : InfinitelyManyParameterValues X t B R' := by
  refine (Set.Infinite.sdiff H (((ev_holds₂ p X hp).2 t ht).2.2 u hu)).mono ?_
  rintro _ ⟨⟨V, r, rfl⟩, n⟩
  exact ⟨V, e V r ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 (not_not.1 n V ⟨V.2.1, V.2.2.1, rfl⟩)).2, rfl⟩
theorem eq_sum_smul_of_forall_ev_eq (hp : p ≠ 2) {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t) {B : Set (Qb p)} (H : InfinitelyManyParameterValues X t B fun _ => True) {u : X.Ω} {n : ℕ} {g : Fin n → X.Ω} {a : Fin n → Qb p}
    (e : ∀ V : X.PP t Bᶜ, u ∈ V.1 ∧ (∀ i, g i ∈ V.1) ∧ X.ev V u = ∑ i, a i * X.ev V (g i)) : u = ∑ i, a i • g i := by
  by_contra h
  obtain ⟨_, V, f, -⟩ := (iz_of_imp_off_zeros hp ht H (sub_ne_zero.2 h) (R' := fun _ => False) fun V _ n => n (by
    obtain ⟨e1, e2, e3⟩ := e V
    obtain ⟨b1, b2⟩ := sum_smul_mem_and_ev_sum_smul₂ V.2.1 e2 a
    rw [place_ev_sub V.2.1 e1 b1, b2, e3, sub_self])).nonempty
  exact f
theorem two_le_finrank_of_ev_minor_ne_zero {X : ClosedCurveField p} {V W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (w : IsPlaceTrivialOnConstants ℚ_[p] W) {u u' : X.Ω} (m : u ∈ V ∧ u' ∈ V ∧ u ∈ W ∧ u' ∈ W)
    (e : X.ev V u * X.ev W u' - X.ev W u * X.ev V u' ≠ 0) (N : Submodule (Qb p) X.Ω) [Module.Finite (Qb p) N] (h : u ∈ N) (h' : u' ∈ N) : 2 ≤ Module.finrank (Qb p) N := by
  refine le_of_eq_of_le (by simp) (LinearIndependent.fintype_card_le_finrank (b := ![(⟨u, h⟩ : N), ⟨u', h'⟩]) (LinearIndependent.pair_iff.2 fun a b z => ?_))
  have z' : ∑ i, ![a, b] i • ![u, u'] i = 0 := by simpa using congrArg Subtype.val z
  have h1 := (sum_smul_mem_and_ev_sum_smul₂ v (g := ![u, u']) (by simp [m]) ![a, b]).2
  have h2 := (sum_smul_mem_and_ev_sum_smul₂ w (g := ![u, u']) (by simp [m]) ![a, b]).2
  rw [z', place_ev_zero v] at h1
  rw [z', place_ev_zero w] at h2
  simp only [Fin.sum_univ_two, Matrix.cons_val] at h1 h2
  exact ⟨mul_right_cancel₀ e (by linear_combination X.ev V u' * h2 - X.ev W u' * h1), mul_right_cancel₀ e (by linear_combination X.ev W u * h1 - X.ev V u * h2)⟩
theorem levelDimension_of_k_eq_zero {Y : ClosedProPSurfaceGroup p} {S : NodalCurveWithGroup p Y.Q Y.g} (k0 : S.k = 0) {G : Type} [Group G] {r : Y.Q →* G} {h : ℕ} {ω ρ F} (c : IsLayerChowData (h := h) S r ω ρ F) :
    LinearIndependent (Qb p) fun i => ω i 1 0 := by
  obtain ⟨r0, -, -, -, -, h3, -⟩ := weightCriterion_tw_holds p Y S k0
  refine Fintype.linearIndependent_iff.2 fun a ha => Fintype.linearIndependent_iff.1 c.li a ?_
  funext f v
  obtain rfl : v = 0 := Fin.ext (by have := v.2; simp only [Fin.val_zero]; omega)
  obtain ⟨s, hs, rfl⟩ := h3 f
  have := (((c.sp (∑ i, a i • ω i)).2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))).1 1 0).2.1 s hs
  rw [one_mul] at this
  apply s.injective
  rw [this]
  simpa using ha
theorem levelDimension_of_ly_of_dim (co : RestrictionCompositionFormRules) (gp : SourcePointsOnTargetCurve) [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {X : ClosedCurveField p} {t B J} {Y : ClosedProPSurfaceGroup p} {S : NodalCurveWithGroup p Y.Q Y.g} {π} (mp : IsUnramifiedContinuousMap X t B J π) (kp : MapsKernelsToKernels X t B π S) {G : Type} [Group G] [Fintype G] {r : Y.Q →* G}
    {h : ℕ} {x : Ix h → Y.Q} {ω ρ F} (hL : IsDeepLayerWithGenerators p Y.g r x) (d : Dim p (S.CocycleValueSpan r.ker x)) (c : IsLayerChowData (h := h) S r ω ρ F) : ∃ L : Fin h → Y.Q → ℂ_[p],
    (∀ i, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 (L i) ∧ ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv 1 (L i) f v V = S.X.ev V (ω i f v)) ∧
    (∀ l (a : Fin h → Qb p), NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → (∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv 1 l f v V = S.X.ev V ((∑ i, a i • ω i) f v)) →
      ∀ V, CocycleForm X t B π 1 l V = ∑ i, algebraMap _ ℂ_[p] (a i) * CocycleForm X t B π 1 (L i) V) ∧
    (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → ∃ w : Fin h → ℂ_[p], CocycleForm X t B π 1 l = fun V => ∑ i, w i * CocycleForm X t B π 1 (L i) V) ∧
    ∀ l : Fin 3 → _, (∀ i, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 (l i)) → LinearIndependent ℂ_[p] (fun i => CocycleForm X t B π 1 (l i)) → InfinitelyManyParameterValues X t B fun V => ∀ a b : Fin h → ℂ_[p],
      ∑ i, a i * CocycleForm X t B π 1 (L i) V = 0 → ∑ i, b i * CocycleForm X t B π 1 (L i) V = 0 → eval (Sum.elim a b) (map (algebraMap _ ℂ_[p]) F) = 0 := by
  have hx : Y.IsSurfaceSystemOf r.ker x := ⟨hL.2.1, hL.2.2.1⟩
  let N : OpenNormalSubgroup Y.Q := ⟨⟨r.ker, hL.2.1⟩, r.normal_ker⟩
  obtain ⟨_, -, hA⟩ := periodMatrixExists_holds p Y.Q G Y.g h r x Y.pro hL ⟨Y.a, Y.b, Y.sf⟩
  obtain ⟨A, F', am, pu, -, su, -⟩ := hA S ω ρ _ c
  have hm := zc_hm_and_hm_comp weightCriterion_sy_holds hx
  have C := (co p X Y.odd t B J Y.Q π mp N.toOpenSubgroup).2 1
  have uq : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → CocycleForm X t B π 1 l = CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x (l ∘ x)) := fun l z =>
    (C l z).1 _ _ (fun _ _ => rfl) fun u hu => (hm_comp_apply_of_zc weightCriterion_sy_holds hx z hu).symm
  have k0 : ∀ α, A *ᵥ α = 0 → CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x α) = 0 := fun α e => kp N _ (hm α).1 fun f v V hV => by rw [am α f v V hV, e]; simp
  have ad : ∀ (a : ℂ_[p]) α β, CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x (a • α + β)) = a • CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x α) + CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x β) := fun a α β => by
    obtain ⟨z, e⟩ := hm α
    obtain ⟨z', e'⟩ := hm β
    rw [← (C _ z).2.1 a _ z', uq (_ + _) ⟨z.1, (z.2.1.const_smul a).add z'.2.1, rfl, fun u hu v hv => ⟨by simp, by
      simp only [Pi.add_apply, Pi.smul_apply, (z.2.2.2 u hu v hv).2, (z'.2.2.2 u hu v hv).2, smul_eq_mul]; ring⟩⟩]
    congr 2
    exact congrArg₂ (a • · + ·) e.symm e'.symm
  let Φ : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] (X.PP t Bᶜ → ℂ_[p]) :=
    { toFun := fun α => CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x α)
      map_add' := fun α β => by simpa using ad 1 α β
      map_smul' := fun a α => by simpa [k0 0 (by simp)] using ad a α 0 }
  choose α hα using fun i => su (Pi.single i 1)
  have key : ∀ β, CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x β) = fun V => ∑ i, (A *ᵥ β) i * CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x (α i)) V := fun β => by
    have : Φ (β - ∑ i, (A *ᵥ β) i • α i) = 0 := k0 _ (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hα]
      exact sub_eq_zero.2 (pi_eq_sum_univ' _))
    rw [map_sub, sub_eq_zero, map_sum] at this
    refine this.trans (funext fun V => ?_)
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  refine ⟨fun i => NodalCurveWithGroup.hm r.ker x (α i), fun i => ⟨(hm _).1, fun f v V hV => by rw [am _ f v V hV, hα]; simp [Pi.single_apply]⟩, fun l a z e V => ?_,
    fun l z => ⟨_, (uq l z).trans (key _)⟩, fun l z li => ?_⟩
  · rw [uq l z, key, eq_of_sum_mul_ev_eq ev_holds₂ Y.odd c (a := A *ᵥ (l ∘ x)) (b := fun i => algebraMap _ ℂ_[p] (a i)) fun f v V hV => ?_]
    rw [← am _ f v V hV, cv_congr_of_eqOn (weightCriterion_hc_of_hf fieldNaturality_holds) S N.toOpenSubgroup z (fun u hu => ⟨rfl, hm_comp_apply_of_zc weightCriterion_sy_holds hx z hu⟩) f v hV, e f v V hV]
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [(sum_smul_mem_and_ev_sum_smul c _ f v hV).2]
    simp only [coe_eq_algebraMap_padicComplex, map_sum, map_mul]
  · obtain ⟨u, hu, hF⟩ := eval_eq_mul_eval_of_isNormalisedPullback pu
    refine Set.Infinite.mono ?_ (gp p X t B J Y S π mp G h r x F' (fun i => l i ∘ x) hL d ⟨_, _, _, _, c, am, pu⟩ kp (by simpa only [← uq _ (z _)] using li))
    rintro _ ⟨V, hV, rfl⟩
    refine ⟨V, fun a b ha hb => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := su a
    obtain ⟨b, rfl⟩ := su b
    exact (mul_eq_zero.1 ((hF a b).symm.trans (hV a b (by rw [key]; exact ha) (by rw [key]; exact hb)))).resolve_left hu
end ProPGrothendieck.HyperbolicCurves
