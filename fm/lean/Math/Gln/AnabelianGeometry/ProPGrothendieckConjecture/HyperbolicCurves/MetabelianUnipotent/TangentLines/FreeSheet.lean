import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.VanishingNearOne

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {n : ℕ}
theorem isOpen_setOf_injective_on_finiteDimensional (W : Submodule ℚ_[p] (Fin n → ℂ_[p])) [FiniteDimensional ℚ_[p] W] : IsOpen {a : Fin n → Qb p | ∀ w ∈ W, ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0} := by
  let φ (b : Fin n → Qb p) : W →L[ℚ_[p]] ℂ_[p] := ∑ j, (b j : ℂ_[p]) • (ContinuousLinearMap.proj j).comp W.subtypeL
  have e b : Function.Injective (φ b) ↔ ∀ w ∈ W, ∑ j, (b j : ℂ_[p]) * w j = 0 → w = 0 := by simp [injective_iff_map_eq_zero, φ]
  have c : Continuous φ := continuous_finsetSum _ fun j _ => ((UniformSpace.Completion.continuous_coe _).comp (f := fun b : Fin n → Qb p => b j) (continuous_apply j)).smul continuous_const
  simp only [← e]
  exact ContinuousLinearMap.isOpen_injective.preimage c
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {A : Cu X Q} (hp : p ≠ 2)
include hp
theorem exists_sheet_values_free {f : Fin n → X.Ω} (li : LinearIndependent (Qb p) f) (o : ∀ r, f r ∈ A.LayerFunctionSet ⊤) (m : ∀ r (V : A.P), f r ∈ V.1) (T : Finset (Fin n → ℂ_[p])) :
    ∃ V ρ b, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → ∀ w ∈ closedSpanAddSubgroup T, ∑ j, (X.ev W (f j) : ℂ_[p]) * w j = 0 → w = 0 := by
  classical
  let U := Submodule.span ℚ_[p] (T : Set (Fin n → ℂ_[p]))
  have : FiniteDimensional ℚ_[p] U := .span_of_finite _ T.finite_toSet
  obtain ⟨_, V, ⟨-, i⟩, -⟩ := (placesOfLargeDegree_holds p X hp A.t A.B n f ((T ×ˢ .univ).image fun x : (Fin n → ℂ_[p]) × Fin n => x.1 x.2) A.mp.rc.1 A.mp.rc.2.1 li).nonempty
  obtain ⟨ε, e0, hε⟩ := Metric.isOpen_iff.1 (isOpen_setOf_injective_on_finiteDimensional U) (fun j => X.ev V (f j)) fun w a h => funext fun j => congrArg Subtype.val
    (Fintype.linearIndependent_iff.1 i (fun j => ⟨w j, by
      clear h
      induction a using Submodule.span_induction with
      | mem x a => exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mk_mem_product a (Finset.mem_univ j))))
      | zero => exact zero_mem _
      | add _ _ _ _ a b => exact add_mem a b
      | smul c _ _ a => exact IntermediateField.smul_mem _ a⟩) ((Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h) j)
  obtain ⟨ρ, b, sh⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 _ _ _ 0 1 (co_rc0 A.mp ⊤) fun _ hs => A.mp.ft hs.1).1 V.1 V.2
  choose r r0 M hM using fun j => exists_norm_eval_sub_le_mul j_s0 hp A ⊤ (o j) (m j) V
  have t : Tendsto (fun z : Qb p => ‖z‖) (𝓝[≠] 0) (𝓝 0) := tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  obtain ⟨z, ⟨z0, z1⟩, z2⟩ := (((show ∀ᶠ z : Qb p in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).and (t.eventually (ge_mem_nhds (norm_pos_iff.2 sh.1)))).and
    (eventually_all.2 fun j => (t.eventually (ge_mem_nhds (r0 j))).and ((t.const_mul (M j)).eventually (gt_mem_nhds (show M j * 0 < ε by simpa))))).exists
  have sq := re_small sh sh.2.1 z0 z1
  exact ⟨V, z, b, sq, fun W w u a => hε ((dist_pi_lt_iff e0).2 fun j => (dist_eq_norm _ _).trans_lt ((hM j z b W (z2 j).1 sq w).trans_lt (z2 j).2)) u (mem_span_of_mem_closedSpanAddSubgroup a)⟩
theorem fourPlace_relation_of_free_combination (tg : A.IsProPGroupOfCurve₂) {l : Fin n → Q → ℂ_[p]} (w : ∀ r, A.HasWeight₂ ⊤ 1 (l r)) {a : Fin n → Qb p} (i : ∀ q, ∑ j, (a j : ℂ_[p]) * l j q = 0 → (l · q) = 0) {V u}
    (h : A.IsBoundaryOfFourPointClass ⊤ (∑ r, (a r : ℂ_[p]) • l r) V ((∑ r, (a r : ℂ_[p]) • l r) u)) (r) : A.IsBoundaryOfFourPointClass ⊤ (l r) V (l r u) := by
  refine nearOne_mono (nearOne_and (nearOne_and h ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1) (nearOne_and (nearOne_forall fun i => (w i).2) (nearOne_forall fun i => nearOne_res_smul_eq (a i)))) fun s ⟨⟨q, κ, k, _⟩, b, c⟩ g m => ?_
  have e j := additive_map_alternating_product (w j).1 (g := A.π ∘ g) (fun _ => trivial) (o := u) (o' := κ u) trivial trivial
  simp only [b _ κ k u trivial, pow_one, Function.comp] at e
  refine sub_eq_zero.1 ((e r).symm.trans (congrFun (i _ ?_) r))
  have y := q g m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at y
  rw [galois_smul_sum_mul] at y
  simp only [e, c, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (zC p _)] at y ⊢
  exact sub_eq_zero.2 y
end
theorem movingPointOftenUnlike_of (km : discNotFiniteUnionAlike) : movingPointOftenUnlike := by
  intro p _ X hp Q _ _ _ _ _ _ A tg nc n f l Θ E fΘ fE li w ⟨r₀, n₀⟩ hΘ
  refine frequently_iff.2 fun {S} ⟨Z, hZ, hS⟩ => ?_
  have gJ := gm_mem_of_rc A.mp.rc
  obtain ⟨P, _, _, _, _, _, _, A', t', et, sB, hJ⟩ := exists_covering_curve_same_parameter hp A.mp.rc.1 (((A.mp.rc.2.1.eventually_cofinite_notMem).and hZ).and (eventually_all.2 fun r => eventually_cofinite_mem_of_mem_PP A.mp.rc.1 (f r)))
    (gm_and_germ (P := (· ∈ X.PointwiseFixingSubgroup (Set.range f))) ⟨_, Set.finite_range f, fun s => (Fx_le_Fx_of_subset Set.subset_union_left ·)⟩
      (gm_iff_eventually_germFilter.2 ((eventually_all_finite (fΘ.insert 1)).2 fun θ _ => gm_iff_eventually_germFilter.1 (f3_gm gJ θ))))
  have hV : ∀ V : A'.P, V.1 ∈ X.PP A.t A.Bᶜ ∧ X.ev V A.t ∈ Z ∧ ∀ r, f r ∈ V.1 := fun ⟨V, a, b, c⟩ => by
    rw [et] at b c
    have := not_not.1 (mt (sB ·) c)
    exact ⟨⟨a, b, this.1.1⟩, this.1.2, fun r => this.2 r V ⟨a, b, rfl⟩⟩
  have mJ : ∀ s ∈ A'.J, s ∈ A.J := fun s m => by simpa using (hJ s m).2 1 (Set.mem_insert _ _)
  obtain ⟨ψ, e1, w1⟩ := exists_pullback_weight_one hp tg nc t' (one_mem _) fun s m => (hJ s m).2 1 (Set.mem_insert _ _)
  simp only [inv_one, one_mul, mul_one] at e1
  have key : ∀ i : E ⊕ Θ, ∃ (m : Fin n → P → ℂ_[p]) (d : Fin n → X.Au → ℂ_[p]), (∀ r, A'.HasWeight₂ ⊤ 1 (m r)) ∧ (∃ r, m r ≠ 0) ∧ ∀ V W : A.P, i.elim (fun x : E => x.1 = W) (fun x : Θ => x.1 • W.1 = V.1) →
      HoldsNearIdentity₃ X fun s => ∀ g ∈ A'.J, s • V.1 = g • V.1 → ∃ g' ∈ A.J, s • W.1 = g' • W.1 ∧ ∀ r, l r (A.π g) - l r (A.π g') = m r (A'.π g) - d r s := by
    rintro (⟨W, -⟩ | ⟨θ, m⟩)
    · refine ⟨fun r => l r ∘ ψ, fun r s => pointCocycleClass A l W s r, fun r => w1 _ (w r), ⟨r₀, fun o => n₀ (hom_eq_zero_of_vanishing_near_one tg (w r₀).1 (gm_of_rc_of_forall_mem A'.mp.rc fun s m => ?_))⟩, ?_⟩
      · rw [← e1 s m]; exact congrFun o _
      · rintro V _ rfl
        exact nearOne_mono (nearOne_smul_place_eq W.2.1 gJ) fun s ⟨g', a, b⟩ g c _ => ⟨g', a, b, fun r => by beta_reduce; rw [pointCocycleClass_eq l a b, ← e1 g c]; rfl⟩
    · obtain ⟨c, nI⟩ := hΘ θ m
      have h := fun s a => (hJ s a).2 θ (.inr m)
      obtain ⟨φ, e2, w2⟩ := exists_pullback_weight_one hp tg nc t' c h
      refine ⟨fun r => l r ∘ ψ - l r ∘ φ, fun r s => l r (A.π (s * (θ⁻¹ * s * θ)⁻¹)), fun r => ?_, by_contra fun o => nI (gm_of_rc_of_forall_mem A'.mp.rc fun s m r => ?_), fun V W e => ?_⟩
      · have a := w1 _ (w r)
        have b := w2 _ (w r)
        exact ⟨by simpa [neg_add_eq_sub] using d1_lin (-1) b.1 a.1, nearOne_mono (nearOne_and a.2 b.2) fun s o κ g u m => by
          beta_reduce
          rw [Pi.sub_apply, Pi.sub_apply, o.1 κ g u m, o.2 κ g u m, ← mul_sub]
          exact congrArg _ (padicAbsGaloisGroup_smul_sub _ _ _).symm⟩
      · rw [← e1 s m, ← e2 s m]
        exact (sub_eq_zero.1 (congrFun (not_not.1 fun q => o ⟨r, q⟩) _)).symm
      · obtain ⟨D, fD, k⟩ := gJ
        refine ⟨D ∪ θ '' D, fD.union (fD.image _), fun s a g b y => ?_⟩
        have j := k _ (mem_fixing_union_iff₂.2 ⟨mul_mem (mem_fixing_union_iff₂.1 a).1 (inv_mem (f3_conj (mem_fixing_union_iff₂.1 a).2)), res_eq_one_iff_fixes_Cs.1 (by simp [res_eq_one_iff_fixes_Cs.2 c])⟩)
        refine ⟨_, mul_mem j (h g b), ?_, fun r => ?_⟩
        · change θ • W.1 = V.1 at e
          rw [show s * (θ⁻¹ * s * θ)⁻¹ * (θ⁻¹ * g * θ) = s * θ⁻¹ * s⁻¹ * g * θ by group]
          simp only [mul_smul, e, ← y, inv_smul_smul]
          rw [← e, inv_smul_smul]
        · rw [A.mp.mul _ j _ (h g b), trivial_cocycle_map_mul (w r).1 trivial trivial, ← e1 g b, ← e2 g b]
          simp only [Pi.sub_apply, Function.comp]
          ring
  choose m d k1 k2 k3 using key
  obtain ⟨T, hT⟩ := exists_values_mem_closedSpanAddSubgroup hp tg fun r => (w r).1
  obtain ⟨V₀, ρ, b, sq, ij⟩ := exists_sheet_values_free hp (A := A') li (fun r s a => mem_Fx_iff_forall_apply_eq.1 (hJ s a.1).1 _ ⟨r, rfl⟩) (fun r V => (hV V).2.2 r) T
  have := fΘ.to_subtype
  have := fE.to_subtype
  obtain ⟨V, v, hF⟩ := km p X hp P A' t' (E ⊕ Θ) n m T (fun i => {V | ∃ c ∈ closedSpanAddSubgroup T, HoldsNearIdentity₃ X fun s => ∀ g ∈ A'.J, s • V.1 = g • V.1 → ∀ r,
      m i r (A'.π g) - d i r s = zC p (X.χ s) * X.res s • c r - c r}) V₀ ρ b sq fun i => ⟨k1 i, k2 i, fun U ⟨c, c1, c2⟩ W ⟨c', d1, d2⟩ =>
    ⟨c - c', sub_mem c1 d1, fun r => nearOne_mono (nearOne_and c2 d2) fun s ⟨x, y⟩ g a => by
      rw [Pi.sub_apply, padicAbsGaloisGroup_smul_sub]
      linear_combination x _ (a 0).1.1 (a 0).2 r - y _ (a 1).1.1 (a 1).2 r - x _ (a 2).1.1 (a 2).2 r + x _ (a 3).1.1 (a 3).2 r⟩⟩
  refine ⟨⟨V, (hV V).1⟩, hS (hV V).2.1, ?_⟩
  rintro W o _ rfl _ ⟨u, rfl⟩ q
  obtain ⟨i, hi⟩ : ∃ i : E ⊕ Θ, i.elim (fun x : E => x.1 = W) (fun x : Θ => x.1 • W.1 = V.1) := o.elim (fun a => ⟨.inl ⟨W, a⟩, rfl⟩) fun ⟨θ, a, b⟩ => ⟨.inr ⟨θ, a⟩, b⟩
  refine hF i ⟨_, hT u, nearOne_mono (nearOne_and (k3 i ⟨V, (hV V).1⟩ W hi) (nearOne_forall (fourPlace_relation_of_free_combination hp tg w (fun y => ij V v _ (hT y)) q))) fun s ⟨x, y⟩ g a e r => ?_⟩
  obtain ⟨g', a', e', z⟩ := x g a e
  have j : g ∈ A.LayerAutomorphismSet ⊤ ∧ s • V.1 = g • V.1 := ⟨⟨mJ g a, trivial⟩, e⟩
  have := y r ![g, g', g, g] (Fin.forall_fin_succ.2 ⟨j, Fin.forall_fin_succ.2 ⟨⟨⟨a', trivial⟩, e'⟩, Fin.forall_fin_two.2 ⟨j, j⟩⟩⟩)
  rw [← z r, ← this]
  exact (sub_add_cancel _ (l r (A.π g))).symm
end ProPGrothendieck.HyperbolicCurves
