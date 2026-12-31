import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.ConjugationInvariance

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem lp_ht' : W0 → KummerCocyclesFixedFields → InertiaGeneration → InertiaAtMarkedPoints → HomomorphismsWithGivenValues → LayerRepresentations → CornerRules → FieldNaturality → CornerIsLogarithmicForm → CornerIsLinearForm := by
  intro w km cg iy hm sb cr' hf hv p _ _ hp
  obtain ⟨_, iy⟩ := iy p hp
  obtain ⟨_, hm⟩ := hm p hp
  obtain ⟨_, sb⟩ := sb p hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O x h1 h2 h3 => ?_⟩
  replace iy := iy Q g h S O x h1 h2 h3
  replace hm := (hm Q g h S O x h1 h2 h3).1
  choose L lM lJ _ _ lR using fun v => sb Q g h S O x h1 h2 h3 v O le_rfl
  beta_reduce at iy hm ⊢
  unfold NodalCurveWithGroup.cv
  generalize NodalCurveWithGroup.hm (p := p) O.toSubgroup (fun i => (x i : Q)) = l at hm ⊢
  have mJ : ∀ v s, s ∈ S.X.PointwiseFixingSubgroup (L v) ↔ s ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ S.π v s ∈ O.toSubgroup := fun v s => Set.ext_iff.1 (lJ v) s
  have ad : ∀ α, ∀ a ∈ O.toSubgroup, ∀ b ∈ O.toSubgroup, l α (a * b) = l α a + l α b := fun α a ha b hb => by simpa using ((hm α).1.2.2.2 a ha b hb).2
  have l1 : ∀ α, l α 1 = 0 := fun α => by simpa using ad α 1 (one_mem _) 1 (one_mem _)
  have cj : ∀ f, ∀ a ∈ O.toSubgroup, f * a * f⁻¹ ∈ O.toSubgroup := fun f a ha => O.isNormal'.conj_mem a ha f
  have R := fun α v f => lR v 2 (fun q => !![1, l α q; 0, 1]) f (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
      fin_cases i <;> fin_cases j <;> first | exact continuousOn_const | exact (hm α).1.2.1)
    (by rw [l1]; exact Matrix.one_fin_two.symm) (fun a ha b hb => by rw [ad α a ha b hb]; simp [add_comm])
  have tL : ∀ v, S.t ∈ L v := fun v => lM v (S.curveCondition v).1
  have geo : ∀ v, S.X.PointwiseFixingSubgroup (S.M v) ≤ S.X.PointwiseFixingSubgroup (insert S.t S.X.ConstantField₃) := fun v => Fx_le_Fx_of_subset (Set.insert_subset (S.curveCondition v).1 (by rintro _ ⟨a, rfl⟩; exact (S.M v).algebraMap_mem a))
  have cg' : ∀ v, ∀ V ∈ S.X.PP S.t S.Bᶜ, ∀ c c' : S.X.Au → ℂ_[p], (∀ s ∈ S.X.PointwiseFixingSubgroup (L v), c s = c' s) → cr S.X S.t 1 c V = cr S.X S.t 1 c' V := fun v V hV c c' e =>
    congrFun (congrFun (((cr' p S.X hp S.t S.B ⊥ V hV).1 2 (fun s => !![1, c s; 0, 1]) (fun s => !![1, c' s; 0, 1])).1 (gm_of_rc_of_holds_on_subgroup (R 0 v 1).1 fun s hs => by rw [e s hs])) 0) 1
  refine ⟨fun α => ⟨(hm α).1, (hm α).2.1⟩, fun f v V hV => exists_sy_eq_of_linear (fun α => cr S.X S.t 1 (fun s => l α (f * S.π v s * f⁻¹)) V) fun u a b => ?_, fun α => ?_⟩
  · rw [← (((cr' p S.X hp S.t S.B _ V hV).2 1 _ _).1 (R a v f).1 (R b v f).1).2 u]
    exact cg' v V hV _ _ fun s hs => ((hm a).2.2 _ (cj f _ ((mJ v s).1 hs).2)).2 u b
  choose hT G g1 g2 g3 using fun f v => linear_form_eq_zC_mul_residue hv hp (R α v f).1 (Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (tL v))) S.fin.2
  choose T hT hT' using hT
  have iv : ∀ f v, ∀ o ∈ O.toSubgroup, ∀ V ∈ S.X.PP S.t S.Bᶜ, cr S.X S.t 1 (fun s => l α (o * f * S.π v s * (o * f)⁻¹)) V = cr S.X S.t 1 (fun s => l α (f * S.π v s * f⁻¹)) V :=
    fun f v o ho V hV => cg' v V hV _ _ fun s hs => by
      have m := cj f _ ((mJ v s).1 hs).2
      have := ad α o ho _ (inv_mem ho)
      rw [mul_inv_cancel, l1] at this
      rw [show o * f * S.π v s * (o * f)⁻¹ = o * (f * S.π v s * f⁻¹) * o⁻¹ by group, ad α _ (mul_mem ho m) _ (inv_mem ho), ad α _ ho _ m]
      linear_combination -this
  have n0 : O.toSubgroup.index ≠ 0 := by
    obtain ⟨e, he⟩ := h1 O.toOpenSubgroup
    exact he ▸ pow_ne_zero e (Fact.out : p.Prime).ne_zero
  have : O.toSubgroup.FiniteIndex := ⟨n0⟩
  obtain ⟨n, a, μ, hμ⟩ := exists_coordinates_on_span_finite (K := Qb p) (⋃ q : Q ⧸ O.toSubgroup, ⋃ v, T q.out v) (Set.finite_iUnion fun q => Set.finite_iUnion fun v => hT _ v)
  refine ⟨n, a, fun i f v => G f v (μ i), fun i => ⟨fun f v => ⟨fun o ho => ?_, fun s hs => ?_, (g1 f v _).2.1, ?_⟩, ?_⟩, fun f v V hV => ?_⟩
  · exact eq_of_ev_eq_off_finite w.ev hp S.tr S.fin.1 fun V hV => ⟨(g1 _ _ _).2.1 V hV, (g1 _ _ _).2.1 V hV, by rw [g2 _ _ _ V hV, g2 _ _ _ V hV, iv f v o ho V hV]⟩
  · refine eq_of_ev_eq_off_finite w.ev hp S.tr S.fin.1 fun W hW => ?_
    have hV := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (geo v hs)) hW
    generalize e : s⁻¹ • W = V at hV
    obtain rfl : W = s • V := by rw [← e, smul_inv_smul]
    have m := (g1 (f * S.π v s) v (μ i)).2.1 V hV
    refine ⟨apply_mem_smul_valuationSubring_iff.2 m, (g1 _ _ _).2.1 _ hW, ?_⟩
    rw [ev_smul_apply_of_fixes_c hV.1 (mem_Fx_insert_Cs_iff.1 (geo v hs)).2 m, g2 _ _ _ V hV, g2 _ _ _ _ hW, cr_smul_eq_of_conj hf cr' hp (R α v _).1 (geo v hs) (fun c hc => ?_) hV]
    have c1 := ((mJ v c).1 hc).1
    have := S.mul v s hs _ (mul_mem (mul_mem (inv_mem hs) c1) hs)
    rw [mul_assoc s⁻¹, mul_inv_cancel_left, S.mul v c c1 s hs, ← mul_assoc s⁻¹] at this
    rw [mul_assoc f, ← this]; congr 1; group
  · have k : ∀ V u u', IsParameterWithDlog S.t S.B V u u' → ¬ S.IsMarkedPlaceAtVertex v V → V.valuation (u' * G f v (μ i)) < 1 := fun V u u' m nk => by
      obtain ⟨r, rfl, r1, s, hs, e, e0, e1, e2⟩ := exists_roots_inertia_km_of_pm km cg hp S.tr (tL v) (gm_of_rc_of_holds_on_subgroup (R α v f).1 fun _ a => a) m
      have := g3 f v (μ i) V r u' m r1 s hs _ e1 e2
      rw [(R α v f).2 V (pl_of_pm_conjugation m) nk s ((mJ v s).1 hs).1 e1, mul_one, mul_inv_cancel, l1, map_zero, map_natCast, coe_Qb_eq_algebraMap, coe_Qb_eq_algebraMap, map_zero, zero_eq_mul, map_eq_zero] at this
      exact (ev_eq_zero_iff_valuation_lt_one (pl_of_pm_conjugation m) ((g1 f v _).2.2 V _ _ m)).1 (this.resolve_left (Nat.cast_ne_zero.2 e0))
    refine ⟨fun V hV u e => ?_, fun V hV n => ?_⟩
    · have m : IsParameterWithDlog S.t S.B V _ _ := .inl ⟨hV, rfl, rfl⟩
      subst e
      exact ⟨(g1 f v _).2.2 V _ _ m, or_iff_not_imp_left.2 (k V _ _ m)⟩
    · have := k V _ _ (.inr ⟨hV, n, rfl, rfl⟩) (by
        rintro ⟨b, rfl, s, hs, rfl⟩
        exact n (smul_mem_PP_of_mem_Fx_insert_Cs (geo _ hs) (S.marking₂ b).1).2.1)
      rwa [neg_mul, Valuation.map_neg] at this
  · have yO : ∀ b, S.y b (.ofAdd (O.toSubgroup.index : ℤ_[p])) ∈ O.toSubgroup := fun b => by
      rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact Subgroup.pow_index_mem _ _
    have k : ∀ f b, (μ i (l α (f * S.y b (.ofAdd (O.toSubgroup.index : ℤ_[p])) * f⁻¹)) : ℂ_[p]) = O.toSubgroup.index * S.rs (fun f v => G f v (μ i)) f b := fun f b => by
      obtain ⟨s, hs, e1, e2⟩ := (iy b).2.1 (.ofAdd (O.toSubgroup.index : ℤ_[p]))
      obtain ⟨c, c1, c2⟩ := (iy b).2.2 s hs e1
      obtain ⟨r, r0, r1⟩ := (km p S.X hp).1 (S.t - S.X.c (S.X.ev (S.P b) S.t))
      have := g3 f _ (μ i) _ r _ (.inl ⟨(S.marking₂ b).1, r0, rfl⟩) r1 s ((mJ _ s).2 ⟨hs, e2 ▸ yO b⟩) _ e1 (c2 r r0 r1)
      have c3 : c = O.toSubgroup.index * ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ) := by
        rw [Units.eq_mul_inv_iff_mul_eq, mul_comm]
        exact Multiplicative.ofAdd.injective ((S.marking₂ b).2.2.1 (c1.symm.trans e2))
      rw [e2, r0, c3] at this
      rw [this, NodalCurveWithGroup.rs, map_mul, map_mul, map_natCast, map_natCast]; ring
    intro f j
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n0 : (O.toSubgroup.index : ℂ_[p]) ≠ 0) ?_
    have := S.edge j (.ofAdd (O.toSubgroup.index : ℤ_[p]))
    rw [mul_add, ← k, ← k, ← coe_Qb_add, ← map_add, ← ad α _ (cj _ _ (yO _)) _ (cj _ _ (yO _)), eq_inv_of_mul_eq_one_right this, mul_zero,
      show ∀ c d : Q, f * c * d * (f * c)⁻¹ * (f * (c * d * c⁻¹)⁻¹ * f⁻¹) = 1 from fun c d => by group, l1, map_zero, coe_Qb_eq_algebraMap, map_zero]
  · obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup f
    have m := Submodule.span_mono ((Set.subset_iUnion (fun v => T (f : Q ⧸ O.toSubgroup).out v) v).trans
      (Set.subset_iUnion (fun q : Q ⧸ O.toSubgroup => ⋃ v, T q.out v) f)) (hT' _ v V hV)
    rw [show (f : Q ⧸ O.toSubgroup).out = f * o * f⁻¹ * f by rw [ho]; group, iv f v _ (cj f _ o.2) V hV] at m
    refine (hμ _ m).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [g2 _ _ _ V hV, mul_comm, Algebra.smul_def]; rfl
end ProPGrothendieck.PadicSimpsonCocycles
