import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p g : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1))
theorem exists_finite_fixer_vertexField_eq : ∃ T : Set S.X.Ω, T.Finite ∧ S.X.PointwiseFixingSubgroup (S.M v) = S.X.PointwiseFixingSubgroup (T ∪ S.X.ConstantField₃) := by
  obtain ⟨_, _, _, -⟩ := (S.curveCondition v).2
  have : Algebra.EssFiniteType (Polynomial (Qb p)) (RatFunc (Qb p)) := .of_isLocalization _ (nonZeroDivisors _)
  have : Algebra.EssFiniteType (Qb p) (RatFunc (Qb p)) := .comp _ (Polynomial (Qb p)) _
  obtain ⟨T, e⟩ := IntermediateField.essFiniteType_iff.1 (Algebra.EssFiniteType.comp (Qb p) (RatFunc (Qb p)) (S.M v))
  exact ⟨T, T.finite_toSet, by rw [← e, Fx_adjoin_Qb_eq_Fx_union_Cs]⟩
theorem fixer_vertexField_le_fixer_insert : S.X.PointwiseFixingSubgroup (S.M v) ≤ S.X.PointwiseFixingSubgroup (insert S.t S.X.ConstantField₃) := Fx_le_Fx_of_subset (by
  rintro _ (rfl | ⟨a, rfl⟩)
  exacts [(S.curveCondition v).1, (S.M v).algebraMap_mem a])
theorem vertexProjection_one : S.π v 1 = 1 := by simpa using S.mul v 1 (one_mem _) 1 (one_mem _)
theorem vertexProjection_eq_one_of_smul_eq {V : S.X.ValuationRings} (hV : V ∈ S.X.PP S.t S.Bᶜ) {s : S.X.Au} (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) (e : s • V = V) : S.π v s = 1 :=
  (S.ker v ⟨s, hs⟩).2 fun _ _ _ _ h => h V hV.1 (fun b _ _ a k => hV.2.2 (k ▸ smul_mem_PP_of_mem_Fx_insert_Cs (fixer_vertexField_le_fixer_insert S v a) (S.marking₂ b).1).2.2) _ e
def layerSubgroup (O : Subgroup Q) : Subgroup S.X.Au where
  carrier := S.J O v
  one_mem' := ⟨one_mem _, by rw [vertexProjection_one]; exact one_mem _⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [S.mul v _ a.1 _ b.1]; exact mul_mem a.2 b.2⟩
  inv_mem' {s} a := ⟨inv_mem a.1, by
    have := S.mul v _ a.1 _ (inv_mem a.1)
    rw [mul_inv_cancel, vertexProjection_one] at this
    rw [eq_inv_of_mul_eq_one_right this.symm]; exact inv_mem a.2⟩
theorem layerGroup_le_fx_singleton (O : Subgroup Q) : layerSubgroup S v O ≤ S.X.PointwiseFixingSubgroup {S.t} := fun _ a => Fx_le_Fx_of_subset (by simp) (fixer_vertexField_le_fixer_insert S v a.1)
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (O : OpenNormalSubgroup Q)
theorem isUnramifiedContinuousRep_layerSubgroup {n : ℕ} (ρ : Q → Matrix (Fin n) (Fin n) ℂ_[p]) (f : Q) (c : ∀ i j, ContinuousOn (ρ · i j) O.toSubgroup) (h1 : ρ 1 = 1) (m : ∀ a ∈ O, ∀ b ∈ O, ρ (a * b) = ρ a * ρ b) :
    IsUnramifiedContinuousRep S.X S.t S.B (layerSubgroup S v O.toSubgroup) fun s => ρ (f * S.π v s * f⁻¹) := by
  refine ⟨S.tr, S.fin.1, fun _ a => Fx_le_Fx_of_subset (by simp) (fixer_vertexField_le_fixer_insert S v a.1), by simp [vertexProjection_one, h1], fun s a s' b => ?_, fun ε hε => ?_, fun V hV s hs e => ?_⟩
  · beta_reduce
    rw [← m _ (O.isNormal'.conj_mem _ a.2 f) _ (O.isNormal'.conj_mem _ b.2 f), S.mul v _ a.1 _ b.1]
    congr 1; group
  · have o : (O.toSubgroup : Set Q) ∈ nhds 1 := O.isOpen'.mem_nhds O.toSubgroup.one_mem
    have : ∀ᶠ a in nhds 1, a ∈ O.toSubgroup ∧ ∀ i j, ‖(ρ a - 1) i j‖ ≤ ε := by
      refine Filter.Eventually.and o (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_)
      filter_upwards [Metric.tendsto_nhds.1 ((c i j).continuousAt o) ε hε] with a ha
      rw [dist_eq_norm, h1] at ha
      exact ha.le
    obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 this
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w2 w3
    obtain ⟨T, t1, t2⟩ := S.con v N.toOpenSubgroup
    obtain ⟨T', t3, t4⟩ := exists_finite_fixer_vertexField_eq S v
    refine ⟨T ∪ T', t1.union t3, fun s hs => ?_⟩
    rw [Set.union_assoc, Fx_union_eq_inf, ← t4, ← Fx_union_eq_inf] at hs
    exact ⟨⟨Fx_le_Fx_of_subset Set.subset_union_right hs, (w1 (hN (t2 s hs))).1⟩, (w1 (hN (N.isNormal'.conj_mem _ (t2 s hs) f))).2⟩
  · have a := S.et v V hV s hs e
    have b := vertexProjection_eq_one_of_smul_eq S v hV a e
    exact ⟨⟨a, by rw [b]; exact one_mem _⟩, by simp [b, h1]⟩
theorem rc_upperTriangular_of_zc {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) (f : Q) :
    IsUnramifiedContinuousRep S.X S.t S.B (layerSubgroup S v O.toSubgroup) fun s => !![ψ (f * S.π v s * f⁻¹), c (f * S.π v s * f⁻¹); 0, 1] := by
  refine isUnramifiedContinuousRep_layerSubgroup S v O (fun a => !![ψ a, c a; 0, 1]) f (fun i j => ?_) ?_ fun a ha b hb => ?_
  · fin_cases i <;> fin_cases j
    exacts [z.1, z.2.1, continuousOn_const, continuousOn_const]
  · have := (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
    rw [z.2.2.1, mul_one] at this
    rw [z.2.2.1, show c 1 = 0 by linear_combination -this, Matrix.one_fin_two]
  · simp [z.2.2.2 a ha b hb, add_comm]
end
theorem mem_PP_compl_of_mem_Sp {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t B J V ρ b W} (h : IsSheetOverDisc X t B J V ρ b) (w : W ∈ SheetPlacesOverDisc X t V ρ b) : W ∈ X.PP t Bᶜ :=
  ⟨w.1.1, w.1.2.1, (h.2.2.2.1 _ w.1.2.2).1⟩
theorem exists_norm_apply_eq_norm_of_ne_zero {h : ℕ} {C : Type} [NormedField C] {α : Ix h → C} (n : α ≠ 0) : ∃ i, ‖α i‖ = ‖α‖ := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 n
  have : Nonempty (Ix h) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖α i‖
  exact ⟨i, (norm_le_pi_norm α i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)⟩
theorem radius_mul_norm_corner_le (hf : FieldNaturality) (gg : GG) {p g h : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    {S : NodalCurveWithGroup p Q g} {O : OpenNormalSubgroup Q} (x : Ix h → O) (hp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
    (U : S.SheetDatum O.toSubgroup) (α : Ix h → ℂ_[p]) : ∀ W ∈ U.P, ‖U.ρ‖ * ‖S.cv 1 (NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α) U.f U.v W‖ ≤ p ^ 12 * ‖α‖ := by
  intro W hW
  obtain ⟨u, β, b1, b2, rfl⟩ : ∃ (u : ℂ_[p]) (β : Ix h → ℂ_[p]), ‖β‖ ≤ 1 ∧ ‖u‖ = ‖α‖ ∧ α = u • β := by
    rcases eq_or_ne α 0 with rfl | n
    · exact ⟨0, 0, by simp⟩
    obtain ⟨i, hi⟩ := exists_norm_apply_eq_norm_of_ne_zero n
    have a0 : α i ≠ 0 := norm_ne_zero_iff.1 (by rwa [hi, norm_ne_zero_iff])
    exact ⟨α i, (α i)⁻¹ • α, by rw [norm_smul, ← hi, ← norm_mul, inv_mul_cancel₀ a0, norm_one], hi, by rw [smul_inv_smul₀ a0]⟩
  have r := fun α => rc_upperTriangular_of_zc S U.v O (homWithValues_apply_generators_and_norm_le O x hp hs α).1 U.f
  have cj : ∀ s ∈ layerSubgroup S U.v O.toSubgroup, U.f * S.π U.v s * U.f⁻¹ ∈ O := fun s a => O.isNormal'.conj_mem _ a.2 _
  have k1 := gg p S.X h2 S.t S.B _ U.V U.ρ U.b _ _ U.ok (layerGroup_le_fx_singleton S U.v _) (r β) (fun s a => ((homWithValues_apply_generators_and_norm_le O x hp hs β).2.2 _ (cj s a)).trans b1) (fun W hW => by
    have := (hf p S.X h2 S.t S.B _ _ _ (isUnramifiedContinuousRep_layerSubgroup S U.v O (fun a => !![(1 : Q → ℂ_[p]) a]) U.f (fun i j => continuousOn_const (c := !![(1 : ℂ_[p])] i j)) (by ext i j; fin_cases i; fin_cases j; rfl)
      (by simp)) W (mem_PP_compl_of_mem_Sp U.ok hW)).2.2 _ 0 (r β) ⟨∅, Set.finite_empty, fun _ _ => by beta_reduce; rw [smul_zero, exp_zero]; ext i j; fin_cases i; fin_cases j; rfl⟩
    rw [this]; simp) W hW
  obtain ⟨T, t1, t2⟩ := (r β).2.2.2.2.2.1 1 one_pos
  have k2 := (hf p S.X h2 S.t S.B _ _ _ (r β) W (mem_PP_compl_of_mem_Sp U.ok hW)).1 _ _ _ !![u, 0; 0, 1] (r (u • β)) ⟨T, t1, fun s a => by
    have e := homWithValues_smul_add O x hp hs u β 0 _ (cj s (t2 s a).1)
    rw [add_zero, norm_le_zero_iff.1 (((homWithValues_apply_generators_and_norm_le O x hp hs 0).2.2 _ (cj s (t2 s a).1)).trans norm_zero.le)] at e
    simp [e]⟩
  have k3 := congrFun (congrFun k2 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, mul_zero, add_zero, zero_add, mul_one] at k3
  rw [NodalCurveWithGroup.cv, cr, ← k3, norm_mul, ← b2, mul_left_comm, mul_comm _ ‖u‖]
  exact mul_le_mul_of_nonneg_left k1 (norm_nonneg _)

theorem corner_uniform_bound_of_base : W0 → CocyclesWithGivenValues → FieldNaturality → GG → CornerUniformBound := fun _ _ hf gg p _ _ h2 => ⟨p ^ 12, fun _ _ _ _ _ _ _ _ _ _ x hp hs _ => radius_mul_norm_corner_le hf gg h2 x hp hs⟩
end ProPGrothendieck.PadicSimpsonCocycles
