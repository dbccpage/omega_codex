import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.VertexExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open Filter Topology
theorem exists_closed_subgroup_eq_image_fx (kt : CurveGroupComparison) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1)) : ∃ D : Subgroup Q, (D : Set Q) = S.π v '' S.X.PointwiseFixingSubgroup (S.M v) ∧ IsClosed (D : Set Q) ∧ ∀ b, S.vx b = v → ∀ a, S.y b a ∈ D := by
  obtain ⟨alg, ψ, -, op, pl⟩ := kt p S.X hp (S.M v) _ (S.curveCondition v).2
  have : CharZero (S.M v) := charZero_of_injective_algebraMap (algebraMap (Qb p) (S.M v)).injective
  have : IsAlgClosure (S.M v) S.X.Ω := ⟨inferInstance, alg⟩
  have : IsGalois (S.M v) S.X.Ω := inferInstance
  let π : S.X.PointwiseFixingSubgroup (S.M v) →* Q := MonoidHom.mk' (fun s => S.π v s) fun s t => S.mul v _ s.2 _ t.2
  have hc : Continuous (π.comp ψ.toMonoidHom) := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one] at hU
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_of_eventually₂ hU
    obtain ⟨T, hT, h⟩ := S.con v N.toOpenSubgroup
    have o := (op (N.toSubgroup.comap π)).2 ⟨T, hT, fun s hs => h s ((_root_.mem_fixingSubgroup_iff _).2 (by
      rintro x (hx | hx)
      · exact (_root_.mem_fixingSubgroup_iff _).1 hs x hx
      · exact (_root_.mem_fixingSubgroup_iff _).1 s.2 x hx))⟩
    exact mem_of_superset (o.mem_nhds (by simp)) fun γ hγ => hN _ hγ
  have cl : IsClosed (π.range : Set Q) := by
    have := (isCompact_range hc).isClosed
    rwa [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, ψ.surjective.range_comp] at this
  refine ⟨π.range, ?_, cl, ?_⟩
  · ext q; constructor
    · rintro ⟨s, rfl⟩; exact ⟨s, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
  rintro b rfl a
  obtain ⟨m1, m2, -, -, m5⟩ := S.marking₂ b
  obtain ⟨c, hc⟩ := (pl (S.P b)).1.1 m1.1
  obtain ⟨_, _, _, -⟩ := (S.curveCondition (S.vx b)).2
  obtain ⟨γ, hγ⟩ := CurveSurfaceGroup.exists_canonicalGenerator p (ε := S.X.ζ) S.X.ep hc
  have h1 : S.y b (.ofAdd (S.u (S.vx b) : ℤ_[p])) ∈ π.range := ⟨ψ γ, m5 _ ((((pl _).2 c hc).2.2.1 γ).2 hγ)⟩
  have h2 : ∀ z : ℤ_[p], S.y b (.ofAdd (z * S.u (S.vx b))) ∈ π.range := fun z => by
    refine PadicInt.denseRange_natCast.induction_on z (cl.preimage (m2.comp (continuous_ofAdd.comp (continuous_mul_const _)))) fun n => ?_
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
    exact pow_mem h1 n
  simpa using h2 (a.toAdd * ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ))
theorem layerMayerVietoris_of_boundedCochainGluing : CurveGroupComparison → BoundedCochainGluing → LayerMayerVietoris := by
  intro kt mt p _ Q _ _ _ _ _ g S A _ _ _ M hp hQ hA hM O l D hD hl he
  have nO : O.toSubgroup.Normal := inferInstance
  choose E e1 e2 e3 using exists_closed_subgroup_eq_image_fx kt hp S
  obtain rfl : D = fun v => (E v : Set Q) := funext fun v => (hD v).trans (e1 v).symm
  have sub : ∀ x y : A, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖x - y‖ ≤ M := fun x y hx hy => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  choose a a1 a2 a3 a4 using fun v => exists_bounded_primitive_on_vertex O (E v) (e2 v) (fun f => l f v) M hM fun f => hl f v
  have a5 : ∀ v f, ∀ o ∈ O, ∀ e ∈ E v, a v (o * f * e) - a v (o * f) = a v (f * e) - a v f := fun v f o ho e h => by
    have := a4 v f _ (nO.conj_mem' _ ho f) e h
    rwa [show f * (f⁻¹ * o * f) = o * f by group] at this
  let δ : Fin S.k → Q → A := fun i f => a (S.vx (i, false)) (f * S.τ i) - a (S.vx (i, true)) f
  have δb : ∀ i f, ‖δ i f‖ ≤ M := fun i f => sub _ _ (a2 _ _) (a2 _ _)
  have ed : ∀ i f z, f * S.y (i, true) z * S.τ i = f * S.τ i * S.y (i, false) z⁻¹ := fun i f z => by
    rw [eq_inv_of_mul_eq_one_right (S.edge i z), map_inv]; group
  have dd : ∀ i f z, δ i (f * S.y (i, true) z) - δ i f = (a (S.vx (i, false)) (f * S.τ i * S.y (i, false) z⁻¹) - a (S.vx (i, false)) (f * S.τ i)) -
      (a (S.vx (i, true)) (f * S.y (i, true) z) - a (S.vx (i, true)) f) := fun i f z => by simp only [δ, ed]; abel
  have ex := fun i => exists_approx_coboundary_norm_le O.toSubgroup (S.y (i, true)).range (fun f u => δ i (f * u) - δ i f) 0 M
    (fun f u _ w _ => by rw [mul_assoc]; abel) (fun f u _ => sub _ _ (δb _ _) (δb _ _)) (by
      rintro f n hn _ ⟨z, rfl⟩
      rw [dd, dd, a4 _ f n hn _ (e3 _ _ rfl _), show f * n * S.τ i = f * S.τ i * ((S.τ i)⁻¹ * n * S.τ i) by group,
        a4 _ _ _ (nO.conj_mem' _ hn _) _ (e3 _ _ rfl _), sub_self, norm_zero]) (by
      rintro f _ ⟨z, rfl⟩ hz
      have hz' : S.y (i, true) z⁻¹ ∈ O := by rw [map_inv]; exact O.toSubgroup.inv_mem hz
      have hf : S.y (i, false) z⁻¹ ∈ O := by
        have := nO.conj_mem' _ hz (S.τ i)
        rwa [ed, inv_mul_cancel, one_mul] at this
      have m : S.y (i, true) z ∈ (E (S.vx (i, true)) ∩ O : Set Q) := ⟨e3 _ _ rfl _, hz⟩
      have one : (1 : Q) ∈ (E (S.vx (i, true)) ∩ O : Set Q) := ⟨one_mem _, O.toSubgroup.one_mem⟩
      have l1 : l f (S.vx (i, true)) 1 = 0 := by simpa using ((hl f _).2 1 one).2.1 1 one
      have l2 := ((hl f _).2 _ m).2.1 _ ⟨e3 _ _ rfl z⁻¹, hz'⟩
      rw [← map_mul, mul_inv_cancel, map_one, l1] at l2
      rw [dd, a3 _ _ _ ⟨e3 _ _ rfl _, hf⟩, a3 _ _ _ m, eq_neg_of_add_eq_zero_left l2.symm, sub_neg_eq_add, he f i _ hz', norm_zero])
  choose s s1 s2 s3 using ex
  have sc : ∀ i, Continuous (s i) := fun i => continuous_of_eq_continuous_on_cosets O.toSubgroup O.isOpen _ fun f => ⟨fun _ => s i f, continuous_const, s2 i f⟩
  obtain ⟨bd, sol⟩ := mt p Q g S A M hp hQ hA hM (fun i f => s i f - δ i f) (fun i f => sub _ _ (s1 _ _) (δb _ _)) _ fun _ => Iff.rfl
  obtain ⟨φ, hφ⟩ := sol (fun i => (sc i).sub (((a1 _).comp (continuous_mul_const _)).sub (a1 _))) fun i f z => by
    have := norm_le_zero_iff.1 (s3 i f _ ⟨z, rfl⟩)
    rw [← sub_eq_zero, ← this]; abel
  obtain ⟨f1, f2, f3⟩ := id hφ
  let L : Fin (S.r + 1) → Q → A := fun v f => a v f + φ v f
  have Lc : ∀ v, Continuous (L v) := fun v => (a1 v).add (f1 v)
  have Le : ∀ i f, L (S.vx (i, false)) (f * S.τ i) - L (S.vx (i, true)) f = s i f := fun i f => by
    have := f3 i f
    rw [eq_add_of_sub_eq this.symm]; simp only [L, δ]; abel
  have cst : ∀ o ∈ O, ∀ v f, L 0 o - L 0 1 = L v (o * f) - L v f := fun o ho v f => by
    have := (mt p Q g S A 0 hp hQ hA le_rfl (fun _ _ => 0) (fun _ _ => by simp) _ fun _ => Iff.rfl).1 (fun v f => L v (o * f) - L v f)
      ⟨fun v => ((Lc v).comp (continuous_const_mul o)).sub (Lc v), fun v f γ hγ => by
        have m : S.π v γ ∈ E v := by rw [← SetLike.mem_coe, e1]; exact ⟨γ, hγ, rfl⟩
        have := a5 v f o ho _ m
        simp only [L, ← mul_assoc, f2 v _ γ hγ, eq_add_of_sub_eq this]; abel, fun i f => by
        have h1 := Le i (o * f)
        have h2 := s2 i f _ (nO.conj_mem' _ ho f)
        rw [show f * (f⁻¹ * o * f) = o * f by group, ← h1, ← Le i f, mul_assoc] at h2
        rw [← sub_eq_zero.2 h2]; abel⟩ 0 v 1 f
    simpa only [mul_one] using sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨fun o => L 0 o - L 0 1, ((Lc 0).sub continuous_const).continuousOn, fun u hu => ⟨?_, fun w _ => ?_⟩, fun f v u hu => ?_⟩
  · refine le_of_eq_of_le (congrArg _ ?_) (sub _ _ (sub _ _ (a2 0 u) (a2 0 1)) (bd φ hφ 0 0 1 u))
    simp only [L]; abel
  · simp only [cst u hu 0 w]; abel
  · obtain ⟨γ, hγ, e⟩ := (e1 v).le hu.1
    have := f2 v f γ hγ
    rw [e] at this
    simp only [cst _ (nO.conj_mem _ hu.2 f) v f]
    simp only [L, inv_mul_cancel_right, this, ← a3 v f u hu]; abel
end ProPGrothendieck.SurfaceActionWeightCriterion
