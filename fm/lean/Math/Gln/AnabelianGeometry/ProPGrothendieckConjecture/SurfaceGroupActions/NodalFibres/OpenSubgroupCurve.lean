import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientActionSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.GaloisPlacesAbove
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.OpenSubgroups

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem exists_curve_fixing_eq_open_subgroup {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t) (H : Subgroup X.Au) {T : Set X.Ω} (hT : T.Finite)
    (h1 : X.PointwiseFixingSubgroup T ≤ H) (h2 : ∀ s ∈ H, s t = t) : ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ ∃ M : IntermediateField k X.Ω,
      Cv M ∅ ∧ t ∈ M ∧ X.PointwiseFixingSubgroup M = H := by
  have ht' : Transcendental ℚ_[p] t := fun a => ht (a.tower_top _)
  have d : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p), trdeg_eq_zero (R := ℚ_[p]), zero_add, X.dim]
  have m := mem_adjoin_simple_self ℚ_[p] t
  have cv : Cv ℚ_[p]⟮t⟯ ∅ := ⟨fg_adjoin_of_finite (by simp), (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ m ht').1, algebraicClosure_adjoin_transcendental_eq_bot ht', (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ m ht').2, Set.finite_empty⟩
  have := cv.2.2.2.1
  have : CharZero ℚ_[p]⟮t⟯ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have := isGalois_of_isAlgClosed_charZero ℚ_[p]⟮t⟯ X.Ω
  let i : (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) →* X.Au := (X.PointwiseFixingSubgroup _).subtype.comp (galEquivFixingSubgroup ℚ_[p]⟮t⟯).toMonoidHom
  obtain ⟨k, fd, M, ι, hι, hM, e⟩ := TowerLevels₃.exists_curve_fixed_by_open_subgroup (κ := Qb p) cv (H.comap i) (Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset ((isOpen_setOf_fixes_of_finite hT).mem_nhds fun _ _ => rfl) fun s hs => h1 (mem_pointwiseFixer_iff.2 hs)))
  have tM : t ∈ M := by
    have := (ι ⟨t, m⟩).2
    rwa [hι] at this
  have f : ∀ s : X.Au, s t = t → s ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮t⟯ := fun s h => by rw [Fx_adjoin_eq]; exact mem_Fx_singleton_iff.2 h
  refine ⟨k, fd, M, hM, tM, le_antisymm (fun s hs => ?_) fun s hs => ?_⟩
  · exact (e ((galEquivFixingSubgroup _).symm ⟨s, f s (mem_pointwiseFixer_iff.1 hs t tM)⟩)).2 (mem_pointwiseFixer_iff.1 hs)
  · exact mem_pointwiseFixer_iff.2 ((e ((galEquivFixingSubgroup _).symm ⟨s, f s (h2 s hs)⟩)).1 hs)
theorem nodalFibre_V0 : V0 := by
  intro p _ Y Z A hA S w hR
  classical
  obtain ⟨G₀, hG₀⟩ := gal_fg (S.curveCondition w).2
  let G : Set S.X.Ω := insert S.t G₀
  have hG : adjoin (Qb p) G = S.M w := le_antisymm (adjoin_le_iff.2 (Set.insert_subset (S.curveCondition w).1 (hG₀ ▸ subset_adjoin _ _)))
    (hG₀ ▸ adjoin.mono _ _ _ (Set.subset_insert _ _))
  have eM : S.X.PointwiseFixingSubgroup (S.M w) = S.X.PointwiseFixingSubgroup G ⊓ S.X.PointwiseFixingSubgroup S.X.ConstantField₃ := by rw [← hG, Fx_adjoin_Qb_eq_Fx_union_Cs, Fx_union_eq_inf]
  have nr : ∀ s ∈ S.X.PointwiseFixingSubgroup G, ∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M w), s * γ * s⁻¹ ∈ S.X.PointwiseFixingSubgroup (S.M w) := fun s hs γ h => by
    rw [eM] at h ⊢
    exact ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hs h.1) (Subgroup.inv_mem _ hs), Fx_Cs_normal.conj_mem _ h.2 s⟩
  have mk : ∀ J : Subgroup S.X.Au, J ≤ S.X.PointwiseFixingSubgroup G → (∀ s ∈ J, ∀ b, ∃ γ ∈ S.X.PointwiseFixingSubgroup (S.M w), γ • S.P b = s • S.P b) →
      ∀ s ∈ J, ∀ V, S.IsMarkedPlaceAtVertex w V ↔ S.IsMarkedPlaceAtVertex w (s • V) := fun J hJ h => by
    have : ∀ s ∈ J, ∀ V, S.IsMarkedPlaceAtVertex w V → S.IsMarkedPlaceAtVertex w (s • V) := by
      rintro s hs _ ⟨b, hb, δ, hδ, rfl⟩
      obtain ⟨γ, hγ, e⟩ := h s hs b
      exact ⟨b, hb, s * δ * s⁻¹ * γ, mul_mem (nr s (hJ hs) δ hδ) hγ, by rw [mul_smul, e, ← mul_smul, ← mul_smul, inv_mul_cancel_right]⟩
    exact fun s hs V => ⟨this s hs V, fun h => by simpa using this _ (inv_mem hs) _ h⟩
  let H : Subgroup S.X.Au :=
    { carrier := {s | s ∈ S.X.PointwiseFixingSubgroup G ∧ (∀ V, S.IsMarkedPlaceAtVertex w V ↔ S.IsMarkedPlaceAtVertex w (s • V)) ∧ ∃ e ∈ A, Z.pr e = S.X.res s ∧
        ∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M w), S.π w (s * γ * s⁻¹) = Z.κ e (S.π w γ)}
      one_mem' := ⟨one_mem _, by simp, 1, one_mem _, by simp, by simp⟩
      mul_mem' := by
        rintro s s' ⟨a, b, e, c, d, f⟩ ⟨a', b', e', c', d', f'⟩
        refine ⟨mul_mem a a', fun V => by rw [mul_smul, ← b, ← b'], e * e', mul_mem c c', by simp [d, d'], fun γ h => ?_⟩
        rw [map_mul, MulAut.mul_apply, ← f' γ h, ← f _ (nr s' a' γ h)]
        exact congrArg _ (by simp only [mul_assoc, mul_inv_rev])
      inv_mem' := by
        rintro s ⟨a, b, e, c, d, f⟩
        refine ⟨inv_mem a, fun V => by rw [b (s⁻¹ • V), smul_inv_smul], e⁻¹, inv_mem c, by simp [d], fun γ h => ?_⟩
        have := f _ (nr _ (inv_mem a) γ h)
        rw [show s * (s⁻¹ * γ * s⁻¹⁻¹) * s⁻¹ = γ by group] at this
        rw [this, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] }
  have le : S.X.PointwiseFixingSubgroup (S.M w) ≤ S.X.PointwiseFixingSubgroup G := eM ▸ inf_le_left
  have h1 : S.X.PointwiseFixingSubgroup (S.M w) ≤ H := fun s hs => by
    refine ⟨le hs, mk _ le (fun s hs b => ⟨s, hs, rfl⟩) s hs, Z.j (S.π w s), hA.2.1 ⟨_, rfl⟩, ?_, fun γ h => Z.con.2.1 ?_⟩
    · rw [(Z.inn 1 _).2, res_eq_one_iff_mem_Fx_Cs.2 (eM.le hs).2]
    · rw [(Z.inn _ _).1, ← map_inv, ← map_mul, ← map_mul, ← S.mul w s hs γ h, eq_mul_inv_iff_mul_eq.2 (S.mul w _ (nr s (le hs) γ h) s hs).symm,
        inv_mul_cancel_right]
  obtain ⟨T, hT, hTe⟩ := hR w ⊤
  have fG : G.Finite := G₀.finite_toSet.insert _
  choose U hU using fun b => exists_openSubgroup_res_lift_stabilizer (S.marking₂ b).1.1 fG
  choose c hc using fun b => (openSubgroupsFiniteConstants_holds p).2 _ (U b).isOpen
  have le' : S.X.PointwiseFixingSubgroup (G ∪ T ∪ ⋃ b, S.X.c '' c b) ≤ S.X.PointwiseFixingSubgroup G := pointwiseFixer_antitone fun x h => Or.inl (Or.inl h)
  have h2 : S.X.PointwiseFixingSubgroup (G ∪ T ∪ ⋃ b, S.X.c '' c b) ≤ H := fun s hs => by
    obtain ⟨e, he, -, d, f⟩ := hTe s (pointwiseFixer_antitone (fun x h => Or.inl (Or.inr h)) hs)
    refine ⟨le' hs, mk _ le' (fun s hs b => ?_) s hs, e, he, d, fun γ h => (f γ h).2⟩
    obtain ⟨s', a, g, r⟩ := hU b (S.X.res s) (hc b _ fun x h => c_injective₂ (by
      rw [c_res_apply]; exact mem_pointwiseFixer_iff.1 hs _ (Or.inr (Set.mem_iUnion.2 ⟨b, x, h, rfl⟩))))
    refine ⟨s * s'⁻¹, eM.ge ⟨Subgroup.mul_mem _ (le' hs) (Subgroup.inv_mem _ a), res_eq_one_iff_mem_Fx_Cs.1 (by simp [r])⟩, ?_⟩
    rw [mul_smul, inv_smul_eq_iff.2 g.symm]
  obtain ⟨k, fd, M, cv, tM, e⟩ := exists_curve_fixing_eq_open_subgroup S.tr H ((fG.union hT).union (Set.finite_iUnion fun b => (c b).finite_toSet.image _)) h2
    fun s hs => mem_pointwiseFixer_iff.1 hs.1 _ (Set.mem_insert _ _)
  refine ⟨k, inferInstance, inferInstance, M, fd, cv, le_antisymm (adjoin_le_iff.2 fun x h => ?_) ?_, fun s hs => ?_⟩
  · exact (forall_Fx_apply_eq_iff_mem_field ev_holds₂ Y.odd S.tr (F := (S.M w).restrictScalars ℚ_[p]) (S.curveCondition w).1 x).1 fun s hs => mem_pointwiseFixer_iff.1 (e.ge (h1 hs)) x h
  · rw [← hG]
    exact adjoin.mono _ _ _ fun x h => (forall_Fx_apply_eq_iff_mem_field ev_holds₂ Y.odd S.tr (F := M.restrictScalars ℚ_[p]) tM x).1 fun s hs => mem_pointwiseFixer_iff.1 (e.le hs).1 x h
  · exact ⟨fun V => ((e.le hs).2.1 V).1, (e.le hs).2.2⟩
end ProPGrothendieck.NodalFibres
