import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.CurveGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.HomomorphismSpace

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem f2_grp {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {g : ℕ} (hp : p ≠ 2) (hg : 2 ≤ g) (G : IsFunctionFieldOfGenus (Qb p) M g) :
    ∃ (Y : ClosedProPSurfaceGroup p) (h : ProPGrothendieck.Ge M →* Y.Q), Y.g = g ∧ IsCompleteCurveProPGroup p h := by
  have := isAlgebraic_of_gn G
  obtain ⟨Y, π, e, c, o, k⟩ := exists_su_grp_of_gn p hp hg X.Ω ⟨RingHom.id _⟩ G
  refine ⟨Y, π.comp (geometricGroupEquiv₂ M).symm.toMonoidHom, e, ⟨fg_of_gn G, ?_, eq_bot_of_isAlgClosed_of_isAlgebraic _, this, Set.finite_empty⟩,
    c.comp continuous_subtype_val, o.comp (geometricGroupEquiv₂ M).symm.surjective, Subgroup.ext fun u => (k _).trans (geometricGroupEquiv_mem_maxProPUnramifiedKernel_iff _)⟩
  have := X.dim
  rwa [← trdeg_add_eq (Qb p) M (A := X.Ω), trdeg_eq_zero (R := M), add_zero] at this
theorem f2_wt {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (ex : Z.IsExactOpenImage) (cf : Z.ExistsTowerActedOn ⊤) : ∃ l : Fin Y.g → Y.Q → ℂ_[p], LinearIndependent ℂ_[p] l ∧
    ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i) ∧ ∃ U : OpenSubgroup Z.E, ∀ e ∈ U, ∀ u, l i (Z.κ e u) = Z.pr e • l i u := by
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨n, x, sy⟩ := (weightCriterion_sy_holds p Y ⊤).1 isOpen_univ
  obtain ⟨hn, -, un, -⟩ := (weightCriterion_sy_holds p Y ⊤).2 n x sy
  have w := weightCriterion_cw_holds p Y Z ⊤ (lo_top_of_ex ex) cf
  obtain ⟨-, d, k⟩ := weightCriterion_dw_holds p Y Z ⊤ (lo_top_of_ex ex) ⊤ n x sy w.1 ⟨⊤, fun e he _ => w.2.2 e he⟩
  let S := {l : Y.Q → ℂ_[p] | NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ ∃ U : OpenSubgroup Z.E, ∀ e ∈ U, ∀ u, l (Z.κ e u) = Z.pr e • l u}
  have le : Z.W0 ⊤ ⊤ x 1 ≤ Submodule.span ℂ_[p] (LinearMap.funLeft ℂ_[p] ℂ_[p] x '' S) := Submodule.span_le.2 fun v m => by
    have m' : v ∈ Z.W0 ⊤ ⊤ x 1 := Submodule.subset_span m
    obtain ⟨ψ, c, z, a, rfl, -⟩ := m
    obtain rfl : ψ = 1 := funext fun u => (un ψ c 1 0 z ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (by
      rw [a]; funext i; simp)).1 trivial
    rw [Submodule.span_image]
    refine ⟨c, (?_ : Z.WeightHomSpan₂ ⊤ ⊤ 0 ≤ _) ((k c z).1 m'), rfl⟩
    refine Submodule.span_mono fun l ⟨l1, U, l2⟩ => ⟨l1, U, fun e m u => ?_⟩
    simpa using (l2 e trivial m u trivial).2
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] (LinearMap.funLeft ℂ_[p] ℂ_[p] x '' S)
  choose l l1 l2 using f1
  have g2 := Y.sf.1
  have b := (d.trans (Submodule.finrank_mono le))
  replace b := (show Y.g ≤ n by rw [hn, Subgroup.index_top]; omega).trans b
  refine ⟨l ∘ Fin.castLE b, (LinearIndependent.of_comp (LinearMap.funLeft ℂ_[p] ℂ_[p] x) ?_).comp _ (Fin.castLE_injective b), fun i => l1 _⟩
  rwa [show _ ∘ l = f from funext l2]
theorem f2_holds : F2 := by
  classical
  intro p _ X hp t B M g _ _ G rc hg
  have := isAlgebraic_of_gn G
  obtain ⟨Y, h, rfl, q⟩ := f2_grp hp hg G
  obtain ⟨Z, C, π, fC, ex, cf, -, h1, h2, h3⟩ := placeModelReduction_holds₂ p Y X M h q
  obtain ⟨l, li, hl⟩ := f2_wt ex cf
  obtain ⟨-, c, o, k⟩ := q
  let ψ : X.PointwiseFixingSubgroup M ≃* ProPGrothendieck.Ge M := (algEquivMulEquivFixing X M).symm.trans (geometricGroupEquiv₂ M)
  obtain ⟨r, hr⟩ : ∃ r : X.Au → Y.Q, ∀ s m, r s = h (ψ ⟨s, m⟩) := ⟨fun s => if m : s ∈ X.PointwiseFixingSubgroup M then h (ψ ⟨s, m⟩) else 1, fun s m => dif_pos m⟩
  choose σ hσ using o.comp ψ.surjective
  refine ⟨fun i s => l i (r s), .of_comp (LinearMap.funLeft ℂ_[p] ℂ_[p] σ) ?_, fun i => ?_⟩
  · convert li using 1
    funext i u
    exact congrArg (l i) ((hr _ (σ u).2).trans (hσ u))
  obtain ⟨⟨-, lc, -, lm⟩, U, hU⟩ := hl i
  have l1 : l i 1 = 0 := by simpa using (lm 1 trivial 1 trivial).2
  beta_reduce
  refine ⟨(homomorphismSpace_rc rc).2 ⟨fun s a s' a' => ?_, fun ε e => ?_, fun V v s a b => ?_⟩, ?_⟩
  · rw [hr s a, hr s' a', hr _ (mul_mem a a')]
    simpa [← map_mul] using (lm (h (ψ ⟨s, a⟩)) trivial (h (ψ ⟨s', a'⟩)) trivial).2
  · obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | ‖l i (h (geometricGroupEquiv₂ M γ))‖ < ε}).1 ((isOpen_lt (((continuousOn_univ.1 lc).comp (c.comp (continuous_geometricGroupEquiv M))).norm)
      continuous_const).mem_nhds (by simpa [l1] using e))
    refine gm_imp (gm_and_homomorphismSpace (homomorphismSpace_gm_of_rc rc) (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s => (Fx_le_Fx_of_subset Set.subset_union_left ·)⟩) fun s m => ?_
    rw [hr s m.1]
    exact (hT ((algEquivMulEquivFixing X M).symm ⟨s, m.1⟩) (mem_Fx_iff_forall_apply_eq.1 m.2)).le
  · have m := (rc.2.2.2.2.2.2 V v s a b).1
    have : ψ ⟨s, m⟩ ∈ h.ker := k ▸ Subgroup.mem_sInf.2 fun N hN => hN.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v.1) (by simp) _
      ((inertia_iff_decomposition v.1 _).2 fun z => (smul_valuationSubring_eq_iff₂.1 b z).symm)
    rw [hr s m, show h _ = 1 from this, l1]
  · obtain ⟨D, fD, hD⟩ := (h2 U).1 U.isOpen
    refine ⟨C ∪ D, fC.union fD, fun s hs => gm_imp (homomorphismSpace_gm_of_rc rc) fun γ m => ?_⟩
    let s' : X.PointwiseFixingSubgroup C := ⟨s, Fx_le_Fx_of_subset Set.subset_union_left hs⟩
    have e : ∀ x, (s * γ * s⁻¹) (s x) = s (γ x) := fun x => by rw [← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply]
    have m' : s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup M := mem_Fx_iff_forall_apply_eq.2 (s.surjective.forall.2 fun x hx => (e x).trans (congrArg s (mem_Fx_iff_forall_apply_eq.1 m x (((h1 s').2 x).1 hx))))
    show l i (r _) = _ • l i (r _)
    rw [hr _ m', hr _ m, h3 s' (ψ ⟨γ, m⟩) (ψ ⟨_, m'⟩) e, hU _ (hD s' (Fx_le_Fx_of_subset Set.subset_union_right hs)), (h1 s').1]
end ProPGrothendieck.HyperbolicCurves
