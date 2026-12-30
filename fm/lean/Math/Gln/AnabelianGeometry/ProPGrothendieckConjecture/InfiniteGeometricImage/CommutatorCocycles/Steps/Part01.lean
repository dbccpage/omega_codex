import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.RelatorDerivativeStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.AffineGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Layers.DeepGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
open Filter Topology
theorem isCompact_topologicalClosure_addSubgroup_closure {p : ℕ} {W : Type} [NormedAddCommGroup W] [IsUltrametricDist W] [CompleteSpace W] (p0 : p ≠ 0) (hp : ∀ a : W, Tendsto (fun n => p ^ n • a) atTop (𝓝 0)) {K : Set W} (c : IsCompact K) :
    IsCompact ((AddSubgroup.closure K).topologicalClosure : Set W) := by
  refine (TotallyBounded.closure (Metric.totallyBounded_iff.2 fun ε e => ?_)).isCompact_of_isClosed isClosed_closure
  let B := (IsUltrametricDist.ball_openAddSubgroup W e).toAddSubgroup
  have := QuotientAddGroup.discreteTopology (IsUltrametricDist.ball_openAddSubgroup W e).isOpen
  have f := (c.image (QuotientAddGroup.continuous_mk (N := B))).finite_of_discrete
  have := f.to_subtype
  have : Finite (AddSubgroup.closure ((↑) '' K : Set (W ⧸ B))) := AddCommGroup.finite_of_fg_torsion _ fun ⟨x, m⟩ => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨n, q⟩ := ((hp x).eventually (Metric.ball_mem_nhds 0 e)).exists
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ n, by positivity, Subtype.ext ((QuotientAddGroup.eq_zero_iff (p ^ n • x)).2 q)⟩
  refine ⟨_, Set.finite_range fun q : AddSubgroup.closure ((↑) '' K : Set (W ⧸ B)) => q.1.out, fun x m => Set.mem_biUnion ⟨⟨x, ((QuotientAddGroup.mk' B).map_closure K).le ⟨x, m, rfl⟩⟩, rfl⟩ ?_⟩
  have : -(x : W ⧸ B).out + x ∈ Metric.ball 0 ε := QuotientAddGroup.eq.1 (x : W ⧸ B).out_eq
  simpa [dist_eq_norm, neg_add_eq_sub] using this
theorem fd_ex {F V J : Type} [Group F] [Group V] [Fintype J] (π : F →* V) (z : J → F) {g} (a b : Fin g → J) : ∃ δ : J → V →₀ ℤ, (∀ (N W : Type) [Ring N] [AddCommGroup W] [Module N W] (ρ : V →* N) (B : F → W),
    (∀ s t, B (s * t) = B s + ρ (π s) • B t) → B (rel (z ∘ a) (z ∘ b)) = ∑ j, ((δ j).sum fun u n => n • ρ u) • B (z j)) ∧ ∀ (R : Type) [CommRing R] (θ : V →* R) (w : J → R),
    ∑ j, ((δ j).sum fun u n => n • θ u) * w j = ∑ i, ((θ (π (z (a i))) - 1) * w (b i) - (θ (π (z (b i))) - 1) * w (a i)) := by
  induction g with
  | zero => exact ⟨0, fun N W _ _ _ ρ B h => by simpa [rel] using h 1 1, by simp⟩
  | succ g ih =>
    obtain ⟨δ, h1, h2⟩ := ih (a ∘ .succ) (b ∘ .succ)
    obtain ⟨x, hx⟩ : ∃ x, x = z (a 0) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ x, x = z (b 0) := ⟨_, rfl⟩
    obtain ⟨δ', e⟩ : ∃ δ' : J → V →₀ ℤ, ∀ (N W : Type) [Ring N] [AddCommGroup W] [Module N W] (ρ : V →* N) (w : J → W), ∑ j, ((δ' j).sum fun u n => n • ρ u) • w j =
        (1 - ρ (π (x * y * x⁻¹))) • w (a 0) + (ρ (π x) - ρ (π (x * y * x⁻¹ * y⁻¹))) • w (b 0) + ρ (π (x * y * x⁻¹ * y⁻¹)) • ∑ j, ((δ j).sum fun u n => n • ρ u) • w j :=
      ⟨fun j => (if a 0 = j then .single 1 1 - .single (π (x * y * x⁻¹)) 1 else 0) + (if b 0 = j then .single (π x) 1 - .single (π (x * y * x⁻¹ * y⁻¹)) 1 else 0) + (δ j).mapDomain (π (x * y * x⁻¹ * y⁻¹) * ·), fun N W _ _ _ ρ w => by
        generalize π (x * y * x⁻¹ * y⁻¹) = c
        simp only [← Finsupp.linearCombination_apply, map_add, apply_ite (Finsupp.linearCombination ℤ ρ), map_sub, map_zero, Finsupp.linearCombination_single, one_smul, map_one, add_smul, ite_smul, zero_smul, sum_add_distrib, sum_ite_eq,
          mem_univ, if_true, smul_sum, smul_smul, Finsupp.linearCombination_mapDomain]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, mul_sum, mul_smul_comm, Function.comp, map_mul]⟩
    refine ⟨δ', fun N W _ _ _ ρ B h => ?_, fun R _ θ w => ?_⟩
    · rw [e, ← h1 N W ρ B h, rel_succ₂, h, Function.comp, Function.comp, ← hx, ← hy]
      have q1 := h (x * y * x⁻¹ * y⁻¹) y
      have q2 := h (x * y * x⁻¹) x
      rw [inv_mul_cancel_right] at q1 q2
      rw [h x y] at q2
      congr 1
      simp only [sub_smul, one_smul]
      linear_combination (norm := abel) -q1 - q2
    · have := e R R θ w
      have c : ∀ s t : F, θ (π (s * t * s⁻¹)) = θ (π t) := fun s t => by simp only [map_mul]; rw [mul_right_comm, ← map_mul, ← map_mul]; simp
      simp only [smul_eq_mul, h2, map_mul π (x * y * x⁻¹), map_mul θ, c] at this
      rw [this, Fin.sum_univ_succ, ← map_mul, ← map_mul, mul_inv_cancel, ← hx, ← hy]; simp; ring
theorem fd_core {p h : ℕ} [hp : Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U] (pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p U) {x : Fin h ⊕ Fin h → U} (u : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) : ∃ δ, IsRelatorDerivative p x δ := by
  obtain ⟨δ, h1, h2⟩ := fd_ex (FreeGroup.lift x) FreeGroup.of Sum.inl Sum.inr
  refine ⟨δ, fun S _ ρ w r => ?_, fun R _ θ w => by simpa [SurfaceGroupOuterActions.mu] using h2 R θ w⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : U →* Module.End ℂ_[p] (S → ℂ_[p]), ∀ u a, φ u • a = ρ u *ᵥ a := ⟨⟨⟨fun u => (ρ u).mulVecLin, (congrArg _ r.2.1).trans mulVecLin_one⟩, fun u v => (congrArg _ (r.2.2 u v)).trans (mulVecLin_mul _ _)⟩, fun _ _ => rfl⟩
  have e : ∀ w : _ → S → ℂ_[p], ∑ j, ((δ j).sum fun u n => n • φ u) • w j = ∑ j, ((δ j).sum fun u n => n • ρ u) *ᵥ w j := fun w => by
    simp only [Finsupp.sum, sum_smul, sum_mulVec, smul_mulVec, smul_assoc, hφ]
  refine ⟨?_, fun q => ?_⟩
  · rintro ⟨b, q, rfl⟩
    have q' := (mem_matrixCocycles_iff.1 q).2
    simp only [← hφ] at q'
    have := h1 _ _ φ (b ∘ FreeGroup.lift x) fun s t => (congrArg b (map_mul _ s t)).trans (q' _ _)
    simp only [Function.comp_apply, ← ProSigmaSurfaceGroups.rel_comp_map, FreeGroup.lift_apply_of, e] at this ⊢
    rw [← this, ← cocycle_apply_one_eq_zero (ψ := φ) (by simp) q', ← u.2.1]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
  have cφ : Continuous fun z : U × (S → ℂ_[p]) => φ z.1 • z.2 := by simp only [hφ]; exact (r.1.comp continuous_fst).matrix_mulVec continuous_snd
  have t : ∀ a : S → ℂ_[p], Tendsto (fun n => p ^ n • a) atTop (𝓝 0) := fun a => by
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one)).smul_const a
  obtain ⟨A, cA, s1, s2⟩ : ∃ A : AddSubgroup (S → ℂ_[p]), IsCompact (A : Set (S → ℂ_[p])) ∧ (∀ y, ∀ a ∈ A, φ y • a ∈ A) ∧ ∀ j, w j ∈ A := by
    refine ⟨_, isCompact_topologicalClosure_addSubgroup_closure (K := ⋃ j, Set.range (φ · • w j)) hp.1.ne_zero t (isCompact_iUnion fun j => isCompact_range (cφ.comp (Continuous.prodMk_left (w j)))), fun y _ m => map_mem_closure (f := (φ y • ·)) (cφ.comp (Continuous.prodMk_right y)) m fun a m => ?_,
      fun j => subset_closure (AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨j, 1, by simp⟩))⟩
    induction m using AddSubgroup.closure_induction with
    | mem a m => obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.1 m; exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨j, y * v, by simp⟩)
    | zero => simp only [smul_zero]; exact zero_mem _
    | add _ _ _ _ a b => simp only [smul_add]; exact add_mem a b
    | neg _ _ a => simp only [smul_neg]; exact neg_mem a
  have := isCompact_iff_compactSpace.1 cA
  obtain ⟨b, q1, q2, q3⟩ := exists_continuous_cocycle_with_values₂ s1 cφ t pr u (fun j => ⟨w j, s2 j⟩) fun B k1 k2 => (h1 _ _ φ B k1).trans (by simpa only [k2, e] using q)
  exact ⟨b, mem_matrixCocycles_iff.2 ⟨q1, by simpa only [hφ] using q2⟩, q3⟩
theorem fd_holds : RelatorLayerExists := by
  intro p hp Y U o
  obtain ⟨h, x, χ, u⟩ := u_as' universalStatement_holds Y U o
  obtain ⟨_, _, pr, -⟩ := ub_of_uv (C.proP_surfaceGroup Y) u
  exact (fd_core pr u.2.1).elim fun δ f => ⟨⟨h, x, χ, δ, u, f⟩⟩
end ProPGrothendieck.SO.X
