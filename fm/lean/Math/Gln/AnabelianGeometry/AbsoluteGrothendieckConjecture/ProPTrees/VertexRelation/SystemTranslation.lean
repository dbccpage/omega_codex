import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.SystemJumps
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V]
variable {W : Subgroup F} [W.Normal] {k k' : ℕ} {c : Fin k → F} {y : Fin k' → W}
  {η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c}

theorem symm_smul_fst_eq (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (w : W) (e : procyclicCosetSpace c) :
    (η.symm ((w : F) • e)).1 = (η.symm e).1 := by
  have h : η.symm ((w : F) • e) = w • η.symm e := by
    apply η.injective
    rw [hη, η.apply_symm_apply, η.apply_symm_apply]
  rw [h]
  rfl

theorem exists_smul_baseEdge_eq₂ (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (e : procyclicCosetSpace c) :
    ∃ w : W, (w : F) • η (baseEdge y (η.symm e).1) = e := by
  rcases hd : η.symm e with ⟨j, q⟩
  refine ⟨q.out, ?_⟩
  have h1 : q.out • baseEdge y j = ⟨j, q⟩ := by
    show (⟨j, q.out • ((1 : W) : W ⧸ Cyc (y j))⟩ : procyclicCosetSpace y) = ⟨j, q⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq']
  rw [← hη, h1, ← hd, η.apply_symm_apply]

theorem symm_apply_baseEdge_fst (j : Fin k') : (η.symm (η (baseEdge y j))).1 = j := by
  rw [η.symm_apply_apply]
  rfl

theorem exists_translate_edge_of_fst_eq (e e' : procyclicCosetSpace c) (h : e.1 = e'.1) : ∃ σ : F, σ • e = e' := by
  obtain ⟨s, q⟩ := e
  obtain ⟨s', q'⟩ := e'
  simp only at h
  subst h
  refine ⟨q'.out * q.out⁻¹, ?_⟩
  show (⟨s, (q'.out * q.out⁻¹) • q⟩ : procyclicCosetSpace c) = ⟨s, q'⟩
  congr 1
  calc (q'.out * q.out⁻¹) • q = (q'.out * q.out⁻¹) • ((q.out : F) : F ⧸ Cyc (c s)) := by
        rw [QuotientGroup.out_eq']
    _ = ((q'.out * q.out⁻¹ * q.out : F) : F ⧸ Cyc (c s)) := rfl
    _ = q' := by rw [inv_mul_cancel_right, QuotientGroup.out_eq']

theorem sys_move {H : V → F → ℤ_[p]} (hH : IsEquivariantVertexHomSystem p W H) (σ : F) :
    IsEquivariantVertexHomSystem p W (fun (v : V) (x : F) => H (σ • v) (σ * x * σ⁻¹)) := by
  have hmap : ∀ (v : V), ∀ x ∈ stabilizer F v ⊓ W, σ * x * σ⁻¹ ∈ stabilizer F (σ • v) ⊓ W := by
    intro v x hx
    refine ⟨show σ * x * σ⁻¹ ∈ stabilizer F (σ • v) from ?_, ‹W.Normal›.conj_mem _ hx.2 σ⟩
    have hx1 : x • v = v := hx.1
    rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, hx1]
  refine ⟨fun v => ⟨?_, fun x hx x' hx' => ?_⟩, fun u hu v x hx => ?_⟩
  · have hc : Continuous fun x : F => σ * x * σ⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
    exact (hH.1 (σ • v)).1.comp hc.continuousOn (fun x hx => hmap v x hx)
  · show H (σ • v) (σ * (x * x') * σ⁻¹) = H (σ • v) (σ * x * σ⁻¹) + H (σ • v) (σ * x' * σ⁻¹)
    rw [← (hH.1 (σ • v)).2 _ (hmap v x hx) _ (hmap v x' hx')]
    congr 1
    group
  · show H (σ • u • v) (σ * (u * x * u⁻¹) * σ⁻¹) = H (σ • v) (σ * x * σ⁻¹)
    have hu' : σ * u * σ⁻¹ ∈ W := ‹W.Normal›.conj_mem _ hu σ
    have e := hH.2 _ hu' (σ • v) _ (hmap v x hx)
    have e1 : (σ * u * σ⁻¹) • σ • v = σ • u • v := by
      rw [← mul_smul, ← mul_smul]; congr 1; group
    have e2 : σ * u * σ⁻¹ * (σ * x * σ⁻¹) * (σ * u * σ⁻¹)⁻¹ = σ * (u * x * u⁻¹) * σ⁻¹ := by group
    rw [e1, e2] at e
    exact e

theorem systemJump_translate {o t : procyclicCosetSpace c → V} (hT : isProfiniteTreeModP p c V o t) (H : V → F → ℤ_[p]) (σ : F) (e : procyclicCosetSpace c) :
    systemJump p W c o t (fun (v : V) (x : F) => H (σ • v) (σ * x * σ⁻¹)) e = systemJump p W c o t H (σ • e) := by
  unfold systemJump
  rw [canonicalEdgeGenerator_smul, hT.2.2.1, hT.2.2.2.1]

theorem J_W (hWo : IsOpen (W : Set F)) {o t : procyclicCosetSpace c → V} (hT : isProfiniteTreeModP p c V o t)
    {H : V → F → ℤ_[p]} (hH : IsEquivariantVertexHomSystem p W H) (w : W) (e : procyclicCosetSpace c) :
    systemJump p W c o t H ((w : F) • e) = systemJump p W c o t H e := by
  unfold systemJump
  rw [canonicalEdgeGenerator_smul, hT.2.2.1, hT.2.2.2.1]
  have ht : Cyc (canonicalEdgeGenerator W c e) ≤ stabilizer F (t e) ⊓ W := cyc_canonicalEdgeGenerator_le p hWo hT e true
  have ho : Cyc (canonicalEdgeGenerator W c e) ≤ stabilizer F (o e) ⊓ W := cyc_canonicalEdgeGenerator_le p hWo hT e false
  rw [hH.2 _ w.2 _ _ (ht (cyc_self _)), hH.2 _ w.2 _ _ (ho (cyc_self _))]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
