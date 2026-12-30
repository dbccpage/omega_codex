import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.CanonicalEdgeGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.Defs
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem cyc_le_cyc_of_mem₂ {a b : F} (h : a ∈ Cyc b) : Cyc a ≤ Cyc b :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 h) (Subgroup.isClosed_topologicalClosure _)

theorem conj_mem_cyc_conj_of_mem₃ {a b : F} (x : F) (h : a ∈ Cyc b) : x * a * x⁻¹ ∈ Cyc (x * b * x⁻¹) := by
  let φ : F →* F := MulAut.conj x
  have hφ : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  have hle : Cyc b ≤ (Cyc (x * b * x⁻¹)).comap φ :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.zpowers_le (H := (Cyc (x * b * x⁻¹)).comap φ)).2 (cyc_self (x * b * x⁻¹)))
      ((Subgroup.isClosed_topologicalClosure _).preimage hφ)
  exact hle h

theorem coe_mem_cyc_coe (W : Subgroup F) (w : W) {x : W} (hx : x ∈ Cyc w) : (x : F) ∈ Cyc (w : F) := by
  have hle : Cyc w ≤ (Cyc (w : F)).comap W.subtype :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.zpowers_le (H := (Cyc (w : F)).comap W.subtype)).2 (cyc_self (w : F)))
      ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val)
  exact hle hx

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem cyc_eq_cyc_canonicalEdgeGenerator (hCW : ProcyclicInterSubgroup) {W : Subgroup F} [W.Normal] (hWo : IsOpen (W : Set F)) {k k' : ℕ}
    {c : Fin k → F} (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c)
    (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (j : Fin k') :
    Cyc (y j : F) = Cyc (canonicalEdgeGenerator W c (η (baseEdge y j))) := by
  set e := η (baseEdge y j) with he
  have hγW := canonicalEdgeGenerator_mem (W := W) e
  refine le_antisymm (cyc_le_cyc_of_mem₂ ?_) (cyc_le_cyc_of_mem₂ ?_)
  · obtain ⟨s, q⟩ := e
    have hfix : (y j : F) • (⟨s, q⟩ : procyclicCosetSpace c) = ⟨s, q⟩ := by
      rw [he, ← hη, smul_baseEdge_of_mem_cyc y j (y j) (cyc_self _)]
    have hq : (y j : F) • q = q :=
      eq_of_heq (Sigma.mk.inj_iff.1 (hfix : (⟨s, (y j : F) • q⟩ : procyclicCosetSpace c) = ⟨s, q⟩)).2
    have hx : ((q.out : F) : F ⧸ Cyc (c s)) = q := QuotientGroup.out_eq' q
    have h1 : (((y j : F) * q.out : F) : F ⧸ Cyc (c s)) = ((q.out : F) : F ⧸ Cyc (c s)) :=
      calc (((y j : F) * q.out : F) : F ⧸ Cyc (c s)) = (y j : F) • ((q.out : F) : F ⧸ Cyc (c s)) := rfl
        _ = (y j : F) • q := by rw [hx]
        _ = q := hq
        _ = _ := hx.symm
    have h2 : (q.out)⁻¹ * (y j : F) * q.out ∈ Cyc (c s) := by
      have := (Cyc (c s)).inv_mem (QuotientGroup.eq.1 h1)
      simpa [mul_assoc] using this
    have h3 : (q.out)⁻¹ * (y j : F) * q.out ∈ W :=
      by simpa using ‹W.Normal›.conj_mem _ (y j).2 (q.out)⁻¹
    have h4 : (q.out)⁻¹ * (y j : F) * q.out ∈ Cyc (c s ^ generatorOrderMod W c s) := by
      rw [generatorOrderMod, ← hCW F W hWo (c s)]; exact ⟨h2, h3⟩
    have h5 := conj_mem_cyc_conj_of_mem₃ (q.out) h4
    have e5 : q.out * ((q.out)⁻¹ * (y j : F) * q.out) * (q.out)⁻¹ = (y j : F) := by group
    rw [e5] at h5
    exact h5
  · let γw : W := ⟨canonicalEdgeGenerator W c e, hγW⟩
    have hfix : γw • baseEdge y j = baseEdge y j := by
      apply η.injective
      rw [hη]
      exact canonicalEdgeGenerator_smul_self e
    have hq : γw • ((1 : W) : W ⧸ Cyc (y j)) = ((1 : W) : W ⧸ Cyc (y j)) :=
      eq_of_heq (Sigma.mk.inj_iff.1 hfix).2
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hq
    have hmem : γw ∈ Cyc (y j) := by simpa using hq
    exact coe_mem_cyc_coe W (y j) hmem
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
