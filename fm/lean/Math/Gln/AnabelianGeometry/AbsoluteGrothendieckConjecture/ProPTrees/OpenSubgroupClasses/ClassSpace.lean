import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.InvariantBilinearForms

namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {k k' : ℕ} (c : Fin k → F) (W : Subgroup F) (y : Fin k' → W) (σ : Fin k' → Fin k)
  (τ : Fin k' → F)

def subgroupEdgeMap (h1 : ∀ j, Cyc (y j : F) ≤ Cyc (τ j * c (σ j) * (τ j)⁻¹)) : procyclicCosetSpace y → procyclicCosetSpace c :=
  fun e => ⟨σ e.1, Quotient.liftOn' e.2
    (fun w : W => (QuotientGroup.mk ((w : F) * τ e.1) : F ⧸ Cyc (c (σ e.1)))) (by
      intro w w' h
      rw [QuotientGroup.leftRel_apply] at h
      show (QuotientGroup.mk ((w : F) * τ e.1) : F ⧸ Cyc (c (σ e.1))) = QuotientGroup.mk ((w' : F) * τ e.1)
      rw [QuotientGroup.eq]
      have h2 : ((w⁻¹ * w' : W) : F) ∈ Cyc (y e.1 : F) := (mem_cyc_iff_coe_mem_cyc _ _).1 h
      have h3 := (mem_cyc_conj_iff_inv_conj_mem _ _ _).1 (h1 e.1 h2)
      have h4 : ((w : F) * τ e.1)⁻¹ * ((w' : F) * τ e.1) =
          (τ e.1)⁻¹ * ((w⁻¹ * w' : W) : F) * τ e.1 := by push_cast; group
      rw [h4]; exact h3)⟩

variable (h1 : ∀ j, Cyc (y j : F) ≤ Cyc (τ j * c (σ j) * (τ j)⁻¹))

theorem fun_mk (j : Fin k') (w : W) :
    subgroupEdgeMap c W y σ τ h1 ⟨j, QuotientGroup.mk w⟩ = ⟨σ j, QuotientGroup.mk ((w : F) * τ j)⟩ := rfl

theorem fun_e (j : Fin k') : subgroupEdgeMap c W y σ τ h1 (baseEdge y j) = ⟨σ j, QuotientGroup.mk (τ j)⟩ := by
  show (⟨σ j, QuotientGroup.mk (((1 : W) : F) * τ j)⟩ : procyclicCosetSpace c) = _
  simp

theorem subgroupEdgeMap_smul (w : W) (e : procyclicCosetSpace y) : subgroupEdgeMap c W y σ τ h1 (w • e) = (w : F) • subgroupEdgeMap c W y σ τ h1 e := by
  rcases e with ⟨j, q⟩
  induction q using QuotientGroup.induction_on with
  | H w' =>
    show subgroupEdgeMap c W y σ τ h1 ⟨j, QuotientGroup.mk (w * w')⟩ = (w : F) • (⟨σ j, QuotientGroup.mk ((w' : F) * τ j)⟩ : procyclicCosetSpace c)
    rw [fun_mk]
    show (⟨σ j, QuotientGroup.mk (((w * w' : W) : F) * τ j)⟩ : procyclicCosetSpace c) =
      ⟨σ j, QuotientGroup.mk ((w : F) * ((w' : F) * τ j))⟩
    push_cast; rw [mul_assoc]

theorem fun_cont : Continuous (subgroupEdgeMap c W y σ τ h1) := by
  apply continuous_sigma
  intro j
  dsimp only [subgroupEdgeMap]
  apply continuous_sigmaMk.comp
  exact (QuotientGroup.isQuotientMap_mk (Cyc (y j))).continuous_iff.2
    (QuotientGroup.continuous_mk.comp (continuous_subtype_val.mul continuous_const))

theorem fun_inj (h0 : ∀ j, Cyc (τ j * c (σ j) * (τ j)⁻¹) ⊓ W ≤ Cyc (y j : F))
    (hi : ∀ j j' (w : W), (⟨σ j, QuotientGroup.mk (τ j)⟩ : procyclicCosetSpace c) =
      ⟨σ j', QuotientGroup.mk ((w : F) * τ j')⟩ → j = j') :
    Function.Injective (subgroupEdgeMap c W y σ τ h1) := by
  rintro ⟨j, q⟩ ⟨j', q'⟩ h
  induction q using QuotientGroup.induction_on with
  | H w =>
  induction q' using QuotientGroup.induction_on with
  | H w' =>
  rw [fun_mk, fun_mk] at h
  have h2 : (⟨σ j, QuotientGroup.mk (τ j)⟩ : procyclicCosetSpace c) = ⟨σ j', QuotientGroup.mk (((w⁻¹ * w' : W) : F) * τ j')⟩ := by
    calc (⟨σ j, QuotientGroup.mk (τ j)⟩ : procyclicCosetSpace c)
        = ((w⁻¹ : W) : F) • (⟨σ j, QuotientGroup.mk ((w : F) * τ j)⟩ : procyclicCosetSpace c) := by
          rw [Sigma.smul_mk, MulAction.Quotient.smul_mk]; simp [← mul_assoc]
      _ = ((w⁻¹ : W) : F) • (⟨σ j', QuotientGroup.mk ((w' : F) * τ j')⟩ : procyclicCosetSpace c) := by rw [h]
      _ = _ := by rw [Sigma.smul_mk, MulAction.Quotient.smul_mk]; simp [← mul_assoc]
  obtain rfl := hi j j' _ h2
  rw [Sigma.mk.inj_iff] at h
  have h4 := eq_of_heq h.2
  rw [QuotientGroup.eq] at h4
  congr 1
  apply QuotientGroup.eq.2
  apply (mem_cyc_iff_coe_mem_cyc _ _).2
  apply h0
  refine ⟨?_, (w⁻¹ * w').2⟩
  show ((w⁻¹ * w' : W) : F) ∈ Cyc (τ j * c (σ j) * (τ j)⁻¹)
  rw [mem_cyc_conj_iff_inv_conj_mem]
  have h5 : (τ j)⁻¹ * ((w⁻¹ * w' : W) : F) * τ j = ((w : F) * τ j)⁻¹ * ((w' : F) * τ j) := by
    push_cast; group
  rw [h5]; exact h4

theorem fun_surj (hs : ∀ s (x : F), ∃ j, ∃ w : W, (⟨σ j, QuotientGroup.mk ((w : F) * τ j)⟩ : procyclicCosetSpace c) =
      ⟨s, QuotientGroup.mk x⟩) :
    Function.Surjective (subgroupEdgeMap c W y σ τ h1) := by
  rintro ⟨s, q⟩
  induction q using QuotientGroup.induction_on with
  | H x =>
  obtain ⟨j, w, h⟩ := hs s x
  exact ⟨⟨j, QuotientGroup.mk w⟩, h⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
