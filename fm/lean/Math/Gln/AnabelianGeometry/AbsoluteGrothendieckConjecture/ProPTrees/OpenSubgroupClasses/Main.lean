import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.ClassSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.OpenNormalStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open scoped Pointwise
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  (W : Subgroup F)

abbrev ClassDoubleCosets := Σ s, F ⧸ (W ⊔ Cyc (c s))

theorem classDoubleCosets_eq_of_edge_eq [hWn : W.Normal] (i i' : ClassDoubleCosets c W) (w : W)
    (h : (⟨i.1, QuotientGroup.mk i.2.out⟩ : procyclicCosetSpace c) = ⟨i'.1, QuotientGroup.mk ((w : F) * i'.2.out)⟩) :
    i = i' := by
  rcases i with ⟨s, q⟩
  rcases i' with ⟨s', q'⟩
  rw [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  have h2 := eq_of_heq h
  rw [QuotientGroup.eq] at h2
  congr 1
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  apply QuotientGroup.eq.2
  have h3 : q.out⁻¹ * q'.out = (q.out⁻¹ * ((w : F) * q'.out)) * (q'.out⁻¹ * (w : F)⁻¹ * q'.out⁻¹⁻¹) := by
    group
  rw [h3]
  exact mul_mem (le_sup_right (a := W) h2) (le_sup_left (b := Cyc (c s))
    (hWn.conj_mem _ (inv_mem w.2) q'.out⁻¹))

theorem exists_mul_out_edge_eq [hWn : W.Normal] (s : Fin k) (x : F) : ∃ w : W,
    (⟨s, QuotientGroup.mk ((w : F) * (QuotientGroup.mk x : F ⧸ (W ⊔ Cyc (c s))).out)⟩ : procyclicCosetSpace c) =
      ⟨s, QuotientGroup.mk x⟩ := by
  set q := (QuotientGroup.mk x : F ⧸ (W ⊔ Cyc (c s))).out with hq
  have h1 : q⁻¹ * x ∈ W ⊔ Cyc (c s) := by
    rw [← QuotientGroup.eq, hq, QuotientGroup.out_eq']
  have h2 : ((W ⊔ Cyc (c s) : Subgroup F) : Set F) = (W : Set F) * (Cyc (c s) : Set F) :=
    Subgroup.normal_mul W (Cyc (c s))
  rw [← SetLike.mem_coe, h2] at h1
  obtain ⟨n, hn, z, hz, hnz⟩ := h1
  refine ⟨⟨q * n * q⁻¹, hWn.conj_mem n hn q⟩, ?_⟩
  congr 1
  apply QuotientGroup.eq.2
  show ((q * n * q⁻¹) * q)⁻¹ * x ∈ Cyc (c s)
  have h3 : ((q * n * q⁻¹) * q)⁻¹ * x = n⁻¹ * (q⁻¹ * x) := by group
  rw [h3, ← hnz, inv_mul_cancel_left]
  exact hz
end

theorem classSpaceOverOpenNormal_holds : ClassSpaceOverOpenNormal p := by
  intro F _ _ _ _ _ _ g a b k c hP hS hM W hWn hWo
  have hfin : ∀ s, Finite (F ⧸ (W ⊔ Cyc (c s))) := fun s =>
    (W ⊔ Cyc (c s)).quotient_finite_of_isOpen (Subgroup.isOpen_mono le_sup_left hWo)
  let e := Finite.equivFin (ClassDoubleCosets c W)
  let σ : Fin (Nat.card (ClassDoubleCosets c W)) → Fin k := fun j => (e.symm j).1
  let τ : Fin (Nat.card (ClassDoubleCosets c W)) → F := fun j => (e.symm j).2.out
  have hy := fun j => exists_maxCyc_eq_cyc_conj_inf p hP hS (hM (σ j)) W hWo (τ j)
  choose y hyM hyC using hy
  have h1 : ∀ j, Cyc (y j : F) ≤ Cyc (τ j * c (σ j) * (τ j)⁻¹) := fun j =>
    (hyC j).le.trans inf_le_left
  have h0 : ∀ j, Cyc (τ j * c (σ j) * (τ j)⁻¹) ⊓ W ≤ Cyc (y j : F) := fun j => (hyC j).ge
  have hi : ∀ j j' (w : W), (⟨σ j, QuotientGroup.mk (τ j)⟩ : procyclicCosetSpace c) =
      ⟨σ j', QuotientGroup.mk ((w : F) * τ j')⟩ → j = j' := fun j j' w h =>
    e.symm.injective (classDoubleCosets_eq_of_edge_eq c W _ _ w h)
  have hs : ∀ s (x : F), ∃ j, ∃ w : W, (⟨σ j, QuotientGroup.mk ((w : F) * τ j)⟩ : procyclicCosetSpace c) =
      ⟨s, QuotientGroup.mk x⟩ := by
    intro s x
    obtain ⟨w, hw⟩ := exists_mul_out_edge_eq c W s x
    refine ⟨e ⟨s, QuotientGroup.mk x⟩, w, ?_⟩
    have he : e.symm (e ⟨s, QuotientGroup.mk x⟩) = ⟨s, QuotientGroup.mk x⟩ := e.symm_apply_apply _
    simp only [σ, τ]
    rw [he]
    exact hw
  have : CompactSpace W := isCompact_iff_compactSpace.1 (W.isClosed_of_isOpen hWo).isCompact
  have := AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms.bi_t2E c
  let η0 := Equiv.ofBijective _ ⟨fun_inj c W y σ τ h1 h0 hi, fun_surj c W y σ τ h1 hs⟩
  refine ⟨_, y, (fun_cont c W y σ τ h1).homeoOfEquivCompactToT2 (f := η0), ?_, ?_⟩
  · intro w e'
    exact subgroupEdgeMap_smul c W y σ τ h1 w e'
  · intro j
    refine ⟨hyM j, ?_⟩
    show IsLift W (c (subgroupEdgeMap c W y σ τ h1 (baseEdge y j)).1) (y j)
    rw [fun_e]
    exact ⟨τ j, hyC j⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
