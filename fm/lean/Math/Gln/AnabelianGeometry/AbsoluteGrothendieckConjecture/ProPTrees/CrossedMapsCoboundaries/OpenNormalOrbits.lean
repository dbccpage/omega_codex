import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureMultiplication

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  (W : Subgroup F) {k' : ℕ} (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c)

theorem lvl_tree {V : Type} [TopologicalSpace V] [MulAction F V] (o t : procyclicCosetSpace c → V)
    (hT : isProfiniteTreeModP p c V o t) (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) :
    isProfiniteTreeModP p y V (o ∘ η) (t ∘ η) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hT
  refine ⟨h1.comp η.continuous, h2.comp η.continuous, fun w e => ?_, fun w e => ?_, fun v => ?_,
    fun f hf => ?_, fun h => ?_⟩
  · show o (η (w • e)) = (w : F) • o (η e)
    rw [hη, h3]
  · show t (η (w • e)) = (w : F) • t (η e)
    rw [hη, h4]
  · rcases h5 v with ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl ⟨η.symm e, by simp [he]⟩
    · exact Or.inr ⟨η.symm e, by simp [he]⟩
  · exact h6 f (fun e => by simpa using hf (η.symm e))
  · obtain ⟨f, hf⟩ := h7 (homeomorphPullback₂ p η.symm h)
    exact ⟨f, fun e => by simpa [homeomorphPullback_apply] using hf (η e)⟩

theorem isTreeCrossedMap_eq_measureTransport {V : Type} [TopologicalSpace V] [MulAction F V] (o t : procyclicCosetSpace c → V)
    (hT : isProfiniteTreeModP p c V o t) {v0 : V} {D : F → measureModP p (procyclicCosetSpace c)} (hD : IsTreeCrossedMap p c o t v0 D)
    {u : W → measureModP p (procyclicCosetSpace y)} (hu : IsTreeCrossedMap p y (o ∘ η) (t ∘ η) v0 u) (w : W) :
    u w = measureTransport p η (D w) := by
  ext f
  obtain ⟨A, hA⟩ := hT.2.2.2.2.2.2 (homeomorphPullback₂ p η.symm f)
  rw [measureTransport_apply, hD (w : F) _ A hA, hu w f A (fun e => by simpa [homeomorphPullback_apply] using hA (η e))]
  rfl

theorem symm_fst_eq_iff_mem_orbit (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (e : procyclicCosetSpace c) (j : Fin k') :
    (η.symm e).1 = j ↔ ∃ w ∈ W, e = w • η (baseEdge y j) := by
  constructor
  · intro h
    rcases hq : η.symm e with ⟨j0, r⟩
    rw [hq] at h
    dsimp only at h
    subst h
    induction r using QuotientGroup.induction_on with
    | H w =>
      refine ⟨w, w.2, ?_⟩
      have e1 : η.symm e = w • baseEdge y j0 := by
        rw [hq]
        show (⟨j0, QuotientGroup.mk w⟩ : procyclicCosetSpace y) = ⟨j0, QuotientGroup.mk (w * 1)⟩
        rw [mul_one]
      rw [← hη, ← e1, Homeomorph.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    rw [show w • η (baseEdge y j) = η ((⟨w, hw⟩ : W) • baseEdge y j) from (hη ⟨w, hw⟩ _).symm,
      Homeomorph.symm_apply_apply]
    rfl

theorem exists_smul_eq_of_edge_fst_eq (e e' : procyclicCosetSpace c) (h : e.1 = e'.1) : ∃ g : F, g • e = e' := by
  obtain ⟨i, q⟩ := e
  obtain ⟨i', q'⟩ := e'
  dsimp only at h
  subst h
  induction q using QuotientGroup.induction_on with
  | H x =>
    induction q' using QuotientGroup.induction_on with
    | H x' =>
      refine ⟨x' * x⁻¹, ?_⟩
      show (⟨i, QuotientGroup.mk (x' * x⁻¹ * x)⟩ : procyclicCosetSpace c) = ⟨i, QuotientGroup.mk x'⟩
      rw [inv_mul_cancel_right]

theorem exists_smul_symm_fst_eq_iff (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (hWn : W.Normal) (j j' : Fin k')
    (h : (η (baseEdge y j)).1 = (η (baseEdge y j')).1) :
    ∃ g : F, ∀ e, (η.symm (g • e)).1 = j' ↔ (η.symm e).1 = j := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_edge_fst_eq c _ _ h
  refine ⟨g, fun e => ?_⟩
  rw [symm_fst_eq_iff_mem_orbit c W y η hη (g • e) j', symm_fst_eq_iff_mem_orbit c W y η hη e j]
  constructor
  · rintro ⟨w, hw, he⟩
    refine ⟨g⁻¹ * w * g, by simpa using hWn.conj_mem w hw g⁻¹, ?_⟩
    rw [← hg] at he
    calc e = g⁻¹ • (g • e) := by rw [inv_smul_smul]
      _ = g⁻¹ • (w • g • η (baseEdge y j)) := by rw [he]
      _ = (g⁻¹ * w * g) • η (baseEdge y j) := by rw [smul_smul, smul_smul, mul_assoc]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨g * w * g⁻¹, hWn.conj_mem w hw g, ?_⟩
    rw [← hg, smul_smul, smul_smul, inv_mul_cancel_right]

theorem indicator_eq_sum_homeomorphPullback (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (s : Fin k) :
    edgeOrbitIndicator p c s = ∑ j ∈ Finset.univ.filter (fun j => (η (baseEdge y j)).1 = s),
      homeomorphPullback₂ p η.symm (edgeOrbitIndicator p y j) := by
  classical
  ext e
  rw [locallyConstant_zmod_sum_apply]
  have h1 : (η (baseEdge y (η.symm e).1)).1 = e.1 := by
    obtain ⟨w, _, hw⟩ := (symm_fst_eq_iff_mem_orbit c W y η hη e (η.symm e).1).1 rfl
    conv_rhs => rw [hw]
    rfl
  have h2 : ∀ j, homeomorphPullback₂ p η.symm (edgeOrbitIndicator p y j) e = if (η.symm e).1 = j then 1 else 0 := fun _ => rfl
  simp only [h2]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]
  rfl
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
