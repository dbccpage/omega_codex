import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.UniversalDomain

noncomputable section

open Classical

namespace PadicSections.G.ExtensionGenericPoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UniversalDomainBaseChange

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {K' : IntermediateField K Ω}

theorem aut_iff (L : IntermediateField K' Ω) (P : (Ω ≃ₐ[K] Ω) → Prop) :
    (∀ τ : Ω ≃ₐ[K'] Ω, (∀ c ∈ L, τ c = c) → P (rsK K' τ)) ↔
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L.restrictScalars K, σ c = c) → P σ := by
  constructor
  · intro h σ hσ
    have h' : ∀ c ∈ K', σ c = c := fun c hc => hσ c (le_res L hc)
    have := h (lf σ h') (fun c hc => hσ c hc)
    rwa [restrictScalarsAut_lift σ h'] at this
  · intro h τ hτ
    exact h (rsK K' τ) (fun c hc => hτ c hc)

theorem mem_sup (L : IntermediateField K' Ω) (F : IntermediateField K Ω) (a : Ω) :
    a ∈ L ⊔ IntermediateField.adjoin K' (F : Set Ω) ↔ a ∈ L.restrictScalars K ⊔ F := by
  rw [← res_sup L F]; exact Iff.rfl

theorem regular_baseChange_iff_restrictScalars (T : ThetaVarietyData K Ω) (L : IntermediateField K' Ω) (d g : T.M → Ω) :
    (Bcd T K').IsRationalPeriodicFunction L d g ↔ T.IsRationalPeriodicFunction (L.restrictScalars K) d g := by
  unfold ThetaVarietyData.IsRationalPeriodicFunction
  have key := fun X : T.M => aut_iff L (fun σ : Ω ≃ₐ[K] Ω => g (σ • X) = σ (g X))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun X hX => ?_, h2⟩
    obtain ⟨a, b, c⟩ := h1 X hX
    exact ⟨(mem_sup L (T.fl X) _).mp a, b, (key X).mp c⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun X hX => ?_, h2⟩
    obtain ⟨a, b, c⟩ := h1 X hX
    exact ⟨(mem_sup L (T.fl X) _).mpr a, b, (key X).mpr c⟩

theorem sec_eq (T : ThetaVarietyData K Ω) (L : IntermediateField K' Ω) (n : ℕ) (A : T.M) :
    (Bcd T K').Sec L n A = T.Sec (L.restrictScalars K) n A := by
  ext f
  simp only [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
  constructor
  · intro h B hB hs
    exact (regular_baseChange_iff_restrictScalars T L _ _).mp (h B (fun i => (fixed_baseChange_iff T L _).mpr (hB i)) hs)
  · intro h B hB hs
    exact (regular_baseChange_iff_restrictScalars T L _ _).mpr (h B (fun i => (fixed_baseChange_iff T L _).mp (hB i)) hs)

theorem sections_baseChange_eq (T : ThetaVarietyData K Ω) (L : IntermediateField K' Ω) (A : T.M) :
    (Bcd T K').LevelOneThetaSections L A = T.LevelOneThetaSections (L.restrictScalars K) A := by
  ext f
  simp only [ThetaVarietyData.LevelOneThetaSections, Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    exact (Set.ext_iff.mp (sec_eq T L 2 (A + (show T.M from B))) _).mp (h B ((fixed_baseChange_iff T L B).mpr hB))
  · intro h B hB
    exact (Set.ext_iff.mp (sec_eq T L 2 (A + (show T.M from B))) _).mpr (h B ((fixed_baseChange_iff T L B).mp hB))

theorem adj_eq (L : IntermediateField K' Ω) (S : Set Ω) :
    IntermediateField.adjoin L ((IntermediateField.adjoin K' S : IntermediateField K' Ω) : Set Ω) =
      IntermediateField.adjoin L S := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have : IntermediateField.adjoin K' S ≤ (IntermediateField.adjoin L S).restrictScalars K' := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin L S
    exact this hx
  · exact IntermediateField.adjoin.mono _ _ _ (IntermediateField.subset_adjoin K' S)

theorem gen_iff (T : ThetaVarietyData K Ω) (L : IntermediateField K' Ω) (h : ℕ) (X : T.M) :
    (Bcd T K').Gen h L X ↔ T.Gen h (L.restrictScalars K) X := by
  unfold ThetaVarietyData.Gen
  show Algebra.trdeg L (IntermediateField.adjoin L
      ((IntermediateField.adjoin K' (T.fl X : Set Ω) : IntermediateField K' Ω) : Set Ω)) = h ↔ _
  rw [adj_eq]
  exact Iff.rfl

end PadicSections.G.ExtensionGenericPoints
