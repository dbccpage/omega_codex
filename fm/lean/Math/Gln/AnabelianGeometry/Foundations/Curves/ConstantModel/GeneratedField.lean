import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.Reduction

noncomputable section

open Classical

namespace PadicSections.G.ConstantModelFreeness

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def F1 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) (L : Subfield k) (J : Finset C.F) :
    Subfield C.F :=
  Subfield.closure ((iF C L : Set C.F) ∪ (J : Set C.F))

def Free : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ L : Subfield k, SL p L → ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
    ∀ (n : ℕ) (x : Fin n → C.F), (∀ i, x i ∈ F1 C L J) →
    (∀ c : Fin n → k, (∀ i, c i ∈ L) → ∑ i, c i • x i = 0 → ∀ i, c i = 0) → LinearIndependent Ω x

def Loc : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ L : Subfield k, SL p L → ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
    ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 k k Ω) V → ∀ h ∈ C.FunctionSubfieldOver (k0 k k Ω), h ∈ V.1 →
      ∃ (n : ℕ) (c : Fin n → k) (f : Fin n → C.F), (∀ i, f i ∈ F1 C L J ∧ f i ∈ V.1) ∧
        h = ∑ i, c i • f i

def KodairaSpencerVanishing : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ L : Subfield k, SL p L → ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
    IsFormOver₂ C L (F1 C L J) →
    ∀ (Δ : CoordinateDerivation₂ C) (D : Ω → Ω), DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L (F1 C L J) D 0

theorem partA_of (hF : Free) (hL : Loc) (hK : KodairaSpencerVanishing) : PadicSections.G.ConstantModelReduction.PartA := by
  intro p k Ω _ _ _ hp hU C hC L hSL hM
  have hJ : ∃ J : Finset C.F,
      Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) ∧
      ∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y] := by
    by_contra h
    push_neg at h
    exact hM fun J hJ => h J hJ
  obtain ⟨J, hJg, hJd⟩ := hJ
  have hk0 : ∀ c : k, algebraMap k C.F c ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k Ω C.F]
    exact Subfield.subset_closure (Or.inr ⟨algebraMap k Ω c, ⟨c, rfl⟩, rfl⟩)
  have hJFL : ∀ x ∈ J, x ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun x hx => by
    rw [← hJg]
    exact Subfield.subset_closure (Or.inr hx)
  have hF1le : F1 C L J ≤ C.FunctionSubfieldOver (k0 k k Ω) := by
    apply Subfield.closure_le.2
    rintro z (⟨c, -, rfl⟩ | hz)
    · exact hk0 c
    · exact hJFL z hz
  have hFm : IsFormOver₂ C L (F1 C L J) := by
    refine ⟨fun z hz => Subfield.subset_closure (Or.inl hz), ?_, ?_, ?_⟩
    · apply le_antisymm
      · apply Subfield.closure_le.2
        rintro z (⟨a, ⟨c, rfl⟩, rfl⟩ | hz)
        · exact Subfield.subset_closure (Or.inr ⟨_, ⟨c, rfl⟩, rfl⟩)
        · exact hF1le hz
      · rw [← hJg]
        apply Subfield.closure_mono
        rintro z (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (Subfield.subset_closure (Or.inr hz))
    · exact hF p k Ω hp hU C hC L hSL J hJg hJd
    · exact hL p k Ω hp hU C hC L hSL J hJg hJd
  exact ⟨F1 C L J, hFm, hK p k Ω hp hU C hC L hSL J hJg hJd hFm⟩

end PadicSections.G.ConstantModelFreeness
