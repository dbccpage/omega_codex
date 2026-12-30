import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerMonotonicity
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections.G.Kal

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S₀ S₁ : Set (HPlace k L)}

def towerInclusion₂ (h : S₀ ⊆ S₁) : twT k L A l S₀ →+* twT k L A l S₁ :=
  (IntermediateField.inclusion (UnramifiedOutsideMonotone.unramifiedTower_mono k L A l h)).toRingHom

theorem coe_towerInclusion (h : S₀ ⊆ S₁) (x : twT k L A l S₀) : ((towerInclusion₂ h x : twT k L A l S₁) : A) = (x : A) :=
  IntermediateField.coe_inclusion _ x

theorem towerInclusion_algebraMap (h : S₀ ⊆ S₁) (a : L) :
    towerInclusion₂ (A := A) (l := l) h (algebraMap L _ a) = algebraMap L _ a :=
  (IntermediateField.inclusion (UnramifiedOutsideMonotone.unramifiedTower_mono k L A l h)).commutes a

theorem comap_towerInclusion_comap_algebraMap (h : S₀ ⊆ S₁) (W : towerPlace k L A l S₁) (y : HPlace k L) (hl : CurveTraceFormula.lies W y) :
    (W.1.comap (towerInclusion₂ h)).comap (algebraMap L (twT k L A l S₀)) = y.1 := by
  rw [← hl]
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap, towerInclusion_algebraMap]

theorem comap_towerInclusion_ne_top (h : S₀ ⊆ S₁) (W : towerPlace k L A l S₁) (y : HPlace k L) (hl : CurveTraceFormula.lies W y) :
    W.1.comap (towerInclusion₂ h) ≠ ⊤ := by
  intro ht
  apply y.2.2
  rw [← comap_towerInclusion_comap_algebraMap h W y hl, ht]
  ext x
  simp

theorem const_mem_comap_towerInclusion (h : S₀ ⊆ S₁) (W : towerPlace k L A l S₁) (c : k) :
    algebraMap L (twT k L A l S₀) (algebraMap k L c) ∈ W.1.comap (towerInclusion₂ h) := by
  rw [ValuationSubring.mem_comap, towerInclusion_algebraMap]; exact W.2.2 c

def towerPlaceBelow₂ (h : S₀ ⊆ S₁) (W : towerPlace k L A l S₁) (y : HPlace k L) (hl : CurveTraceFormula.lies W y) :
    towerPlace k L A l S₀ :=
  ⟨W.1.comap (towerInclusion₂ h), comap_towerInclusion_ne_top h W y hl, const_mem_comap_towerInclusion h W⟩

theorem mem_towerPlaceBelow_iff (h : S₀ ⊆ S₁) (W : towerPlace k L A l S₁) (y : HPlace k L) (hl : CurveTraceFormula.lies W y)
    (a : twT k L A l S₀) : a ∈ (towerPlaceBelow₂ h W y hl).1 ↔ towerInclusion₂ h a ∈ W.1 :=
  ValuationSubring.mem_comap

theorem exists_lies_and_keeps_below (h : S₀ ⊆ S₁) (ph : twT k L A l S₁ ≃+* twT k L A l S₁)
    (ph' : twT k L A l S₀ ≃+* twT k L A l S₀)
    (hag : ∀ x : twT k L A l S₀, ∃ y : twT k L A l S₁, (y : A) = (x : A) ∧ ((ph y : _) : A) = ((ph' x : _) : A))
    (W : towerPlace k L A l S₁) (y : HPlace k L) (hl : CurveTraceFormula.lies W y) (hkp : CurveTraceFormula.keeps ph 1 W) :
    ∃ W' : towerPlace k L A l S₀, CurveTraceFormula.lies W' y ∧ CurveTraceFormula.keeps ph' 1 W' := by
  refine ⟨towerPlaceBelow₂ h W y hl, comap_towerInclusion_comap_algebraMap h W y hl, fun x => ?_⟩
  obtain ⟨z, hz1, hz2⟩ := hag x
  have e1 : towerInclusion₂ h x = z := Subtype.ext (by rw [coe_towerInclusion]; exact hz1.symm)
  have e2 : towerInclusion₂ h (ph' x) = ph z := Subtype.ext (by rw [coe_towerInclusion]; exact hz2.symm)
  rw [mem_towerPlaceBelow_iff, mem_towerPlaceBelow_iff, AlgEquiv.one_apply, e1, e2]
  have := hkp z
  rwa [AlgEquiv.one_apply] at this

end PadicSections.G.Kal
