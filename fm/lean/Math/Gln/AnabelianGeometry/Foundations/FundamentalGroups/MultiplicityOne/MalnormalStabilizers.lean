import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsTraceFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main

noncomputable section
namespace PadicSections
namespace G
namespace CuspGroupMalnormal
open B MultiplicityOne₂

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def mv (σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap (σ.symm : twT k L A l S →+* twT k L A l S), by
    refine ⟨fun h => W.2.1 ?_, fun c => ?_⟩
    · ext a
      simp only [ValuationSubring.mem_top, iff_true]
      have : σ a ∈ W.1.comap (σ.symm : twT k L A l S →+* twT k L A l S) := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this
    · rw [ValuationSubring.mem_comap]
      have := W.2.2 c
      simpa [AlgEquiv.commutes] using this⟩

theorem mem_mv (σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (b : twT k L A l S) :
    b ∈ (mv σ W).1 ↔ σ.symm b ∈ W.1 := by
  simp [mv, ValuationSubring.mem_comap]

theorem conj_mem_mv {σ x : towerGaloisGroup₂ k L A l S} {W : towerPlace k L A l S} (hx : x ∈ twStab W) :
    σ * x * σ⁻¹ ∈ twStab (mv σ W) := by
  intro b
  rw [mem_mv, mem_mv]
  have h := hx (σ.symm b)
  simp only [AlgEquiv.mul_apply] at *
  have e2 : (σ⁻¹ : towerGaloisGroup₂ k L A l S) = σ.symm := rfl
  rw [e2, AlgEquiv.symm_apply_apply]
  exact h

theorem lies_mv {σ : towerGaloisGroup₂ k L A l S} {W : towerPlace k L A l S} {y : HPlace k L} (h : CurveTraceFormula.lies W y) :
    CurveTraceFormula.lies (mv σ W) y := by
  unfold CurveTraceFormula.lies at *
  rw [← h]
  ext a
  simp only [ValuationSubring.mem_comap]
  rw [mem_mv]
  simp [AlgEquiv.commutes]

theorem malnormal (hT : twTowHyp k L A l S) {y : HPlace k L} (hy : y ∈ S) (W : towerPlace k L A l S)
    (hW : CurveTraceFormula.lies W y) :
    ∀ σ, ∀ x ∈ twStab W, x ≠ 1 → σ * x * σ⁻¹ ∈ twStab W → σ ∈ twStab W := by
  intro σ x hx hx1 hc
  have hsep := (twSep_final k L A l S hT).2
  have hov : twOverSet k L S _ W.1 := ⟨y, hy, hW⟩
  have hov' : twOverSet k L S _ (mv σ W).1 := ⟨y, hy, lies_mv hW⟩
  have heq : W = mv σ W := by
    by_contra hne
    have hb := hsep W (mv σ W) hov hov' hne
    have hm : σ * x * σ⁻¹ ∈ twStab W ⊓ twStab (mv σ W) := ⟨hc, conj_mem_mv hx⟩
    rw [hb, Subgroup.mem_bot] at hm
    apply hx1
    have := congrArg (fun g => σ⁻¹ * g * σ) hm
    simpa [mul_assoc] using this
  intro a
  have h1 : σ a ∈ W.1 ↔ σ a ∈ (mv σ W).1 := by rw [← heq]
  rw [h1, mem_mv]
  simp

end CuspGroupMalnormal
end G
end PadicSections
