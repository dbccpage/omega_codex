import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerProperties

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} {S : Set (HPlace k L)}

def towerPlaceComapRingEquiv (ψ : twT k L A l S ≃+* twT k L A l S) (W : towerPlace k L A l S)
    (hk : ∀ c : k, ψ (algebraMap L _ (algebraMap k L c)) ∈ W.1) : towerPlace k L A l S :=
  ⟨W.1.comap ψ.toRingHom, fun h => W.2.1 (by
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have : ψ.symm x ∈ W.1.comap ψ.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this
    simpa using this), fun c => by
    rw [ValuationSubring.mem_comap]; exact hk c⟩

theorem mem_towerPlaceComapRingEquiv_iff (ψ : twT k L A l S ≃+* twT k L A l S) (W : towerPlace k L A l S) hk (a : twT k L A l S) :
    a ∈ (towerPlaceComapRingEquiv ψ W hk).1 ↔ ψ a ∈ W.1 := ValuationSubring.mem_comap

theorem mem_stabilizer_towerPlaceComapRingEquiv_iff (ψ : twT k L A l S ≃+* twT k L A l S) (W : towerPlace k L A l S) hk
    (σ σ' : towerGaloisGroup₂ k L A l S) (hc : ∀ x, σ' x = ψ (σ (ψ.symm x))) :
    σ ∈ twStab (towerPlaceComapRingEquiv ψ W hk) ↔ σ' ∈ twStab W := by
  have h1 : ∀ a, ψ (σ a) = σ' (ψ a) := fun a => by rw [hc]; simp
  constructor
  · intro h b
    have := h (ψ.symm b)
    rw [mem_towerPlaceComapRingEquiv_iff, mem_towerPlaceComapRingEquiv_iff, h1] at this
    simpa using this
  · intro h a
    rw [mem_towerPlaceComapRingEquiv_iff, mem_towerPlaceComapRingEquiv_iff, h1]
    exact h (ψ a)

theorem keeps_of_conj_keeps_stabilizer (hT : twTowHyp k L A l S) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (hF : twFrob Q ph) (hα : ∀ σ, ∃ σ', twIsConj ph σ σ') (W : towerPlace k L A l S) (hW : twOverSet k L S _ W.1)
    (hst : ∀ σ σ', twIsConj ph σ σ' → (σ ∈ twStab W ↔ σ' ∈ twStab W)) :
    CurveTraceFormula.keeps ph 1 W := by
  have hk : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) ∈ W.1 := fun c => by
    rw [hF.2.2.2.1 c]; exact pow_mem (W.2.2 c) _
  set W' := towerPlaceComapRingEquiv ph W hk with hW'def
  have hW' : twOverSet k L S _ W'.1 := (hF.2.2.2.2.2 W.1).1 hW
  have hstab : twStab W' = twStab W := by
    ext σ
    obtain ⟨σ', hσ'⟩ := hα σ
    rw [hW'def, mem_stabilizer_towerPlaceComapRingEquiv_iff ph W hk σ σ' hσ']
    exact (hst σ σ' hσ').symm
  have hsep := twSep_final k L A l S hT
  have heq : W' = W := by
    by_contra hne
    apply hsep.1 W hW
    have := hsep.2 W' W hW' hW hne
    rwa [hstab, inf_idem] at this
  intro a
  rw [AlgEquiv.one_apply, ← mem_towerPlaceComapRingEquiv_iff ph W hk, ← hW'def, heq]

def towerPlaceComapGal (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  towerPlaceComapRingEquiv τ.toRingEquiv W (fun c => by
    show τ (algebraMap L _ (algebraMap k L c)) ∈ W.1
    rw [τ.commutes]; exact W.2.2 c)

theorem mem_stabilizer_towerPlaceComapGal_iff (τ σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    σ ∈ twStab (towerPlaceComapGal τ W) ↔ τ * σ * τ⁻¹ ∈ twStab W :=
  mem_stabilizer_towerPlaceComapRingEquiv_iff _ W _ σ _ (fun x => by simp [AlgEquiv.mul_apply])

theorem lies_towerPlaceComapGal (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (y : HPlace k L) (h : CurveTraceFormula.lies W y) :
    CurveTraceFormula.lies (towerPlaceComapGal τ W) y := by
  unfold CurveTraceFormula.lies at h ⊢
  rw [← h]
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  unfold towerPlaceComapGal
  rw [mem_towerPlaceComapRingEquiv_iff]
  show τ (algebraMap L _ x) ∈ W.1 ↔ _
  rw [τ.commutes]

end PadicSections.G.Kal
