import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.FrobeniusTranslate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.CuspClassInvariance

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusKeepsCuspClass

open B HR
open scoped Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l n : ℕ}

theorem incl {E : Type} [Group E] [TopologicalSpace E] {F : Subgroup E}
    {S : Fin n → HPlace k L} (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F)
    (ψ : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S))
    (hinv : ∀ x : L, ∃ y : L, ψ.symm (algebraMap L _ x) = algebraMap L _ y)
    (e : E) (hR : MarkingIntertwinesConj F l S ψ al e) (W W₂ : towerPlace k L A l (Set.range S))
    (hW₂ : ∀ x, x ∈ W₂.1 ↔ ψ.symm x ∈ W.1) (Z : Subgroup F) (fi y : F)
    (h1 : (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj fi • Z)
    (h2 : (twStab W₂).map al.toMulEquiv.toMonoidHom = MulAut.conj y • Z) :
    ∀ z ∈ Z, ∃ z' ∈ Z, e * ((fi * z * fi⁻¹ : F) : E) * e⁻¹ = ((y * z' * y⁻¹ : F) : E) := by
  intro z hz
  have hm : fi * z * fi⁻¹ ∈ (twStab W).map al.toMulEquiv.toMonoidHom := by
    rw [h1, Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨z, hz, rfl⟩
  obtain ⟨σ, hσ, hσe⟩ := hm
  set σ' := deckConj₂ ψ hinv σ with hσ'
  have hst : σ' ∈ twStab W₂ := by
    intro x
    rw [hW₂, hW₂]
    have : ψ.symm (σ' x) = σ (ψ.symm x) := by
      show ψ.symm (ψ (σ (ψ.symm x))) = _
      rw [RingEquiv.symm_apply_apply]
    rw [this]
    exact hσ _
  have hr := hR σ σ' (deckConj₂_conj ψ hinv σ)
  have hm2 : al σ' ∈ MulAut.conj y • Z := by rw [← h2]; exact ⟨σ', hst, rfl⟩
  rw [Subgroup.mem_smul_pointwise_iff_exists] at hm2
  obtain ⟨z', hz', hz'e⟩ := hm2
  refine ⟨z', hz', ?_⟩
  have hσe' : (al σ : E) = ((fi * z * fi⁻¹ : F) : E) := by
    rw [← hσe]; rfl
  rw [← hσe', ← hr, ← hz'e]
  rfl


theorem keep (hB : twBase k L A l) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E}
    (hN : F.Normal) (c : Fin n → F) (S : Fin n → HPlace k L)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) (hM : IsInertiaMarking F c l S al)
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) (Q : ℕ) (hF : twFrob Q ph)
    (hK : KeepsS l S ph) (e : E) (hR : MarkingIntertwinesConj F l S ph al e) (i : Fin n) :
    ∃ f : F,
      (fun z : F => e * (z : E) * e⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set F) =
      (fun z : F => (f : E) * z * (f : E)⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set F) := by
  obtain ⟨-, hL, hLi, hc, -, -⟩ := hF
  obtain ⟨W, hW, fi, hWi⟩ := hM i
  have hne : W.1.comap ph.toRingHom ≠ ⊤ := fun h => W.2.1 (by
    rw [eq_top_iff]
    intro y _
    have : ph.symm y ∈ W.1.comap ph.toRingHom := by rw [h]; trivial
    rw [ValuationSubring.mem_comap] at this
    simpa using this)
  have hk : ∀ x : k, algebraMap L (twT k L A l (Set.range S)) (algebraMap k L x) ∈
      W.1.comap ph.toRingHom := fun x => by
    rw [ValuationSubring.mem_comap]
    show ph _ ∈ W.1
    rw [hc]
    exact pow_mem (W.2.2 x) Q
  set W₂ : towerPlace k L A l (Set.range S) := ⟨W.1.comap ph.toRingHom, hne, hk⟩ with hW₂d
  have hW₂o : twOverSet k L {S i} _ W₂.1 := (hK i W.1).1 hW
  have hb : W₂.1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
    obtain ⟨V, hV, hVe⟩ := hW
    obtain ⟨V₂, hV₂, hV₂e⟩ := hW₂o
    rw [Set.mem_singleton_iff] at hV hV₂
    rw [hVe, hV₂e, hV, hV₂]
  obtain ⟨y, hy⟩ := exists_map_twStab_eq_conj_smul hB al _ hWi hb
  have hR' : MarkingIntertwinesConj F l S ph.symm al e⁻¹ := by
    intro σ σ' h
    have h2 : twIsConj ph σ' σ := by
      intro x
      have := h (ph.symm x)
      rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply] at this
      rw [this, RingEquiv.apply_symm_apply]
    rw [hR σ' σ h2]
    group
  have hinvB : ∀ x : L, ∃ y : L, ph.symm.symm (algebraMap L _ x) = algebraMap L _ y := by
    intro x
    obtain ⟨y, hy⟩ := hL x
    exact ⟨y, by rw [RingEquiv.symm_symm]; exact hy⟩
  have inc1 := incl al ph.symm hinvB e⁻¹ hR' W W₂
    (fun x => by rw [RingEquiv.symm_symm]; exact Iff.rfl) _ fi y hWi hy
  have inc2 := incl al ph hLi e hR W₂ W
    (fun x => by
      show x ∈ W.1 ↔ ph (ph.symm x) ∈ W.1
      rw [RingEquiv.apply_symm_apply]) _ y fi hy hWi
  have hf0 : e⁻¹ * e ∈ F := by rw [inv_mul_cancel]; exact F.one_mem
  exact exists_image_conj_eq_image_conj hN _ e e fi y hf0 inc1 inc2

end FrobeniusKeepsCuspClass
end G
end PadicSections
