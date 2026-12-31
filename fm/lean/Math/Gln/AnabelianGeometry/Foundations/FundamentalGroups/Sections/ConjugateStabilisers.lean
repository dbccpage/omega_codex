import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.HyperbolicCurves
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ConjugateStabilizersMarking

open B HR

theorem stab_conj {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (W W' : towerPlace k L A l S) (τ : towerGaloisGroup₂ k L A l S)
    (h : ∀ a, a ∈ W'.1 ↔ τ.symm a ∈ W.1) : twStab W' = MulAut.conj τ • twStab W := by
  ext σ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv]
  show (∀ a, σ a ∈ W'.1 ↔ a ∈ W'.1) ↔ ∀ a, τ.symm (σ (τ a)) ∈ W.1 ↔ a ∈ W.1
  constructor
  · intro hσ a
    rw [← h, hσ, h, AlgEquiv.symm_apply_apply]
  · intro hσ a
    rw [h, h]
    have := hσ (τ.symm a)
    rwa [AlgEquiv.apply_symm_apply] at this

theorem map_conj {G H : Type} [Group G] [Group H] (f : G ≃* H) (τ : G) (K : Subgroup G) :
    (MulAut.conj τ • K).map f.toMonoidHom = MulAut.conj (f τ) • K.map f.toMonoidHom := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map_equiv, ← map_inv, ← map_inv,
    MulAut.smul_def, MulAut.smul_def, MulAut.conj_apply, MulAut.conj_apply]
  simp [map_mul, map_inv]

theorem markG_trans_of_keepsCuspInertia {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l n : ℕ}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E}
    {c : Fin n → F} {S : Fin n → HPlace k L} {S' : Fin n → HPlace k' L'} (hb : twBase k L A l)
    (al0 : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) (hc : IsInertiaMarking F c l S al0)
    (al' : towerGaloisGroup₂ k' L' A' l (Set.range S') ≃ₜ* towerGaloisGroup₂ k L A l (Set.range S)) (hM : SecGH.KeepsCuspInertia l S' S al') :
    IsInertiaMarking F c l S' (al'.trans al0) := by
  intro i
  obtain ⟨W1, h1, W2, h2, hmap⟩ := hM i
  obtain ⟨W, hW, f, hf⟩ := hc i
  obtain ⟨V, hV, hWV⟩ := hW
  obtain ⟨V2, hV2, hWV2⟩ := h2
  rw [Set.mem_singleton_iff] at hV hV2
  subst hV hV2
  obtain ⟨τ, hτ⟩ := towerTransitiveOnPlaces_holds k L A l (Set.range S) hb W W2 (hWV.trans hWV2.symm)
  refine ⟨W1, h1, al0 τ * f, ?_⟩
  have e1 : (twStab W1).map (al'.trans al0).toMulEquiv.toMonoidHom =
      ((twStab W1).map al'.toMulEquiv.toMonoidHom).map al0.toMulEquiv.toMonoidHom := by
    rw [Subgroup.map_map]; rfl
  rw [e1, hmap, stab_conj W W2 τ hτ, map_conj, hf, map_mul, mul_smul]
  rfl

end ConjugateStabilizersMarking
end G
end PadicSections
