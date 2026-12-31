import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionTransport

open B FrattiniFrame CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂ StabilizerTransport

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem unramifiedTower_mono_of_subset (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) :
    twT k L A l S₀ ≤ twT k L A l S₁ := by
  apply iSup_le
  intro E
  exact (le_iSup (fun E : {E : IntermediateField L A // Idx k L A l S₁ E} => E.1)
    ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, fun W h1 h2 h3 => E.2.2.2.2 W h1 h2
      fun ⟨V, hV, e⟩ => h3 ⟨V, h hV, e⟩⟩ : _ ≤ twT k L A l S₁)

theorem res_spec (l : ℕ) {S₀ S₁ : Set (HPlace k L)}
    (h : ∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, ∀ si, IsRes l si (f si)) :
    ∀ si : towerGaloisGroup₂ k L A l S₁, IsRes l si (res (A := A) l S₀ S₁ si) := by
  unfold res
  rw [dif_pos h]
  exact h.choose_spec

theorem res_neg (l : ℕ) {S₀ S₁ : Set (HPlace k L)}
    (h : ¬ ∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, ∀ si, IsRes l si (f si)) :
    res (A := A) l S₀ S₁ = 1 := by
  unfold res
  rw [dif_neg h]
end

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
  {thK : k ≃+* k'} {thL : L ≃+* L'} {th : A ≃+* A'}

theorem tT_symm_val (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') (y : twT k' L' A' l S') :
    (((tT hk hL l hS).symm y : twT k L A l S) : A) = th.symm (y : A') := by
  have h1 := tT_val hk hL l hS ((tT hk hL l hS).symm y)
  rw [RingEquiv.apply_symm_apply] at h1
  rw [h1, RingEquiv.symm_apply_apply]

theorem resEx_of (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S₀ S₁ : Set (HPlace k L)}
    {S₀' S₁' : Set (HPlace k' L')} (h0 : PlaceSetsCorrespond thL S₀ S₀') (h1 : PlaceSetsCorrespond thL S₁ S₁') :
    (∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, ∀ si, IsRes l si (f si)) →
    ∃ f : towerGaloisGroup₂ k' L' A' l S₁' →* towerGaloisGroup₂ k' L' A' l S₀', ∀ si, IsRes l si (f si) := by
  rintro ⟨f, hf⟩
  refine ⟨(deC hk hL l h0).toMonoidHom.comp (f.comp (deC hk hL l h1).symm.toMonoidHom),
    fun si' y y' hy => ?_⟩
  have hs : si' = deC hk hL l h1 ((deC hk hL l h1).symm si') := by simp
  have e0 : y = tT hk hL l h0 ((tT hk hL l h0).symm y) := by simp
  change ((deC hk hL l h0 (f ((deC hk hL l h1).symm si')) y : _) : A') = _
  rw [e0, coe_towerConjugation_apply]
  conv_rhs => rw [hs]
  rw [coe_towerConjugation_of_eq hk hL l h1 _ ((tT hk hL l h1).symm y') y' (by
    rw [tT_symm_val, RingEquiv.apply_symm_apply])]
  congr 1
  apply hf
  rw [tT_symm_val, tT_symm_val, hy]

theorem res_match (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S₀ S₁ : Set (HPlace k L)}
    {S₀' S₁' : Set (HPlace k' L')} (h0 : PlaceSetsCorrespond thL S₀ S₀') (h1 : PlaceSetsCorrespond thL S₁ S₁')
    (hm : S₀ ⊆ S₁) (hm' : S₀' ⊆ S₁')
    (hex : ∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, ∀ si, IsRes l si (f si))
    (σ : towerGaloisGroup₂ k L A l S₁) (y : twT k L A l S₀) (y' : twT k' L' A' l S₀')
    (hy : (y' : A') = th (y : A)) :
    ((res l S₀' S₁' (deC hk hL l h1 σ) y' : twT k' L' A' l S₀') : A') =
      th ((res l S₀ S₁ σ y : twT k L A l S₀) : A) := by
  rw [res_spec l (resEx_of hk hL l h0 h1 hex) (deC hk hL l h1 σ) y'
      ⟨(y' : A'), unramifiedTower_mono_of_subset l hm' y'.2⟩ rfl,
    res_spec l hex σ y ⟨(y : A), unramifiedTower_mono_of_subset l hm y.2⟩ rfl]
  exact coe_towerConjugation_of_eq hk hL l h1 σ _ _ hy

end RestrictionTransport
end G
end PadicSections
