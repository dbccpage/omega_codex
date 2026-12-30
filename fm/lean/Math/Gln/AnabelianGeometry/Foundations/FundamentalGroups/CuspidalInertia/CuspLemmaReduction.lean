import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.InertiaImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CuspStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusPower.PowerFixesPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspInjective

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
  {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}

theorem twIsConj_symm_map (ph : twT k L A l S ≃+* twT k L A l S)
    (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S') (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (hcj : ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g')) :
    ∀ g g', twIsConj ps g g' → twIsConj ph (al.symm g) (al.symm g') := by
  intro g g' hg
  obtain ⟨h, hh⟩ := ptCuspE_conj ph h3 (al.symm g)
  have e1 := hcj _ _ hh
  rw [al.apply_symm_apply] at e1
  have e2 := ptCuspE_conj_unique ps g _ _ e1 hg
  rw [← e2, al.symm_apply_apply]
  exact hh

theorem map_mem_inertiaGroupsOver (hFC : FrobeniusOnCanonicalGenerator) (hSep : InertiaGroupsSeparated) (hCor : FrobeniusEigenMemInertia) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (hT : twTowHyp k L A l S) (hT' : twTowHyp k' L' A' l S')
    (hF : twFrob Q ph) (hF' : twFrob Q ps)
    (hcj : ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g'))
    (hcj' : ∀ g g', twIsConj ps g g' → twIsConj ph (al.symm g) (al.symm g'))
    (I : Subgroup (towerGaloisGroup₂ k L A l S)) (hI : I ∈ towerInertiaGroupsOverSet l S) :
    I.map al.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S' := by
  obtain ⟨W, hW, rfl⟩ := hI
  obtain ⟨W', hW', hle⟩ := exists_map_twStab_le_twStab canonical_inertia_generators hFC hSep towerTransitiveOnPlaces_holds frobenius_pow_fixes_place hCor Q ph ps
    al hT (twBase_of_twTowHyp₂ hT') hT'.2.1 hF hF' hcj W hW
  obtain ⟨W'', hW'', hle'⟩ := exists_map_twStab_le_twStab canonical_inertia_generators hFC hSep towerTransitiveOnPlaces_holds frobenius_pow_fixes_place hCor Q ps ph
    al.symm hT' (twBase_of_twTowHyp₂ hT) hT.2.1 hF' hF hcj' W' hW'
  have hU := ptCuspD_uniq (hSep k L A l S hT).1 (hSep k L A l S hT).2
  have hWW : W = W'' := by
    apply hU W W'' hW hW''
    intro τ hτ
    have h1 : al τ ∈ twStab W' := hle ⟨τ, hτ, rfl⟩
    have h2 : al.symm (al τ) ∈ twStab W'' := hle' ⟨al τ, h1, rfl⟩
    rwa [al.symm_apply_apply] at h2
  subst hWW
  refine ⟨W', hW', le_antisymm hle ?_⟩
  intro τ' hτ'
  have h2 : al.symm τ' ∈ twStab W := hle' ⟨τ', hτ', rfl⟩
  exact ⟨al.symm τ', h2, al.apply_symm_apply τ'⟩

theorem cusp_lemma_of_corollary (hFC : FrobeniusOnCanonicalGenerator) (hSep : InertiaGroupsSeparated) (hCor : FrobeniusEigenMemInertia) :
    MatchPreservesCuspInertia := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l S S' Q ph ps al hM
  obtain ⟨hk, hk', hL, hL', hA, hAlg, hA', hAlg', hl0, hl0', hlp, hS, hS', hC, hC', hF, hF',
    hcj⟩ := hM
  have hT : twTowHyp k L A l S := ⟨hk, hC, hL, hA, hAlg, hlp, hl0, hS⟩
  have hT' : twTowHyp k' L' A' l S' := ⟨hk', hC', hL', hA', hAlg', hlp, hl0', hS'⟩
  have hcj' := twIsConj_symm_map ph ps al hF.2.2.1 hcj
  intro I
  constructor
  · exact map_mem_inertiaGroupsOver hFC hSep hCor Q ph ps al hT hT' hF hF' hcj hcj' I
  · intro hI
    have h := map_mem_inertiaGroupsOver hFC hSep hCor Q ps ph al.symm hT' hT hF' hF hcj' hcj _ hI
    have e : (I.map al.toMulEquiv.toMonoidHom).map al.symm.toMulEquiv.toMonoidHom = I := by
      ext τ
      constructor
      · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
        show al.symm (al σ) ∈ I
        rwa [al.symm_apply_apply]
      · intro hτ
        exact ⟨al τ, ⟨τ, hτ, rfl⟩, al.symm_apply_apply τ⟩
    rwa [e] at h

end G
end PadicSections

end
