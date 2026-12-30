import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace CrossRatioDeckLifts

open B CrossRatioConstants

variable {k' : Type} [Field k'] {l n : ℕ}

def deckOfRingAut {a : Fin n → Option k'} (ρ : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (h1 : ρ (HR.tM l a) = HR.tM l a)
    (h2 : ∀ c, ρ (HR.cM l a c) = HR.cM l a c) : HR.MarkedLineGaloisGroup l a :=
  AlgEquiv.ofRingEquiv (f := ρ) (fun r => fixes_algebraMap_ratFunc (ρ : HR.MarkedLineTower l a →+* HR.MarkedLineTower l a) h1 h2 r)

theorem deckOfRingAut_apply {a : Fin n → Option k'} (ρ : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (h1 : ρ (HR.tM l a) = HR.tM l a)
    (h2 : ∀ c, ρ (HR.cM l a c) = HR.cM l a c) (x : HR.MarkedLineTower l a) : deckOfRingAut ρ h1 h2 x = ρ x := rfl

theorem symm_t {a : Fin n → Option k'} (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (hf : HR.FixesLineCoordinate l a gh) :
    gh.symm (HR.tM l a) = HR.tM l a := by
  rw [RingEquiv.symm_apply_eq]; exact hf.symm

theorem symm_c {a : Fin n → Option k'} (gs : k' ≃+* k') (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a)
    (hc : ∀ c, gh (HR.cM l a c) = HR.cM l a (gs c)) (c : k') :
    gh.symm (HR.cM l a c) = HR.cM l a (gs.symm c) := by
  rw [RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply]

theorem exists_tower_automorphism_lift {a a' : Fin n → Option k'} {F : Type} [Group F] [TopologicalSpace F]
    (al : HR.MarkedLineGaloisGroup l a ≃ₜ* F) (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* F) (gs : k' ≃+* k')
    (gh1 gh2 : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (hf1 : HR.FixesLineCoordinate l a gh1)
    (hc1 : ∀ c, gh1 (HR.cM l a c) = HR.cM l a (gs c))
    (hf2 : HR.FixesLineCoordinate l a gh2) (hc2 : ∀ c, gh2 (HR.cM l a c) = HR.cM l a (gs c))
    (gh1' gh2' : HR.MarkedLineTower l a' ≃+* HR.MarkedLineTower l a') (hf2' : HR.FixesLineCoordinate l a' gh2')
    (hc2' : ∀ c, gh2' (HR.cM l a' c) = HR.cM l a' (gs c))
    (hj2 : ∀ σ σ', twIsConj gh2 σ σ' → twIsConj gh2' (al'.symm (al σ)) (al'.symm (al σ')))
    (hu1 : ∀ gh'' : HR.MarkedLineTower l a' ≃+* HR.MarkedLineTower l a', HR.FixesLineCoordinate l a' gh'' →
        (∀ c, gh'' (HR.cM l a' c) = HR.cM l a' (gs c)) →
        (∀ σ σ', twIsConj gh1 σ σ' → twIsConj gh'' (al'.symm (al σ)) (al'.symm (al σ'))) → gh'' = gh1') :
    ∃ de : HR.MarkedLineGaloisGroup l a, (∀ x, de (gh2 x) = gh1 x) ∧ ∀ x, (al'.symm (al de)) (gh2' x) = gh1' x := by
  have hs2 := symm_t gh2 hf2
  have hsc2 := symm_c gs gh2 hc2
  let de : HR.MarkedLineGaloisGroup l a := deckOfRingAut (gh2.symm.trans gh1)
    (by show gh1 (gh2.symm _) = _; rw [hs2]; exact hf1)
    (fun c => by show gh1 (gh2.symm _) = _; rw [hsc2, hc1, RingEquiv.apply_symm_apply])
  have hde : ∀ x, de (gh2 x) = gh1 x := fun x => by
    show gh1 (gh2.symm (gh2 x)) = _; rw [RingEquiv.symm_apply_apply]
  have hdes : ∀ x, de.symm x = gh2 (gh1.symm x) := by
    intro x; rw [AlgEquiv.symm_apply_eq, hde, RingEquiv.apply_symm_apply]
  refine ⟨de, hde, ?_⟩
  let D : HR.MarkedLineGaloisGroup l a' := al'.symm (al de)
  let h : HR.MarkedLineTower l a' ≃+* HR.MarkedLineTower l a' := gh2'.trans D.toRingEquiv
  have hh : h = gh1' := by
    apply hu1
    · show D (gh2' _) = _; rw [hf2']; exact D.commutes RatFunc.X
    · intro c; show D (gh2' _) = _; rw [hc2']; exact D.commutes _
    · intro σ σ' hσ
      let τ : HR.MarkedLineGaloisGroup l a := deckOfRingAut (gh2.symm.trans (σ.toRingEquiv.trans gh2))
        (by
          show gh2 (σ (gh2.symm _)) = _
          rw [hs2, show σ (HR.tM l a) = HR.tM l a from σ.commutes RatFunc.X, hf2])
        (fun c => by
          show gh2 (σ (gh2.symm _)) = _
          rw [hsc2, show σ (HR.cM l a (gs.symm c)) = HR.cM l a (gs.symm c) from σ.commutes _, hc2,
            RingEquiv.apply_symm_apply])
      have hτ : twIsConj gh2 σ τ := fun x => rfl
      have hj := hj2 σ τ hτ
      have he : σ' = de * τ * de⁻¹ := by
        apply AlgEquiv.ext
        intro x
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, hdes]
        show _ = gh1 (gh2.symm (gh2 (σ (gh2.symm (gh2 (gh1.symm x))))))
        rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
        exact hσ x
      have hbe : al'.symm (al σ') = D * al'.symm (al τ) * D⁻¹ := by
        rw [he, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
      intro x
      rw [hbe, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, hj]
      rfl
  intro x
  rw [← hh]
  rfl

end CrossRatioDeckLifts
end G
end PadicSections
