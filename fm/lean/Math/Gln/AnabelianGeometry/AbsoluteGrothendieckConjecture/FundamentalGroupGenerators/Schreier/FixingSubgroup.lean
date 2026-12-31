import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
noncomputable section

variable (K M L : Type) [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L] [Algebra M L]
  [IsScalarTower K M L]

def rs : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L) where
  toFun σ := σ.restrictScalars K
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem restrictScalars_aut_injective : Function.Injective (rs K M L) := AlgEquiv.restrictScalars_injective K

theorem restrictScalars_aut_apply (σ : L ≃ₐ[M] L) (z : L) : rs K M L σ z = σ z := rfl

theorem index_range_rs_eq_finrank [FiniteDimensional K L] [IsGalois K L] :
    (rs K M L).range.index = Module.finrank K M := by
  have : FiniteDimensional M L := FiniteDimensional.right K M L
  have : FiniteDimensional K M := FiniteDimensional.left K M L
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  have h1 := (rs K M L).range.index_mul_card
  rw [Nat.card_congr (MonoidHom.ofInjective (restrictScalars_aut_injective K M L)).toEquiv.symm,
    IsGalois.card_aut_eq_finrank M L, IsGalois.card_aut_eq_finrank K L,
    ← Module.finrank_mul_finrank K M L] at h1
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1

variable {K M L} in
def phi {Q : Type} [Group Q] (ψ : (L ≃ₐ[M] L) →* Q) : (rs K M L).range →* Q :=
  ψ.comp (MonoidHom.ofInjective (restrictScalars_aut_injective K M L)).symm.toMonoidHom

theorem phi_surj {Q : Type} [Group Q] (ψ : (L ≃ₐ[M] L) →* Q) (hψ : Function.Surjective ψ) :
    Function.Surjective (phi (K := K) ψ) :=
  hψ.comp (MonoidHom.ofInjective (restrictScalars_aut_injective K M L)).symm.surjective

theorem phi_eq {Q : Type} [Group Q] (ψ : (L ≃ₐ[M] L) →* Q) (v : (rs K M L).range) :
    ∃ σ : L ≃ₐ[M] L, rs K M L σ = v ∧ phi ψ v = ψ σ := by
  refine ⟨(MonoidHom.ofInjective (restrictScalars_aut_injective K M L)).symm v, ?_, rfl⟩
  rw [← MonoidHom.ofInjective_apply (restrictScalars_aut_injective K M L), MulEquiv.apply_symm_apply]

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
