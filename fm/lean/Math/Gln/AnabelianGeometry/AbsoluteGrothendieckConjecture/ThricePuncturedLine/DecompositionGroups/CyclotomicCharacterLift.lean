import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (chi EmbeddingDecompositionGroup IsEmbeddingOverBase)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem padicCyclotomicChar_eq_chi {ι : Kb ℚ →+* Qb l} {σ : AbsGaloisGroup₂ ℚ} {τ : padicAbsGaloisGroup l} (h : ∀ z : Kb ℚ, ι (σ z) = τ (ι z)) :
    padicCyclotomicChar τ = chi l ℚ σ := by
  have : NeZero (l : ℚ) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  have hr : ∀ i : ℕ, HasEnoughRootsOfUnity (Kb ℚ) (l ^ i) := fun i =>
    AlgebraicClosure.hasEnoughRootsOfUnity_pow ℚ l i
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.1
  intro n
  have : NeZero (l ^ n) := ⟨(pow_pos (Fact.out : l.Prime).pos n).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb ℚ) (l ^ n)
  have hζ' : IsPrimitiveRoot (ι ζ) (l ^ n) := hζ.map_of_injective ι.injective
  have h1 : σ ζ = ζ ^ (PadicInt.toZModPow n (chi l ℚ σ : ℤ_[l])).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (AbsGaloisGroup₂ ℚ) (Kb ℚ) σ) ζ hζ.pow_eq_one
  have h2 := padicCyclotomicChar_bar n (ι ζ) hζ'.pow_eq_one τ
  rw [← h, h1, map_pow] at h2
  exact ZMod.val_injective _ (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2.symm)

theorem exists_padic_lift_of_mem_Dcp (ι : Kb ℚ →+* Qb l) {σ : AbsGaloisGroup₂ ℚ} (hσ : σ ∈ EmbeddingDecompositionGroup ℚ_[l] ι) :
    ∃ τ : padicAbsGaloisGroup l, ∀ z : Kb ℚ, ι (σ z) = τ (ι z) := by
  let Ω : Type := AlgebraicClosure (RatFunc ℚ_[l])
  let j : Qb l →ₐ[ℚ_[l]] Ω := IsAlgClosed.lift
  have hj : IsEmbeddingOverBase ℚ_[l] (k := ℚ_[l]) (j : Kb ℚ_[l] →+* Ω) := fun c => j.commutes c
  have hι : IsEmbeddingOverBase ℚ_[l] ((j : Qb l →+* Ω).comp ι) := fun c => by simp only [eq_ratCast, map_ratCast]
  have hσ' : σ ∈ EmbeddingDecompositionGroup ℚ_[l] ((j : Qb l →+* Ω).comp ι) := fun z c hz =>
    hσ z c ((j : Qb l →+* Ω).injective (hz.trans (j.commutes c).symm))
  obtain ⟨γ, hγ⟩ := AbsoluteGrothendieck.GenusZeroProLGluing.decompositionGroup_eq_closure_group_image ℚ ℚ_[l] Ω _ hι σ hσ'
  refine ⟨AbsoluteGrothendieck.GenusZeroProLGluing.dn_res hj γ, fun z => (j : Qb l →+* Ω).injective ?_⟩
  exact (hγ z).trans (AbsoluteGrothendieck.GenusZeroProLGluing.dn_res_spec hj γ (ι z)).symm

end
end AbsoluteGrothendieck.ThricePuncturedLine
