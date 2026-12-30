import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Degree.Devissage
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Degree.HomologyBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem deg_rad' (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J)
    (h₀ : IsCompactOpenSubgroupAt B.V J₀) (s : ℕ) : ∃ L : ℕ,
    ∀ (R : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] S (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s →
    ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₀ → W.ρ g = 1) →
    ∀ A₁ A, X.IsSupp S A₁ → X.IsSupp S A → B.Inv X A₁ → B.Inv X A → A₁ ⊆ A → OneKey S B A₁ A →
    ∀ (I₀ : Pos K) (k : ℕ), I₀ ∈ A \ A₁ → 0 < k → k < N → (∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k) →
    HBound (restrictToSubgroup (flatB X (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj W)) A₁ A k) (rad (EndAndLeviPositions.stp N K k))) L := by
  obtain ⟨b, hb⟩ := hDim_rad N K
  refine ⟨b + 2 + (N + 1), ?_⟩
  intro R _ _ _ S δ hδ _ W _ _ A₁ A s₁ sA j₁ jA le₁ one I₀ k hI k0 kN fam
  have hV : IsSmoothRep ((compactInductionFunctor R B.V J).obj W) := isSmoothRep_ind _ _
  exact homologyBound_psi_of_devissage X B le hδ hV s₁ sA j₁ jA le₁ one hI k0 kN fam (b + 2)
    fun 𝔣 Z₀ ad => deg_phi X B le hδ hV s₁ sA j₁ jA le₁ one hI k0 kN fam (hb _) ad

end ArtinAllFieldsProofs.StrataBlockAnnihilation
