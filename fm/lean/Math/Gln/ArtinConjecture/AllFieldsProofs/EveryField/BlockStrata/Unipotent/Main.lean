import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.HochschildSerre.NormalSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicLinearAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicElement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Shapiro
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem unip_key (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J)
    (h₀ : IsCompactOpenSubgroupAt B.V J₀) (s : ℕ) : ∃ n > 0, ∃ e : ℕ,
    ∀ (R : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] S (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s →
    ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₀ → W.ρ g = 1) →
    ∀ A₁ A, X.IsSupp S A₁ → X.IsSupp S A → B.Inv X A₁ → B.Inv X A → A₁ ⊆ A → OneKey S B A₁ A →
    ∀ (I₀ : Pos K) (k : ℕ), I₀ ∈ A \ A₁ → 0 < k → k < N → (∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k) →
    ∀ u : Kˣ, IsSUnit (S \ B.V) (princ u) →
    Kills (flatB X (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj W)) A₁ A k)
      (((∏ j, (δ j (part {v ∈ S | j.1 ∈ I₀ v ∧ ¬ B.Has v j} (princ u)) : R)) ^ n - 1) ^ e) := by
  obtain ⟨n, hn, e₁, U⟩ := unip_rad' X B le hJ h₀ s
  obtain ⟨L, Dg⟩ := deg_rad' X B le hJ h₀ s
  refine ⟨n, hn, e₁ * (L + 1), ?_⟩
  intro R _ _ _ S δ hδ hs W hp ht A₁ A s₁ sA j₁ jA le₁ one I₀ k hI k0 kN fk u hu
  obtain ⟨z, hz⟩ := exists_z (K := K) (N := N) k (u ^ n)
  have hV : IsSmoothRep ((compactInductionFunctor R B.V J).obj W) := isSmoothRep_ind _ _
  obtain ⟨v, -, -⟩ := shapiro_key X hδ B le _ hV s₁ sA j₁ jA le₁ one hI k0 kN fk
  obtain ⟨f₁, f₂⟩ := blockScalarElement_mulVec (N := N) k (u ^ n) _ hz
  have hk := kills_of_normal v (rad (EndAndLeviPositions.stp N K k)) (rad_normal _) z (comm_rad _ _ z f₁ f₂) _ e₁ L
    (U R S δ hδ hs W hp ht A₁ A s₁ sA j₁ jA le₁ one I₀ k hI k0 kN fk u hu z hz)
    (Dg R S δ hδ hs W hp ht A₁ A s₁ sA j₁ jA le₁ one I₀ k hI k0 kN fk)
  refine hk.of_dvd ⟨(-1) ^ (e₁ * (L + 1)), ?_⟩
  rw [← mul_pow]
  congr 1
  simp only [chi]
  ring

end ArtinAllFieldsProofs.StrataBlockAnnihilation
