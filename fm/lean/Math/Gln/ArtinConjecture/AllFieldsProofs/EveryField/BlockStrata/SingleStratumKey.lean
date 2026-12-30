import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.SingleStratumStatementsKey
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

theorem kills_key {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (B : Blk N M K)
    (le : B.V ⊆ wild p K) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (h₀ : IsCompactOpenSubgroupAt B.V J₀) (s : ℕ) : ∃ n > 0, ∃ e : ℕ,
    ∀ (R : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] S (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s →
    ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₀ → W.ρ g = 1) →
    ∀ A₁ A, X.IsSupp S A₁ → X.IsSupp S A → B.Inv X A₁ → B.Inv X A → A₁ ⊆ A → OneKey S B A₁ A → ∀ r : R,
    (∀ I ∈ A \ A₁, IsFamily N I → ∃ u : Kˣ, IsSUnit (S \ B.V) (princ u) ∧
      (∏ i, (δ i (part {v ∈ S | i.1 ∈ I v ∧ ¬ B.Has v i} (princ u)) : R)) ^ n - 1 ∣ r) →
    Kills (X.rel (coef S (cong p K N) (indSub (parRel X S δ B) ((compactInductionFunctor R B.V J).obj W))) A₁ A) (r ^ e) := by
  obtain ⟨n, hn, e, U⟩ := unip_key X B le hJ h₀ s
  refine ⟨n, hn, e, ?_⟩
  intro R _ _ _ S δ hδ hs W hp ht A₁ A s₁ sA j₁ jA le₁ one r hr
  by_cases hf : ∃ I ∈ A \ A₁, IsFamily N I
  · obtain ⟨I₀, hI, k, k0, kN, fk⟩ := hf
    obtain ⟨u, hu, dv⟩ := hr I₀ hI ⟨k, k0, kN, fk⟩
    have hV : IsSmoothRep ((compactInductionFunctor R B.V J).obj W) := isSmoothRep_ind _ _
    obtain ⟨v, m, bij⟩ := shapiro_key X hδ B le _ hV s₁ sA j₁ jA le₁ one hI k0 kN fk
    have kf := U R S δ hδ hs W hp ht A₁ A s₁ sA j₁ jA le₁ one I₀ k hI k0 kN fk u hu
    exact (kf.of_bijective (m.isHom v (Side.valid_rel X)) bij).of_dvd (pow_dvd_pow_of_dvd dv e)
  · push_neg at hf
    exact kills_rel_of_no_family X _ hf _

end ArtinAllFieldsProofs.StrataBlockAnnihilation
