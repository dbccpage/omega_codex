import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.CyclotomicCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FermatFibre
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace T
open SymmetrisedCharLattice
def GenericFibreMonodromy (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  ∃ rhob : DworkFamily.GK → GL (Fin n) (kl l),
    (∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → rhob (g * h) = rhob g * rhob h) ∧
    (∃ S : Finset DworkFamily.Kb, ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → (∀ y ∈ S, g y = h y) → rhob g = rhob h) ∧
    (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → ∀ f : ℕ, l ^ f ≡ 1 [MOD M + 1] → (rhob g).val.trace ^ (l ^ f) = (rhob g).val.trace) ∧
    (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0), t0 ≠ 0 → t0 ^ (M + 1) ≠ 1 → ∃ X : GL (Fin n) (kl l),
      ∀ g (σ : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
        rhob g = X * red (R l hM n u j (t0 ^ (M + 1))⁻¹ 1) σ * X⁻¹) ∧
    (∀ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∃ X : GL (Fin n) (kl l),
      ∀ g (σ : G) (z : Qb), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt →
        rhob g = X * DworkFamily.rd (V0 l hM n u j σ z) * X⁻¹) ∧
    ∀ (h : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)), DworkFamily.Over h σ → DworkFamily.MemPowersMod (M + 1) n u a → DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ (-a) →
      h DworkFamily.tt ^ (M + 1) = DworkFamily.tt ^ (M + 1) →
      ∃ lam : DworkFamily.GK → (kl l)ˣ,
        (∀ g g', DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g' → lam (g * g') = lam g * lam g') ∧
        (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → lam (h * g * h⁻¹) = lam g) ∧
        (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod l), (t0 = 0 ∨ t0 ^ (M + 1) ≠ 1) → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
          MoretBaillyTheory.DecOn p g Set.univ σ' → DworkFamily.ActsOnRootsOfUnityByPow l σ' b → (lam g : kl l) * ((b.val : ℕ) : kl l) ^ (M + 1 - 2) = 1) ∧
        ∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → (rhob (h * g * h⁻¹)).val.trace = (lam g : kl l) * (rhob g)⁻¹.val.trace
end T

open DworkGenericFibre in
theorem gen (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.GenericFibreMonodromy l hM n u j := by
  refine ⟨residualMonodromy₂ hM l j n u, fun g h hg hh => ?_, residual_monodromy_continuous l hM n u j hp hl h0, fun g hg f hf => trace_residualMonodromy_pow_eq₂ hM hp hl h0 hg f hf,
    fun t0 p a b => residualMonodromy_specialisation_conj hM hp hl h0 t0 p a b, fun p => spec0G hM hp hl h0 p,
    fun h σ a ho ia om hh => trace_residualMonodromy_conj_polarised hM hp hl h0 h σ a ho ia om hh⟩
  change DworkFamily.rd _ = DworkFamily.rd _ * DworkFamily.rd _
  rw [mul_O hM hp hl h0 hg hh, DworkFamily.rd, DworkFamily.rd, DworkFamily.rd, map_mul]

theorem dworkFibres_rank_vanishing_allRanks (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.DworkFibreRankHyp l hM n u j := DworkGenericFibre.dwork_rank_vanishing_of_fermat_allRanks hM hp hl h0
end DworkFamily.DworkGeometryAllRanks
