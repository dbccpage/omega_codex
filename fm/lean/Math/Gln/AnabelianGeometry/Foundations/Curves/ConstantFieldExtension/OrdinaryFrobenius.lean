import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part02
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.FrobeniusExistenceStatement
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.ResidueFieldCardinality

noncomputable section

namespace PadicSections
namespace G
namespace OrdinaryFrobeniusCriterion

def wT {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)} {E : Type} [Field E]
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (Φ : HE.GK M ≃* M.fixingSubgroup) :
    HE.GK M →* Matrix.GeneralLinearGroup (Fin 2) E :=
  W.comp (M.fixingSubgroup.subtype.comp Φ.toMonoidHom)

theorem core {K : Type} [Field K] (l : ℕ) [Fact l.Prime] (v : Valuation (FunctionFieldLFunctionRoots.EllAdicAlgClosure l) NNReal)
    {E : Type} [Field E] [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hU : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ g, HE.InertAt g w → W g = 1)
    (hP : FunctionFieldLFunctionRoots.OrdinaryIffOfPowEq) (p : ℕ) [Fact p.Prime] [CharP K p] (hvp : v (p : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) < 1)
    (s : ValuationSubring (HE.Cl K)) (hs : s ≠ ⊤) (τ : HE.GK K) (N' β : ℕ) (hβ : 1 ≤ β)
    (hN' : N' = p ^ β) (hk : ∀ a, τ a ∈ s ↔ a ∈ s)
    (hc : ∀ a ∈ s, s.valuation (τ a - a ^ N') < 1) (g : HE.GK K) (hg : HE.FrobAt g s) :
    v (j (HE.tau W τ) * (N' : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)) = 1 ↔ v (j (HE.tau W g) * (FunctionFieldLFunctionRoots.qw s : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)) = 1 := by
  obtain ⟨α, hα, hN⟩ := card_residueField_below_eq_prime_pow p g s hg
  have hN0 : FunctionFieldLFunctionRoots.qw s = p ^ α := hN
  have hτα := valuation_pow_apply_sub_pow_lt_one hk N' hc α
  have hgβ := valuation_pow_apply_sub_pow_lt_one hg.1 _ hg.2 β
  have he : N' ^ α = (FunctionFieldLFunctionRoots.qw s) ^ β := by rw [hN', hN0, ← pow_mul, ← pow_mul, mul_comm]
  have hI := inertAt_mul_inv_of_valuation_sub_pow_lt_one (pow_apply_mem_valuationSubring_iff hk α)
    (pow_apply_mem_valuationSubring_iff hg.1 β) (N' ^ α) hτα (by
      intro x hx
      have := hgβ x hx
      rw [he]
      exact this)
  have hW : W (τ ^ α * (g ^ β)⁻¹) = 1 := hU s hs _ hI
  have hpow : (W τ) ^ α = (W g) ^ β := by
    rw [map_mul, map_inv, map_pow, map_pow, mul_inv_eq_one] at hW
    exact hW
  have hq : v ((N' : ℕ) : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) < 1 := by
    rw [hN', Nat.cast_pow, map_pow]
    exact pow_lt_one₀ zero_le' hvp (by omega)
  exact hP l v E j (W τ) (W g) N' (FunctionFieldLFunctionRoots.qw s) α β hα hβ hpow he hq

end OrdinaryFrobeniusCriterion
end G
end PadicSections
