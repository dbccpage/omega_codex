import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.OrdinaryFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace OrdinaryConstantExtensionIff

open OrdinaryFrobeniusCriterion

theorem comap_ne_top {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (s : ValuationSubring (HE.Cl B)) (hs : s ≠ ⊤) : s.comap φ.toRingHom ≠ ⊤ := by
  intro h
  apply hs
  ext b
  refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
  have : φ.symm b ∈ s.comap φ.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
  have h2 : φ (φ.symm b) ∈ s := this
  rwa [RingEquiv.apply_symm_apply] at h2

theorem ordIff {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)} (l : ℕ) [Fact l.Prime]
    (v : Valuation (FunctionFieldLFunctionRoots.EllAdicAlgClosure l) NNReal) {E : Type} [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l) (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hU : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ g, HE.InertAt g w → W g = 1)
    (hP : FunctionFieldLFunctionRoots.OrdinaryIffOfPowEq) (p : ℕ) [Fact p.Prime] [CharP K p] [CharP M p] (hvp : v (p : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) < 1)
    (φ : HE.Cl M ≃+* HE.Cl K) (Φ : HE.GK M ≃* M.fixingSubgroup)
    (hcomp : ∀ (σ : HE.GK M) (x : HE.Cl M), φ (σ x) = (Φ σ : HE.GK K) (φ x))
    (hFrK : ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → ∃ g, HE.FrobAt g s)
    (hFrM : ∀ w : ValuationSubring (HE.Cl M), w ≠ ⊤ → ∃ g, HE.FrobAt g w)
    (s : ValuationSubring (HE.Cl K)) (hs : s ≠ ⊤) :
    FunctionFieldLFunctionRoots.OrdAt l v j (wT W Φ) (s.comap φ.toRingHom) ↔ FunctionFieldLFunctionRoots.OrdAt l v j W s := by
  have hne := comap_ne_top φ s hs
  have key : ∀ σ' : HE.GK M, HE.FrobAt σ' (s.comap φ.toRingHom) → ∀ g, HE.FrobAt g s →
      (v (j (HE.tau (wT W Φ) σ') * (FunctionFieldLFunctionRoots.qw (s.comap φ.toRingHom) : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)) = 1 ↔
        v (j (HE.tau W g) * (FunctionFieldLFunctionRoots.qw s : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)) = 1) := by
    intro σ' hσ' g hg
    obtain ⟨β, hβ, hN⟩ := card_residueField_below_eq_prime_pow p σ' _ hσ'
    obtain ⟨hk, hc⟩ := mem_iff_and_valuation_sub_pow_lt_one_of_comap φ σ' (Φ σ' : HE.GK K) (hcomp σ') s _ hσ'.1 hσ'.2
    exact core l v j W hU hP p hvp s hs (Φ σ' : HE.GK K) _ β hβ hN hk hc g hg
  constructor
  · intro hO g hg
    obtain ⟨σ', hσ'⟩ := hFrM _ hne
    exact (key σ' hσ' g hg).1 (hO σ' hσ')
  · intro hO σ' hσ'
    obtain ⟨g, hg⟩ := hFrK s hs
    exact (key σ' hσ' g hg).2 (hO g hg)

end OrdinaryConstantExtensionIff
end G
end PadicSections
