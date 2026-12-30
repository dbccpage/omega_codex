import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CoefficientField.Field
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem fieldD_holds : FieldD := by
  classical
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hctx h₁ _ G P m m' θ hm hmm hθ hθ' I J s hIJ ⟨R, hR⟩ ⟨f₀, hf₀, hf₀0, hev⟩
  obtain ⟨-, -, -, -, -, -, hp₁, -⟩ := hctx
  obtain ⟨S, hS, hθS⟩ := ArtinAllFieldsProofs.CharacterValueField.chi_vals w₁ (2 * n + 1) hp₁ ι θ m m' (by omega) hmm hθ hθ'
  let c₀ : {b // b ∈ I} → AutomorphyLiftingStatement.Ql p := fun b => nvD (n := n) p ι κ W₀ b.1 (baseHeckeEigenvalue W₀ σ₀ b.1)
  let T : Set (AutomorphyLiftingStatement.Ql p) := S ∪ Set.range c₀
  have : Finite T := (hS.union (Set.finite_range c₀)).to_subtype
  let E₂ : LocalLiftingRing.Cf p := IntermediateField.adjoin ℚ_[p] T
  have : FiniteDimensional ℚ_[p] E₂ :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := P.hE
  have hT : ∀ x ∈ T, x ∈ P.E ⊔ E₂ := fun x hx =>
    (le_sup_right : E₂ ≤ P.E ⊔ E₂) (IntermediateField.subset_adjoin _ _ hx)
  refine ⟨P.E ⊔ E₂, IntermediateField.finiteDimensional_sup _ _, le_sup_left,
    fun u hu => LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hT _ (Or.inl (hθS u hu).1), (hθS u hu).2⟩,
    fun b => LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hT _ (Or.inr ⟨b, rfl⟩), ?_⟩⟩
  exact ArtinGaloisProofs.UnitaryCountDimensionReduction.eig_int G.j _ G.U' P.τ _ R hR (ArtinAllFieldsProofs.CharacterValueField.tau_int G.j P.τ _ G.U' P.intJ P.intU) (J b) (s b)
    (fun g hg r c => (LocalLiftingRing.mem_coefficientRing_iff.1 ((hIJ b).2.2.2.1 g hg r c)).2) f₀ hf₀ hf₀0 _ (hev b)

end ArtinAllFieldsProofs.EligibleFormCount.Count
