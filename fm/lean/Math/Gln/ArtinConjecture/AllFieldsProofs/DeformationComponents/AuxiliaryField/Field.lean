import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_field : ST.existsCoefficientFieldForPoints (p := p) := by
  intro C 𝒦 _ V E₀ hE₀
  classical
  by_cases h : ∃ (E : ArtinSoluble.L.PField p) (X : ArtinAllFields.EF.EveryFieldAutomorphy.Dom E) (ρ : 𝒦.fixingSubgroup → ArtinAllFields.Gal.Mat (2 * C.b) X.R) (x : X.Pt),
      ArtinAllFields.EF.EveryFieldAutomorphy.IsLift ρ ∧
      pt ρ x = fun s => (V s.1).val
  · obtain ⟨_, X, ρ, x, _, hx⟩ := h
    obtain ⟨E', _, hE', m⟩ := x.finite
    refine ⟨E₀ ⊔ E', IntermediateField.finiteDimensional_sup E₀ E', le_sup_left, fun _ s i j => ?_⟩
    have e : pt ρ x s i j = (V s.1).val i j := congrFun (congrFun (congrFun hx s) i) j
    rw [← e]
    exact (le_sup_right : E' ≤ E₀ ⊔ E') (m (ρ s i j))
  · exact ⟨E₀, hE₀, le_rfl, fun h' => (h h').elim⟩

end ArtinAllFieldsProofs.CrystallinePath
