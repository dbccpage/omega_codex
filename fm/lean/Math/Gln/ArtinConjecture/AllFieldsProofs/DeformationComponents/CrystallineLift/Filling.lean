import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularExtension.DiagonalInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8fill : ST.l8fill (p := p) := by
  intro C 𝒦 _ E _ ϖ hϖ ψ vi v0 hψ hK hmi hm0 hci hc0 hti ht0 hdi hd0
  obtain ⟨e0, he0, hu0, hC0⟩ := ArtinAllFieldsProofs.TriangularRepresentationFilling.exists_value (0 : ArtinAllFields.EF.EveryFieldAutomorphy.IntegerSubring₂ E) (by simp)
  obtain ⟨e1, he1, hu1, hC1⟩ := ArtinAllFieldsProofs.TriangularRepresentationFilling.exists_value ϖ hϖ.1
  obtain ⟨k, ρ, G⟩ := ArtinAllFieldsProofs.TriangularRepresentationFilling.fill hϖ.1 he0 he1 hu0 hu1 hC0 hC1 ψ vi v0 hψ hK hmi hm0 hci hc0
    hti ht0 hdi hd0 (2 * C.b)
  refine ⟨k, ρ, ⟨fun g h => ?_, ArtinAllFieldsProofs.TriangularRepresentationFilling.cont_mat G.cont, fun g i j h => G.zero g i j (Or.inl h),
    G.diag, fun g i j h => ?_, fun g i j h => ?_⟩⟩
  · ext i j : 1
    exact G.mul g h i j (by omega)
  · rw [← G.at0 g i j h (by omega)]
    exact he0 _
  · rw [← G.atπ g i j h (by omega)]
    exact he1 _

end ArtinAllFieldsProofs.CrystallinePath
