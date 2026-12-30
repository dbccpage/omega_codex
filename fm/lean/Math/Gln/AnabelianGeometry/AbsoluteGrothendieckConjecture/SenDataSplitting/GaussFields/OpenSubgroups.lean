import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.FiniteGaloisExtension

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

def toGaussFieldAlgEquiv : G.De →* (G.CC ≃ₐ[G.FF] G.CC) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.1) (fun a => σ.2.2 a a.2)
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

theorem isClosed_FF₂ : IsClosed (G.FF : Set G.CC) := by rw [G.FF_eq]; exact isClosed_closure

theorem constants_le_FF : G.C' ≤ G.FF := fun c hc => by
  change c ∈ (G.FF : Set G.CC); rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl hc))

theorem exists_lift_algEquiv_of_finiteDimensional (hE : GaussFieldAbelConverse.ExtensionStatement) (N : IntermediateField G.FF G.CC) [FiniteDimensional G.FF N]
    (τ : N ≃ₐ[G.FF] N) : ∃ σ : G.De, ∀ z : N, σ.1 z = ((τ z : N) : G.CC) := by
  let φ : N.toSubfield →+* G.CC := (IntermediateField.val N).toRingHom.comp τ.toRingEquiv.toRingHom
  have hKL : G.FF ≤ N.toSubfield := fun a ha => N.algebraMap_mem ⟨a, ha⟩
  have halg : ∀ z ∈ N.toSubfield, isAlgebraicOverSubfield G.FF z := by
    intro z hz
    have h1 : IsIntegral G.FF (⟨z, hz⟩ : N) := Algebra.IsIntegral.isIntegral _
    exact isAlgebraicOverSubfield_iff_isIntegral.2 (h1.map (IsScalarTower.toAlgHom G.FF N G.CC))
  have hfix : ∀ a : N.toSubfield, (a : G.CC) ∈ G.FF → φ a = a := by
    intro a ha
    have h1 : (⟨a.1, a.2⟩ : N) = algebraMap G.FF N ⟨a.1, ha⟩ := rfl
    show ((τ ⟨a.1, a.2⟩ : N) : G.CC) = a.1
    rw [h1, τ.commutes]; rfl
  obtain ⟨σ, hσn, hσ⟩ := hE p G.CC G.FF G.FF N.toSubfield φ G.norm_p hKL (isClosed_FF₂ G)
    G.dense G.dense halg (fun a ha => by rw [hfix a ha]) (fun b hb => ⟨⟨b, hKL hb⟩, hb, hfix _ hb⟩)
  refine ⟨⟨σ, hσn, fun a ha => ?_⟩, fun z => hσ z⟩
  rw [show a = ((⟨a, hKL ha⟩ : N.toSubfield) : G.CC) from rfl, hσ]
  exact hfix _ ha

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
