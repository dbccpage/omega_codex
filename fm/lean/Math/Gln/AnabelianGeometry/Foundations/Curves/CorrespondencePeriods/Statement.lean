import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
def PatchingGivesCorrespondence : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (m : ℕ) (T : Fin m → Tm E S S') (α w : Fin m → W.K)
    (K : Fin m → CoverHom E S) (K' : Fin m → E.toSv.Z →ₗ[ℚ_[l]] S'.Z),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → (∀ i, (T i).ComputesComposite (K i) (K' i)) →
  ∃ φ : Pic Ω F →+ Pic Ω F', ∃ N ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ y z, X.PicardSequenceMapsTo y z → y 0 = 0 → X'.PicardSequenceMapsTo (φ ∘ y) (N • ∑ i, K' i (K i z))
def ExistsTermsWithVanishingSum : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (s : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (V : Submodule ℚ_[l] S.Z)
    (g n : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S) (J : Fin n → CoverHom E S) (J' : Fin n → E.toSv.Z →ₗ[ℚ_[l]] S'.Z), M.ActsWithinComponentClasses k τ → OnK s 1 → s.σ M.t = M.t →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) → V = Submodule.span ℚ_[l] {x | ∃ z, S.at z 0 = 0 ∧ x = s' z - z} →
  FiniteDimensional ℚ_[l] V → Module.finrank ℚ_[l] V = 2 * g → (∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g) →
  (∀ i, (∃ T : Tm E S E.toSv, T.ComputesComposite (j i) LinearMap.id) ∧ ∀ σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i) → (LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype) →
  (∀ i, ∃ T : Tm E S S', T.ComputesComposite (J i) (J' i)) → (∀ z ∈ V, S'.V.L (S'.at (∑ i, J' i (J i z)) 0) = 0) →
  ∃ (W : DoubleSeries S S') (m : ℕ) (T : Fin m → Tm E S S') (α w : Fin m → W.K) (K : Fin m → CoverHom E S) (K' : Fin m → E.toSv.Z →ₗ[ℚ_[l]] S'.Z),
    (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) ∧ (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) ∧ (∀ i, (T i).ComputesComposite (K i) (K' i)) ∧
    ∀ y z, X.PicardSequenceMapsTo y z → ∑ i, K' i (K i z) = ∑ i, J' i (J i (s' z - z))

theorem torsionMapIsCorrespondence_of_patching (hB : PatchingGivesCorrespondence) (hV : ExistsTermsWithVanishingSum) : TorsionMapIsCorrespondence := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨W, m, T, α, w, K, K', hA, hS, hI, hK⟩ := hV l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨φ, N, hN, hC, hφ⟩ := hB l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' W m T α w K K' hA hS hI
  refine ⟨φ, N, hN, hC, fun y z hy hy0 => ?_⟩
  rw [← hK y z hy]
  exact hφ y z hy hy0

end PadicSections.G.LocalCurveModels
