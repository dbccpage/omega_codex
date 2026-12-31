import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PicardSystems
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
def TermSumInvariance : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (s : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (V : Submodule ℚ_[l] S.Z)
    (g n : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S) (J : Fin n → CoverHom E S) (J' : Fin n → E.toSv.Z →ₗ[ℚ_[l]] S'.Z), M.ActsWithinComponentClasses k τ → OnK s 1 → s.σ M.t = M.t →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) → V = Submodule.span ℚ_[l] {x | ∃ z, S.at z 0 = 0 ∧ x = s' z - z} →
  FiniteDimensional ℚ_[l] V → Module.finrank ℚ_[l] V = 2 * g → (∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g) →
  (∀ i, (∃ T : Tm E S E.toSv, T.ComputesComposite (j i) LinearMap.id) ∧ ∀ σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i) → (LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype) →
  (∀ i, ∃ T : Tm E S S', T.ComputesComposite (J i) (J' i)) → (∀ z ∈ V, S'.V.L (S'.at (∑ i, J' i (J i z)) 0) = 0) →
  ∀ (ζ : S.K ≃+* S.K) (s'' : Module.End ℚ_[l] S.Z), AutomorphismActsOnCover S ζ s'' → (∀ x, X.ex (s.σ x) = ζ (X.ex x)) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s'' z)) →
  (∀ (T : Tm E S S') (W : DoubleSeries S S') (α w : W.K) (K : CoverHom E S) (K' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z), T.ComparesIdealsNearOne W α w → T.ComputesComposite K K' →
    ∃ (T' : Tm E S S') (α' w' : W.K), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (K ∘ₗ s'') K' ∧ ∀ γ, W.la w' γ = ζ.symm (W.la w γ)) →
  ∀ (W : DoubleSeries S S') (T : Fin n → Tm E S S') (α w : Fin n → W.K), (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ i, (T i).ComputesComposite (J i) (J' i)) →
  ∀ γ, S.C.h (∑ i, ζ.symm (W.la (w i) γ)) = S.C.h (∑ i, W.la (w i) γ)

theorem existsTermsWithVanishingSum_of_termSumInvariance (hO1 : O1) (hO5 : O5) (hO6 : O6) (hC : TermSumInvariance) : ExistsTermsWithVanishingSum := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  choose T0 hT0 using h12
  obtain ⟨⟨W⟩, hW⟩ := hO1 l f r r' k ρ R Ω κ P b a ε E S S' 
  choose α0 w0 hA0 using fun i => hW (T0 i) W
  obtain ⟨ζ, s'', hZ, hex, hIn, hcl⟩ := hO6 l f r r' k ρ R Ω κ P b a ε E S S' F M τ X s h2 h3 h4
  choose T1 α1 w1 hA1 hI1 hl1 using fun i => hcl (T0 i) W (α0 i) (w0 i) (J i) (J' i) (hA0 i) (hT0 i)
  choose T2 α2 w2 hA2 hI2 hl2 using fun i => hO5 l f r r' k ρ R Ω κ P b a ε E S S' (T0 i) W (α0 i) (w0 i) (J i) (J' i) (hA0 i) (hT0 i)
  have hc := hC l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (fun i => ⟨T0 i, hT0 i⟩) h13
    ζ s'' hZ hex hIn hcl W T0 α0 w0 hA0 hT0
  refine ⟨W, n + n, Fin.append T1 T2, Fin.append α1 α2, Fin.append w1 w2,
    Fin.append (fun i => J i ∘ₗ s'') (fun i => -J i), Fin.append J' J', ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hA1 i
    · simp only [Fin.append_right]; exact hA2 i
  · intro γ
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_add, map_sum, hl1]
    have h2' : ∀ i, S.C.h (W.la (w2 i) γ) = - S.C.h (W.la (w0 i) γ) := by
      intro i; have := hl2 i γ; rw [map_add] at this; exact eq_neg_of_add_eq_zero_right this
    simp only [h2', Finset.sum_neg_distrib]
    have := hc γ; rw [map_sum, map_sum] at this
    rw [this]; exact add_neg_cancel _
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hI1 i
    · simp only [Fin.append_right]; exact hI2 i
  · intro y z hy
    have hs : s'' z = s' z := picardSystem_image_unique X (hIn y z hy) (h5 y z hy)
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, LinearMap.comp_apply, hs, LinearMap.neg_apply, map_neg,
      sub_eq_add_neg, map_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]

end PadicSections.G.LocalCurveModels
