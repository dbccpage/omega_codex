import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PeriodPairing
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PicardSystems
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_residue_formula (hO1 : O1) (hO4 : O4) (hD2 : D2) {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type}
    [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r)
    {F : Type} [Field F] [Algebra Ω F] {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F)
    (s' s'' : Module.End ℚ_[l] S.Z) (ζ : S.K ≃+* S.K) (j : CoverHom E S)
    (hs' : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) (hs'' : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s'' z))
    (hjT : ∃ T : Tm E S E.toSv, T.ComputesComposite j LinearMap.id)
    (hζ : ∀ (T : Tm E S E.toSv) (W : DoubleSeries S E.toSv) (α w : W.K) (K : CoverHom E S) (K' : E.toSv.Z →ₗ[ℚ_[l]] E.toSv.Z), T.ComparesIdealsNearOne W α w → T.ComputesComposite K K' →
      ∃ (T' : Tm E S E.toSv) (α' w' : W.K), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (K ∘ₗ s'') K' ∧ ∀ γ, W.la w' γ = ζ.symm (W.la w γ))
    (ω : S.Z → S.K) (hω : CoverSeriesMapCondition S ω) (hωh : ∀ z, S.at z 0 = 0 → ∀ x, S.C.re (x * ω z) = S.C.re (S.C.h x * ω z)) :
    ∃ x' : S.K, ∀ u, S.at u 0 = 0 → S.C.re (S.C.h (ζ.symm x' - x') * ω u) =
      P.θ (E.V.lg (0, 0) (j (s' u))) - P.θ (E.V.lg (0, 0) (j u)) := by
  obtain ⟨T, hT⟩ := hjT
  obtain ⟨⟨W⟩, hal⟩ := hO1 l f r 0 k ρ R Ω κ P b a ε E S E.toSv
  obtain ⟨α, w, hA⟩ := hal T W
  obtain ⟨T', α', w', hA', hT', hla⟩ := hζ T W α w j LinearMap.id hA hT
  refine ⟨W.la w (0, 0), fun u hu => ?_⟩
  obtain ⟨y, hy⟩ := exists_picardSystem_of_levelComponent_zero hD2 X u hu
  have hss : s' u = s'' u := picardSystem_image_unique X (hs' y u hy) (hs'' y u hy)
  have h1 := hO4 l f r 0 k ρ R Ω κ P b a ε E S E.toSv T W α w ω j LinearMap.id hA hω hT u (0, 0) hu
  have h2 := hO4 l f r 0 k ρ R Ω κ P b a ε E S E.toSv T' W α' w' ω (j ∘ₗ s'') LinearMap.id hA' hω hT' u (0, 0) hu
  have e1 := ((E.V.pe (0, 0)).2 (j u)).2.1
  have e2 := ((E.V.pe (0, 0)).2 (j (s'' u))).2.1
  simp only [LinearMap.id_apply, LinearMap.comp_apply] at h1 h2
  rw [← hωh u hu, sub_mul, bundledCover_residue_sub S, hss, e1, e2, h1, h2, ← hla (0, 0)]

end PadicSections.G.LocalCurveModels
