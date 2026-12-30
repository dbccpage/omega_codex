import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.IsotypicFromLocal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.IsomorphismConjugatePlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.IntegralComponents
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaComponentDistinction
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem whittaker_const_mul_mem {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ}
    (hW : W ∈ σ.Wh ψ) (c : ℂ) : (fun g => c * W g) ∈ σ.Wh ψ := by
  rcases hW with ⟨Λ, a, hΛ, rfl⟩
  exact ⟨Λ, c • a, hΛ, by funext g; simp⟩

theorem ev_comb {x : LocalCorrespondence.LF} {n : ℕ} (W W' : x.G n → ℂ) (c : ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (W + c • W') M = LocalCorrespondence.ev W M + LocalCorrespondence.ev (fun g => c * W' g) M := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {m : ℕ}

theorem perLin_of_sc (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (hsc : σ₁.SC) : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.PerLin Q σ₁ σ₂ := by
  intro W hW W' hW' W₂ hW₂ W₂' hW₂' c
  have hS := ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds
  constructor
  · have h1 := ArtinGaloisProofs.SplitInversionFormula.nice Q hS hsc hW hW₂
    have h2 := ArtinGaloisProofs.SplitInversionFormula.nice Q hS hsc (whittaker_const_mul_mem hW' c) hW₂
    calc Q.per (W + c • W') W₂
        = LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h : Q.y.G m => LocalCorrespondence.ev W (QL.d1 (Q.up h).val) * LocalCorrespondence.ev W₂ (QL.d1 (Q.up h).val) +
            LocalCorrespondence.ev (fun g => c * W' g) (QL.d1 (Q.up h).val) * LocalCorrespondence.ev W₂ (QL.d1 (Q.up h).val)) := by
          unfold QS.per; congr 1; funext h; rw [ev_comb, add_mul]
      _ = Q.per W W₂ + Q.per (fun g => c * W' g) W₂ := ArtinGaloisProofs.SplitInversionFormula.unipotentQuotientIntegral_add₂ h1 h2
      _ = Q.per W W₂ + c * Q.per W' W₂ := by rw [ArtinGaloisProofs.WhittakerPeriodBounds.per_smul_left]
  · have h1 := ArtinGaloisProofs.SplitInversionFormula.nice Q hS hsc hW hW₂
    have h2 := ArtinGaloisProofs.SplitInversionFormula.nice Q hS hsc hW (whittaker_const_mul_mem hW₂' c)
    calc Q.per W (W₂ + c • W₂')
        = LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h : Q.y.G m => LocalCorrespondence.ev W (QL.d1 (Q.up h).val) * LocalCorrespondence.ev W₂ (QL.d1 (Q.up h).val) +
            LocalCorrespondence.ev W (QL.d1 (Q.up h).val) * LocalCorrespondence.ev (fun g => c * W₂' g) (QL.d1 (Q.up h).val)) := by
          unfold QS.per; congr 1; funext h; rw [ev_comb, mul_add]
      _ = Q.per W W₂ + Q.per W (fun g => c * W₂' g) := ArtinGaloisProofs.SplitInversionFormula.unipotentQuotientIntegral_add₂ h1 h2
      _ = Q.per W W₂ + c * Q.per W W₂' := by rw [ArtinGaloisProofs.WhittakerPeriodBounds.per_smul_right]
end

theorem extras (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) {k : Fld} [NumberField k]
    [IsCMField k] (g : GlobalChoices k) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {n : ℕ} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    {hφ : RamanujanSelberg.IsCuspForm φ} (hm : Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩) (v : (places k).V)
    (h : (places k).split v) (hw : (g.Qs v h).w ∈ Tw.S) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1))
    (hl : ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁) (hd : σ₁.IsDual σ₂) :
    (g.Qs v h).Dist σ₁ σ₂ ∧ ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.PerLin (g.Qs v h) σ₁ σ₂ := by
  obtain ⟨hsc, ω, hcc, hu⟩ := ArtinGaloisProofs.PureDataAtPlaces.sc_cc hT hSL hST hm hw hl
  have hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS := ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.xSchur_holds
  exact ⟨(hSch _ _ g.G (g.Qs v h) (2 * n) (g.hs v h).2.1 (g.hs v h).2.2.1 σ₁ σ₂ hsc hd ⟨ω, hcc, hu⟩).1,
    perLin_of_sc _ σ₁ σ₂ hsc⟩

end ArtinGaloisProofs.ThetaComponentDistinction
