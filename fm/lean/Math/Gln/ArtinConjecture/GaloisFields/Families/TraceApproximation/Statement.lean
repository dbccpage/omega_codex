import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.TraceFormulaStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)
set_option maxHeartbeats 800000

def PTr : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type)
  (C : Cx D c H) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor C.loci φ0), C.FamilyComplexHypotheses → C.OperatorEigenvalueHypotheses → ∀ h : H, ∃ u v : 𝓕.TT, v ≠ 0 ∧
  ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p,
    (∀ᶠ n in NatHyperfilter₂, IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (f n)) → IsLim (x.comp 𝓕.πT) f →
    (∀ᶠ n in NatHyperfilter₂, C.hdim ((f n).comp (prT D c n)) D.β ≠ 0) ∧
    ∃ s t : 𝓕.TT, x s ≠ 0 ∧ s * u = t * v ∧ ∀ z : ℕ → Ql B.p,
      (∀ᶠ n in NatHyperfilter₂, C.TrOn ((f n).comp (prT D c n)) h (z n)) →
      Tendsto (fun n => z n / (C.hdim ((f n).comp (prT D c n)) D.β : Ql B.p)) NatHyperfilter₂ (𝓝 (x t / x s))

def TraceApproximationForProduct : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c)
  (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (w : RamanujanSelberg.Pl D.K) (η : Gal D.K →* ℂˣ),
  (B.p : 𝓞 D.K) ∉ w.asIdeal → D.LiesAbovePlaceSet₂ D.S0 w → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) →
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∃ θ0 : Fin D.N → (lf w).W → ℂ,
    (∀ j u, LocalCorrespondence.LF.deg u = 0 → B.iC.symm (θ0 j u) ∈ Oof B c.Ep) ∧
    (∃ (i : Qb →+* (lf w).Kb) (Φ : (lf w).W) (g : AbsGaloisRat), RegularReciprocity.St.Over w i ∧ LocalCorrespondence.LF.deg Φ = -1 ∧ RegularReciprocity.St.IsWeilGroupImage i Φ g) ∧
    ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ᶠ n in NatHyperfilter₂, ∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w (Fs n) V ∧ ∀ V', ArtinGalois.Aut.HasFiniteLocalParameter r w (Fs n) V' →
      ∃ U : Fin D.N → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V' ∧ (∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ0 j u) ∧
      ∀ (i : Qb →+* (lf w).Kb) (Φ : (lf w).W) (g : AbsGaloisRat), RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg Φ = -1 → RegularReciprocity.St.IsWeilGroupImage i Φ g →
        EulTw B w (Fs n) η (∏ j with (∀ u g', LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u g' → θ0 j u * galoisCharacterValue η g' = 1),
          (1 - C (B.iC.symm ((U j).ρ Φ 0 0 * galoisCharacterValue η g)) * X))

def PBd : Prop := ∀ [CanP], Up → CanHypTr → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ∀ (B : Base) (D : Datum B) (c : Coef B)
  (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (w : RamanujanSelberg.Pl D.K),
  (B.p : 𝓞 D.K) ∉ w.asIdeal → D.LiesAbovePlaceSet₂ D.S0 w → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) →
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (θ : Fin D.N → (lf w).W → ℂ) (Φ : (lf w).W),
  (∀ j u, LocalCorrespondence.LF.deg u = 0 → B.iC.symm (θ j u) ∈ Oof B c.Ep) → LocalCorrespondence.LF.deg Φ = -1 →
  ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ U : ℕ → Fin D.N → LocalCorrespondence.WD (lf w) 1,
    (∀ᶠ n in NatHyperfilter₂, ∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w (Fs n) V ∧ LocalCorrespondence.WD.IsSum (U n) 0 V ∧
      ∀ j u, LocalCorrespondence.LF.deg u = 0 → (U n j).ρ u 0 0 = θ j u) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in NatHyperfilter₂, ∀ j, C⁻¹ ≤ ‖B.iC.symm ((U n j).ρ Φ 0 0)‖ ∧ ‖B.iC.symm ((U n j).ρ Φ 0 0)‖ ≤ C


def N_join : Prop := PTr → TraceApproximationForProduct → PBd → TwistedEulerOfTraceFormula
end ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic
