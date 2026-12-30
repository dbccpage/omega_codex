import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.ArchimedeanParameters
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanGammaIdentity
open ArtinGalois.Par ArtinGalois.FieldTowers DworkFamily.St ArtinGalois.PW

theorem gam_div (hP : ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K]
    [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k)
    (π : (ArtinGalois.PW.base T).Form) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec)
    (f g : RamanujanSelberg.Form k) (η : Fam k) (hD : ArtinGalois.AutomorphicHeckeAnalysis.Tf.Dat T Tw π i τ a ε r f g η) (φ' : Fam k) (hd : Dual η φ')
    (u : ℂ) : ArtinGalois.AsaiFamilyMasses.gam Tw π u = epsilonInfinite η * invLFactorInfinite η (1 / 2 + u) / invLFactorInfinite φ' (1 / 2 - u) := by
  obtain ⟨hL, hm, -, hae, φ, ψ, ψ', hφ, hψ, hdu, hten⟩ := hD
  have hT := hP.1
  have hCT := hP.2.1
  have hae' : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum π.out.1) (star (ArtinGalois.Pair.cuspFormDatum g)) := hae.mono fun v hv m hm => by
    simp only [Pi.star_apply] at hv ⊢
    rw [hv m hm, star_star]
  have hψπ : OfForm r π.out.1 ψ' := (hCT a ε r hL k g π.out.1 ψ ψ' hψ π.out.2.1).1 hdu hae'
  obtain ⟨-, -, -, hdC⟩ := hd
  obtain ⟨-, -, hTC⟩ := hten
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  rw [gam_eq hT Tw π hL hψπ u]
  unfold gamInf invLFactorInfinite epsilonInfinite
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)
  rw [dif_neg hw, dif_neg hw, dif_neg hw, hdC, hTC, member_co hT hf Tw.l hm.2.1 hL hφ w]
  exact fac_prod _ _ u

def GamIdD : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ArtinGalois.AsaiFamilyMasses.ForallTwistData fun k _ _ _ _ _ _ _ _ T _ => ∀ (Tw : Tower2 k) n π,
  Tw.N = 2 * n + 1 → (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k)
    (η : ArtinGalois.Par.Fam k), ArtinGalois.AutomorphicHeckeAnalysis.Tf.Dat T Tw π i τ a ε r f g η → ∀ φ' : ArtinGalois.Par.Fam k, ArtinGalois.Par.Dual η φ' → ∀ u : ℂ,
      ArtinGalois.AsaiFamilyMasses.gam Tw π u = ArtinGalois.Par.epsilonInfinite η * ArtinGalois.Par.invLFactorInfinite η (1 / 2 + u) / ArtinGalois.Par.invLFactorInfinite φ' (1 / 2 - u)

def GammaIdentityOffZeros : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ArtinGalois.AsaiFamilyMasses.ForallTwistData fun k _ _ _ _ _ _ _ _ T _ => ∀ (Tw : Tower2 k) n π,
  Tw.N = 2 * n + 1 → (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k)
    (η : ArtinGalois.Par.Fam k), ArtinGalois.AutomorphicHeckeAnalysis.Tf.Dat T Tw π i τ a ε r f g η → ∀ φ' : ArtinGalois.Par.Fam k, ArtinGalois.Par.Dual η φ' → ∀ u : ℂ,
      ArtinGalois.Par.invLFactorInfinite φ' (1 / 2 - u) ≠ 0 →
      ArtinGalois.AsaiFamilyMasses.gam Tw π u * ArtinGalois.Par.invLFactorInfinite φ' (1 / 2 - u) = ArtinGalois.Par.epsilonInfinite η * ArtinGalois.Par.invLFactorInfinite η (1 / 2 + u)

theorem gamIdD_holds : GamIdD := by
  intro hP k _ _ k' L K _ _ hS T _ _ Tw n π _ _ i τ a ε r f g η hD φ' hd u
  exact gam_div hP T Tw π i τ a ε r f g η hD φ' hd u

theorem gammaIdentityOffZeros_holds : GammaIdentityOffZeros := by
  intro hP k _ _ k' L K _ _ hS T _ _ Tw n π _ _ i τ a ε r f g η hD φ' hd u h0
  rw [gam_div hP T Tw π i τ a ε r f g η hD φ' hd u, div_mul_cancel₀ _ h0]

end ArtinGaloisProofs.ArchimedeanGammaIdentity
