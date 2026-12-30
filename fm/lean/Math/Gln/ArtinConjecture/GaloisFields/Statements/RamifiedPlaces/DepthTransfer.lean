import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.RestrictionCharacters
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.UniformDepthTransfer

def DepthResZ : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x z : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x z)
  (n : ℕ), n.Prime → Odd n → ∃ C : ℕ, ∀ (y : LocalCorrespondence.LF) (jy : LocalCorrespondence.Ext x y) (χ : LocalCorrespondence.WD y 1) (ϖ : x.Kˣ) (e : ℕ)
  (V : LocalCorrespondence.WD x n), jy.deg = n → RamanujanSelberg.Unif x.v ϖ → (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = jy.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') →
    LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => jy) (fun _ => χ) V →
    (∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) ∧
      (∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1) ∧
      ∀ t : y.K ≃+* y.K, (∀ b, t (jy.f b) = jy.f b) → t ≠ RingEquiv.refl _ →
        ∃ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ (a y w' : y.K) = t (a y w) ∧
          χ.ρ w ≠ χ.ρ w') →
    ∀ U : LocalCorrespondence.WD z n, ArtinGalois.SupportRestrictionCharacters.IsResS j V U → ∀ (χs : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ),
    (∀ w, U.ρ w * X.val = X.val * Matrix.diagonal fun b => ((χs b w : ℂˣ) : ℂ)) → ∀ b,
    (C < e → ∃ w : z.W, LocalCorrespondence.LF.deg w = 0 ∧ ((χs b w : ℂˣ) : ℂ) ≠ 1) ∧
    ∀ ψ : LocalCorrespondence.WD z 1, (∀ w, ψ.ρ w = ((χs b w : ℂˣ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) →
      e ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ψ + C

def ResCharDeepC3 : Prop := LocalCorrespondence.LLC → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → DepthResZ → ArtinGalois.DeepRestrictionCharacters.ResCharDeep
end ArtinGalois.UniformDepthTransfer
