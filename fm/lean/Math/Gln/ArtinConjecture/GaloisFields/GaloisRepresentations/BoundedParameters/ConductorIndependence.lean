import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalProperties
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.NormTwist
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.locCons

theorem eps_eq {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (hL : LocalCorrespondence.LLC) (h : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) (ψ : AddChar x.K Circle) (D : LocalCorrespondence.Ms x)
    (hD : D.ψ = ψ) (s : ℂ) : V.eps ε Φ ψ s = V.eps ε' Φ ψ s := by
  obtain ⟨_, hSan, _, hA, hE, _, _⟩ := hL
  have haa : a = a' := hA a a' h.1 h'.1
  subst haa hD
  obtain ⟨V', -, hV'⟩ := (ArtinGalois.EllipticWhittakerLocal.twistNormClaim_holds hSan).1 x n V s
  have h1 := hE a ε ε' h.1 h.2.1 h'.2.1 x D n V'
  have htr : V'.tr = V.tr * LocalCorrespondence.LF.nrm s := by
    funext w
    simp only [LocalCorrespondence.WD.tr, hV', Matrix.trace_smul, Pi.mul_apply, smul_eq_mul]
    ring
  unfold LocalCorrespondence.WD.eps
  rw [← htr, h1]

theorem conductorExponent_eq_of_isLocalLanglands {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (hL : LocalCorrespondence.LLC) (h : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε' V := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  congr 1
  ext c
  constructor
  · rintro ⟨D, Φ, b, h1, h2, h3⟩
    exact ⟨D, Φ, b, h1, h2, fun s => by rw [← eps_eq hL h h' V Φ D.ψ D rfl s]; exact h3 s⟩
  · rintro ⟨D, Φ, b, h1, h2, h3⟩
    exact ⟨D, Φ, b, h1, h2, fun s => by rw [eps_eq hL h h' V Φ D.ψ D rfl s]; exact h3 s⟩

end ArtinGaloisProofs.locCons
