import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.GenericityKirillov
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def PsiUnr {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) : Prop :=
  (∀ b : x.K, ‖b‖ ≤ 1 → ψ b = 1) ∧ ∃ b : x.K, ‖b‖ ≤ x.q ∧ ψ b ≠ 1
def IsRamifiedWeilCharacter {y : LocalCorrespondence.LF} (χ : LocalCorrespondence.WD y 1) : Prop := ∃ w : y.W, LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1
def UnrExt {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (n : ℕ) : Prop := j.deg = n ∧ 1 ≤ n ∧ y.q = x.q ^ n

def CharCondSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr →
  ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (χ : LocalCorrespondence.WD y 1) (Φ : y.W) (ϖ : y.Kˣ) (f : ℕ), RamanujanSelberg.Unif y.v ϖ → PsiUnr D.ψ →
    LocalCorrespondence.LF.deg Φ = -1 → IsRamifiedWeilCharacter χ →
    (∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ, χ.eps εf Φ D.ψ s = c * ((y.q : ℂ) ^ (-s)) ^ f) →
    1 ≤ f ∧ (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ f (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) ∧
      ∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ (f - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1
def PsiUnrExSt : Prop := LocalCorrespondence.LocalDataNonempty → ∀ x : LocalCorrespondence.LF, ∃ D : LocalCorrespondence.Ms x, PsiUnr D.ψ
def TrUnrSt : Prop := ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n : ℕ) (D : LocalCorrespondence.Ms x) (D' : LocalCorrespondence.Ms y), UnrExt j n →
  PsiUnr D.ψ → (∀ b, D'.ψ b = D.ψ (j.tr b)) → PsiUnr D'.ψ
def TwNrmSt : Prop := LocalCorrespondence.LocalDataNonempty → (∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : LocalCorrespondence.WD x n) (s : ℂ),
    ∃ V' : LocalCorrespondence.WD x n, V'.N = V.N ∧ ∀ w, V'.ρ w = LocalCorrespondence.LF.nrm s w • V.ρ w) ∧
  ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n m l : ℕ) (V V' : LocalCorrespondence.WD y m) (U U' : LocalCorrespondence.WD x l) (s : ℂ), UnrExt j n →
    V'.N = V.N → (∀ w, V'.ρ w = LocalCorrespondence.LF.nrm s w • V.ρ w) → U'.N = U.N → (∀ w, U'.ρ w = LocalCorrespondence.LF.nrm s w • U.ρ w) →
    LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => V) U → LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => V') U'
def IndOneSt : Prop := LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty → ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n : ℕ) (θ : LocalCorrespondence.WD y 1), UnrExt j n →
  (∀ w, θ.ρ w = 1) → ∃ U' : LocalCorrespondence.WD x n, LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => θ) U'
def EpsIndUnrSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty →
  ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n : ℕ) (D : LocalCorrespondence.Ms x) (D' : LocalCorrespondence.Ms y) (χ : LocalCorrespondence.WD y 1) (U : LocalCorrespondence.WD x n)
    (Φ : x.W) (Φ' : y.W), UnrExt j n → PsiUnr D.ψ → (∀ b, D'.ψ b = D.ψ (j.tr b)) → LocalCorrespondence.LF.deg Φ = -1 →
    LocalCorrespondence.LF.deg Φ' = -1 → IsRamifiedWeilCharacter χ → LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) U →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ, U.eps εf Φ D.ψ s = c * χ.eps εf Φ' D'.ψ s
def EllipticGaloisEpsilonConductor : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.LocalDataNonempty →
  ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ) (σ : LocalCorrespondence.Irr x n) (Φ : x.W), 2 ≤ n → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ →
    PsiUnr D.ψ → LocalCorrespondence.LF.deg Φ = -1 →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ, (rr x n σ).eps εf Φ D.ψ s = c * ((x.q : ℂ) ^ (-s)) ^ (e * n)
def TwEllSt : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (σ : LocalCorrespondence.Irr x n) (μ : x.Kˣ →* ℂˣ) (ϖ : x.Kˣ), 1 ≤ n →
  ArtinGalois.EllipticPrimeRank.Ell e σ → RamanujanSelberg.Unif x.v ϖ → (∀ z : x.Kˣ, ArtinGalois.EllipticPrimeRank.Congr x ϖ e (z : x.K) → μ z = 1) →
    ∃ τ : LocalCorrespondence.Irr x n, σ.IsDetCharacterTwist μ τ ∧ ArtinGalois.EllipticPrimeRank.Ell e τ
def NormCharSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty →
  LocalCorrespondence.Natural a εf rr → ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n e : ℕ) (χ : LocalCorrespondence.WD y 1) (ϖ : x.Kˣ) (ϖ' : y.Kˣ),
    UnrExt j n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → RamanujanSelberg.Unif y.v ϖ' →
    (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) →
    (∀ t : y.K ≃+* y.K, (∀ b, t (j.f b) = j.f b) → ∀ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) →
      LocalCorrespondence.LF.deg w = 0 → (a y w' : y.K) = t (a y w) → χ.ρ w = χ.ρ w') →
    ∃ μ : x.Kˣ →* ℂˣ, Continuous μ ∧ (∀ z : x.Kˣ, ArtinGalois.EllipticPrimeRank.Congr x ϖ e (z : x.K) → μ z = 1) ∧
      ∀ (w : y.W) (z : x.Kˣ), ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 →
        (z : x.K) = j.nm (a y w : y.K) → χ.ρ w 0 0 = (μ z : ℂ)
def IndTwSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty →
  LocalCorrespondence.Natural a εf rr → ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n : ℕ) (σ τ : LocalCorrespondence.Irr x n) (χ : LocalCorrespondence.WD y 1)
    (μ : x.Kˣ →* ℂˣ), Continuous μ → σ.IsDetCharacterTwist μ τ → LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) (rr x n σ) →
    ∃ χ' : LocalCorrespondence.WD y 1, LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ') (rr x n τ) ∧
      ∀ (w : y.W) (z : x.Kˣ), (z : x.K) = j.nm (a y w : y.K) → χ'.ρ w 0 0 = χ.ρ w 0 0 * (μ z : ℂ)
def GalGenSt : Prop := ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n : ℕ), UnrExt j n → n.Prime →
  ∀ t t' : y.K ≃+* y.K, (∀ b, t (j.f b) = j.f b) → (∀ b, t' (j.f b) = j.f b) → t ≠ RingEquiv.refl _ →
    ∃ k : ℕ, ∀ b, t' b = (⇑t)^[k] b
def InducingCharacterConductor : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty →
  LocalCorrespondence.Natural a εf rr → ∀ (x y : LocalCorrespondence.LF) (n e : ℕ)
  (σ : LocalCorrespondence.Irr x n) (j : LocalCorrespondence.Ext x y) (χ : LocalCorrespondence.WD y 1) (ϖ : x.Kˣ), n.Prime → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ → j.deg = n →
    y.q = x.q ^ n → RamanujanSelberg.Unif x.v ϖ → (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') →
    LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) (rr x n σ) →
    ∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) ∧
      (∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1)
def InducingCharacterConjugatesDiffer : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty →
  LocalCorrespondence.Natural a εf rr → ∀ (x y : LocalCorrespondence.LF) (n e : ℕ)
  (σ : LocalCorrespondence.Irr x n) (j : LocalCorrespondence.Ext x y) (χ : LocalCorrespondence.WD y 1) (ϖ : x.Kˣ), n.Prime → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ → j.deg = n →
    y.q = x.q ^ n → RamanujanSelberg.Unif x.v ϖ → (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') →
    LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) (rr x n σ) →
    ∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      ∀ t : y.K ≃+* y.K, (∀ b, t (j.f b) = j.f b) → t ≠ RingEquiv.refl _ →
        ∃ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ (a y w' : y.K) = t (a y w) ∧
          χ.ρ w ≠ χ.ρ w'

def E3PsiEx : Prop := PsiUnrExSt
def TraceUnramifiedClaim : Prop := TrUnrSt
def TwistNormClaim : Prop := TwNrmSt
def E3IndOne : Prop := IndOneSt
def E3EpsInd : Prop := TwNrmSt → IndOneSt → EpsIndUnrSt
def GaloisEpsilonOfGammaFactor : Prop := EllipticLevelIsSupercuspidal → GelfandKazhdanSupercuspidalGeneric → EllipticEpsilonConductor → EllipticGaloisEpsilonConductor
def TwistEllipticClaim : Prop := TwEllSt
def E3NormChar : Prop := NormCharSt
def E3IndTw : Prop := IndTwSt
def E3GalGen : Prop := GalGenSt
def E3Cond : Prop := EllipticLevelIsSupercuspidal → PsiUnrExSt → TrUnrSt → EllipticGaloisEpsilonConductor → CharCondSt → EpsIndUnrSt → InducingCharacterConductor
def E3Conj : Prop := InducingCharacterConductor → TwEllSt → NormCharSt → IndTwSt → GalGenSt → InducingCharacterConjugatesDiffer
def E3Join : Prop := InducingCharacterConductor → InducingCharacterConjugatesDiffer → InducingCharacterRegular
end ArtinGalois.EllipticWhittakerLocal
