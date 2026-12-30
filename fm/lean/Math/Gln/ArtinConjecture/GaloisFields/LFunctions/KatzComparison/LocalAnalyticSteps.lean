import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.TameGammaFactor
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.KatzComparisonSteps
open ArtinGalois.AutZ IsLocalRing Classical

def BrS : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : LL) (π : Form K) (χ : HeckeCharacter₂ K) (S T : Finset (RamanujanSelberg.Pl K)) (w : RamanujanSelberg.Pl K)
    (F : ℂ → ℂ), w ∉ S → (∃ H : Polynomial ℂ, ∀ s : ℂ, H.eval ((RamanujanSelberg.q w : ℂ) ^ (-s)) = InverseTwistedLFactor L π χ w s) →
    IsBracket L π χ S T F → br0 L π χ (insert w S) T = br0 L π χ S T * InverseTwistedLFactor L π χ w 0

def BrT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : LL) (π : Form K) (χ : HeckeCharacter₂ K) (S T : Finset (RamanujanSelberg.Pl K)) (w : RamanujanSelberg.Pl K)
    (F G : ℂ → ℂ) (c : ℝ), w ∉ T → IsBracket L π χ S T F → Differentiable ℂ G →
    (∀ s : ℂ, c < s.re → G s = gamInv L π χ w s) → br0 L π χ S (insert w T) = br0 L π χ S T * G 0

def GamSum : Prop :=
  ∀ (L : LL) (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle) (n : ℕ) (V : Fin n → LocalCorrespondence.WD x 1) (U : LocalCorrespondence.WD x n), Continuous ψ → ψ ≠ 1 → U.N = 0 →
    LocalCorrespondence.WD.IsSum V 0 U → ∀ s : ℂ,
      U.WeilDeligneLFactorInv (frob x) s = ∏ i, (V i).WeilDeligneLFactorInv (frob x) s ∧
      (dualWeilDeligne₂ U).WeilDeligneLFactorInv (frob x) s = ∏ i, (dualWeilDeligne₂ (V i)).WeilDeligneLFactorInv (frob x) s ∧
      U.eps L.ε (frob x) ψ s = ∏ i, (V i).eps L.ε (frob x) ψ s

abbrev Ovs (x : LocalCorrespondence.LF) : ValuationSubring x.K := x.v.adicCompletionIntegers x.F
abbrev Ov (x : LocalCorrespondence.LF) : Type := ↥(Ovs x)

def gammaFactorAtZero (L : LL) {x : LocalCorrespondence.LF} {n : ℕ} (ψ : AddChar x.K Circle) (V : LocalCorrespondence.WD x n) : ℂ :=
  V.eps L.ε (frob x) ψ 0 * V.WeilDeligneLFactorInv (frob x) 0 / (dualWeilDeligne₂ V).WeilDeligneLFactorInv (frob x) 1

def GamLoc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (L : LL) (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle)
    (η : x.Kˣ →* ℂˣ) (V : LocalCorrespondence.WD x 1) (ϖ : Ov x) (f : ℕ) (R : Type) [CommRing R] [Fintype R] [DecidableEq R]
    (e : Ov x →+* R) (ψR : AddChar R ℂ_[p]) (ηu : Rˣ → ℂ_[p]),
    V.N = 0 → (∀ w, V.ρ w = Matrix.diagonal fun _ => ((η (L.a x w) : ℂˣ) : ℂ)) →
    maximalIdeal (Ov x) = Ideal.span {ϖ} → 1 ≤ f →
    (∀ u : (Ov x)ˣ, (u : Ov x) - 1 ∈ maximalIdeal (Ov x) ^ f → η (Units.map (Ovs x).subtype.toMonoidHom u) = 1) →
    (f = 1 ∨ ∃ u : (Ov x)ˣ, (u : Ov x) - 1 ∈ maximalIdeal (Ov x) ^ (f - 1) ∧
      η (Units.map (Ovs x).subtype.toMonoidHom u) ≠ 1) →
    Continuous ψ → (∀ a : Ov x, ψ (a : x.K) = 1) → (∃ a : Ov x, ψ ((a : x.K) / (ϖ : x.K)) ≠ 1) →
    Function.Surjective e → RingHom.ker e = maximalIdeal (Ov x) ^ f →
    (∀ a : Ov x, ψR (e a) = ι ((ψ ((a : x.K) / (ϖ : x.K) ^ f) : Circle) : ℂ)) →
    (∀ u : (Ov x)ˣ, ηu (Units.map e.toMonoidHom u) = ι ((η (Units.map (Ovs x).subtype.toMonoidHom u) : ℂˣ) : ℂ)) →
    ∀ hϖ : (ϖ : x.K) ≠ 0,
    (dualWeilDeligne₂ V).WeilDeligneLFactorInv (frob x) 1 ≠ 0 →
      ι (gammaFactorAtZero L ψ V) = TameGammaFactor.gamTame (x.q) f ψR ηu (ι ((η (Units.mk0 (ϖ : x.K) hϖ) : ℂˣ) : ℂ))

end ArtinGalois.KatzComparisonSteps
