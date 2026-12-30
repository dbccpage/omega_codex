import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

def MackeyDiagonalEigenvector : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n), 1 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 →
    Irreducible β.charpoly → L.Has e ϖ ψ₀ β →
    ((∀ a : x.K, ‖a‖ ≤ 1 → D.ψ a = 1) ∧ ∃ a : x.K, ‖a‖ ≤ x.q ∧ D.ψ a ≠ 1) →
    ∃ (t : Fin n → x.Kˣ) (a : L.V), a ≠ 0 ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n), ‖((t i : x.K) / (t ⟨i.val + 1, hi⟩ : x.K))‖ = (x.q : ℝ) ^ e) ∧
      ∀ u : x.G n, (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) →
        (∀ i j, ‖(Matrix.diagonal (fun i => ((t i)⁻¹ : x.K)) * u.val * Matrix.diagonal (fun i => (t i : x.K))) i j‖ ≤ 1) →
        ∀ g : x.G n, g.val = Matrix.diagonal (fun i => ((t i)⁻¹ : x.K)) * u.val * Matrix.diagonal (fun i => (t i : x.K)) →
          L.ρ g a = (D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0) : ℂ) • a

def EllipticEpsilonConductor : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ)
  (σ : LocalCorrespondence.Irr x n) (τ₁ : LocalCorrespondence.Irr x 1), 2 ≤ n → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ → τ₁.IsCentralCharacter 1 →
    ((∀ b : x.K, ‖b‖ ≤ 1 → D.ψ b = 1) ∧ ∃ b : x.K, ‖b‖ ≤ x.q ∧ D.ψ b ≠ 1) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ, rankinSelbergGamma D σ τ₁ s = c * ((x.q : ℂ) ^ (-s)) ^ (e * n)
def EllipticUnramifiedSelfTwist : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (σ : LocalCorrespondence.Irr x n) (ϖ : x.Kˣ), 1 ≤ n → ArtinGalois.EllipticPrimeRank.Ell e σ → RamanujanSelberg.Unif x.v ϖ →
  ∃ χ : x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter χ ∧ IsPrimitiveRoot (χ ϖ : ℂ) n ∧ σ.IsDetCharacterTwist χ σ
def WeilDeligneClifford : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty →
  ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (ϖ : x.Kˣ), n.Prime → σ.SC → RamanujanSelberg.Unif x.v ϖ →
    (∃ χ : x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter χ ∧ IsPrimitiveRoot (χ ϖ : ℂ) n ∧ σ.IsDetCharacterTwist χ σ) →
    ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (χ' : LocalCorrespondence.WD y 1), j.deg = n ∧ y.q = x.q ^ n ∧
      (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') ∧ LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ') (rr x n σ)
def InducingCharacterRegular : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty → LocalCorrespondence.Natural a εf rr →
  ∀ (x y : LocalCorrespondence.LF) (n e : ℕ)
  (σ : LocalCorrespondence.Irr x n) (j : LocalCorrespondence.Ext x y) (χ : LocalCorrespondence.WD y 1) (ϖ : x.Kˣ), n.Prime → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ → j.deg = n →
    y.q = x.q ^ n → RamanujanSelberg.Unif x.v ϖ → (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') →
    LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) (rr x n σ) →
    ∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) ∧
      (∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1) ∧
      ∀ t : y.K ≃+* y.K, (∀ b, t (j.f b) = j.f b) → t ≠ RingEquiv.refl _ →
        ∃ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ (a y w' : y.K) = t (a y w) ∧
          χ.ρ w ≠ χ.ρ w'
def EllipticConductorAssembly : Prop := LocalCorrespondence.All → LocalCorrespondence.LocalDataNonempty → (∀ a ε r, LocalCorrespondence.Natural a ε r) → EllipticEpsilonConductor → EllipticUnramifiedSelfTwist → WeilDeligneClifford → InducingCharacterRegular → EllipticLevelIsSupercuspidal → EllipticParameterPrimeRank
def E2b : Prop := RankinSelbergFunctionalEquationOddRank → EllipticIsCompactInduction → EllipticLevelIsSupercuspidal → MackeyDiagonalEigenvector → WhittakerOrbitalStep → EllipticEpsilonConductor
def E2c : Prop := EllipticIsCompactInduction → EllipticUnramifiedSelfTwist
def E2e : Prop := EllipticEpsilonConductor → InducingCharacterRegular
def E2d : Prop := WeilDeligneClifford
def MackeyEigenvectorStatement : Prop := MackeyDiagonalEigenvector
end ArtinGalois.EllipticWhittakerLocal
