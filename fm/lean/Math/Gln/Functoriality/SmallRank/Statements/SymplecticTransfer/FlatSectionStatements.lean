import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) (𝔣 : Fam n v) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
def SectionIntegrandEquivariance : Prop := ∀ P (s : ℂ) f (Φ : SchwartzBruhatSpace n v), IsSec M P s f →
  (∀ x, wPhi M Φ f (M.pr x) = (M.ω x Φ).1 (eA n _) * f x 1) ∧ FSmooth (wPhi M Φ f) ∧
  (∀ a x, wPhi M Φ f (mS a * M.pr x) =
    (‖a.val.det‖ : ℂ) ^ (s + 1 + n / 2) * (M.ω x Φ).1 (eA n _ ᵥ* a.val) * f x a) ∧
  ((∀ x u a, UniT u → f x (u * a) = (ψ (supA u.val) : ℂ) * f x a) →
    ∀ y ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ g, wPhi M Φ f (y * g) = (ψ (genericCharacterArg 2⁻¹ y) : ℂ) * wPhi M Φ f g)
def StFlat : Prop :=
  (∀ z₀, ∀ ξ ∈ 𝔣.InducedFamilySpace z₀, ∃ ξ', 𝔣.Flat ξ' ∧ ξ' z₀ = ξ) ∧
  (∀ ξ, 𝔣.Flat ξ → (∀ z (s : ℂ) g, ξ (fun i => z i + s) g = (‖g.val.det‖ : ℂ) ^ s • ξ z g) ∧
    IsOpen {h | ∀ z, rt h (ξ z) = ξ z} ∧
    ∀ a, ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ) (η : Fin m → 𝔣.Z → 𝔣.Fn),
      (∀ l, LocalFactorsTheory.Laurent (qv v) (ρ l) ∧ 𝔣.Flat (η l)) ∧ ∀ z, rt a (ξ z) = ∑ l, ρ l z • η l z) ∧
  (∀ du z f, f ∈ SectionSpace M 𝔣 du z ↔ IsInducedSection M 𝔣 du z f) ∧
  (∀ du z₀ f, IsInducedSection M 𝔣 du z₀ f → (∀ x, IsInducedSection M 𝔣 du z₀ (rt x f)) ∧ ∃ f', FlatSec M 𝔣 du f' ∧ f' z₀ = f) ∧
  (∀ du f f' z₀, FlatSec M 𝔣 du f → FlatSec M 𝔣 du f' → f z₀ = f' z₀ → f = f') ∧
  (∀ du f, FlatSec M 𝔣 du f → IsOpen {k : M.K' | ∀ z x, f z (x * M.s k) = f z x} ∧
    ∀ x, ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn),
      (∀ l, LocalFactorsTheory.Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 du (f' l)) ∧ ∀ z, rt x (f z) = ∑ l, ρ l z • f' l z) ∧
  ∀ Λ, 𝔣.Jac ψ Λ → (∀ du z f, IsInducedSection M 𝔣 du z f → IsSec M ⊤ 0 (wh M 𝔣 Λ du z f) ∧ ∀ x u a, UniT u →
      wh M 𝔣 Λ du z f x (u * a) = (ψ (supA u.val) : ℂ) * wh M 𝔣 Λ du z f x a) ∧
    ∀ du f, FlatSec M 𝔣 du f → ∀ x a, LocalFactorsTheory.Laurent (qv v) fun z => Λ z (rt a (f z x))
def StOpen : Prop := ∀ ξ, 𝔣.Flat ξ → ∃ f, FlatSec M 𝔣 true f ∧
  (∀ z b, (IsIntegralMatrix₃ v b.1 → f z ((w0 M)⁻¹ * M.nt b) = ξ z) ∧ (¬ IsIntegralMatrix₃ v b.1 → f z ((w0 M)⁻¹ * M.nt b) = 0)) ∧
  ∀ z x, f z x ≠ 0 → ∃ a b β, M.pr x = mS a * nS b * wSp n _ * nS β
def StSph : Prop := OddUnram v ψ →
  (∀ (s : ℂ) (W : GL (Fin n) (Fv F v) → ℂ), (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) →
    ∃! f, IsSec M ⊤ s f ∧ f 1 = W ∧ ∀ x k, f (x * M.s k) = f x) ∧
  ∀ 𝔣 : Fam n v, 𝔣.Unr → InAdm 𝔣 → (∃ χ, 𝔣.IsSat χ ∧ ∀ i, ‖χ i‖ = 1) ∧
    ∃ ξ, 𝔣.Flat ξ ∧ (∀ z, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (ξ z) = ξ z) ∧ ξ 0 ≠ 0 ∧
      (∀ z, ∀ η ∈ 𝔣.InducedFamilySpace z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k η = η) → ∃ c : ℂ, η = c • ξ z) ∧
      ∀ du, ∃ f, FlatSec M 𝔣 du f ∧ ∀ z, f z 1 = ξ z ∧ ∀ x k, f z (x * M.s k) = f z x
def δBh (n : ℕ) (v : Pl F) (μ : Fin n → ℤ) : ℝ := δinv n v μ ^ (-1 / 2 : ℝ)
def JacquetExponentBoundSp (θ : ℝ) : Prop := ∀ i lam, 1 ≤ i → i ≤ n →
  JacEig 𝒲 (unipotentRadicalSp (maximalParabolicWeight n i) _) (mS (tμ n v (om n i))) lam → ‖lam‖ ≤ δBh n v (om n i) * qv v ^ (i * θ)
def sgn (du : Bool) (z : 𝔣.Z) : 𝔣.Z := if du then -z else z
def cumulativeExponent {n : ℕ} (c : ℕ) (a : Fin n → ℕ) : Fin n → ℤ := fun j => ∑ i ∈ Finset.Ici j, ((a i : ℤ) - c)
def StMatG (ψ : AddChar (Fv F v) Circle) : Prop := ∀ θ, IsWhittakerModel₂ ψ 𝒲 → JacquetExponentBoundSp 𝒲 θ → ∀ W ∈ 𝒲,
  ∃ c0 : ℕ, ∀ c ≥ c0, ∃ (D : ℕ) (U : Fin n → Matrix (Fin D) (Fin D) ℂ) (l : Fin D → ℂ)
    (u : Kv n v → Fin D → ℂ), IsLocallyConstant u ∧
    (∀ i, ∀ e ∈ spectrum ℂ (U i), ‖e‖ ≤ δBh n v (om n (i + 1)) * qv v ^ (((i : ℕ) + 1 : ℝ) * θ)) ∧
    ∀ k : Kv n v, (∀ a, W (mS (tμ n v (cumulativeExponent c a)) * k.1) = l ⬝ᵥ (List.ofFn fun i => U i ^ a i).prod *ᵥ u k) ∧
      ∀ μ, (∀ a, μ ≠ cumulativeExponent c a) → W (mS (tμ n v μ) * k.1) = 0
def StMatGL (ψ : AddChar (Fv F v) Circle) : Prop := InAdm 𝔣 → InExpGL 𝔣 → ∀ Λ, 𝔣.Jac ψ Λ → ∀ du ξ,
  𝔣.Flat ξ → ∃ c0 : ℕ, ∀ c ≥ c0, ∃ (D : ℕ) (U : Fin n → 𝔣.Z → Matrix (Fin D) (Fin D) ℂ)
    (l : 𝔣.Z → Fin D → ℂ) (u : IntegralGLSubgroup v (Fin n) → 𝔣.Z → Fin D → ℂ), IsLocallyConstant u ∧
    (∀ i j j', LocalFactorsTheory.Laurent (qv v) fun z => U i z j j') ∧ (∀ j, LocalFactorsTheory.Laurent (qv v) fun z => l z j) ∧
    (∀ k j, LocalFactorsTheory.Laurent (qv v) fun z => u k z j) ∧
    (∀ i z, ∀ e ∈ spectrum ℂ (U i z), ∃ I : Finset (Fin n), I.card = i + 1 ∧
      ‖e‖ ≤ δnh v (om n (i + 1)) * qv v ^ (-∑ a ∈ I, (sgn 𝔣 du z (𝔣.β.blk a)).re)) ∧
    ∀ z (k : IntegralGLSubgroup v (Fin n)), (∀ a, Λ z (rt (signedDualTwist du (tμ n v (cumulativeExponent c a) * k.1)) (ξ z)) =
        l z ⬝ᵥ (List.ofFn fun i => U i z ^ a i).prod *ᵥ u k z) ∧
      ∀ μ, Λ z (rt (signedDualTwist du (tμ n v μ * k.1)) (ξ z)) ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) (𝔣 : Fam n v) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
def VectorSectionZeta (Λ : 𝔣.Lam) (du : Bool) (W : Sp n (Fv F v) → ℂ) (Φ : SchwartzBruhatSpace n v) (f : 𝔣.Z → M.G → 𝔣.Fn)
    (z : 𝔣.Z) : ℂ := Zeta M W Φ (wh M 𝔣 Λ du z (f z))
def IsGamma (Λ : 𝔣.Lam) (a b : 𝔣.Z → ℂ) : Prop := LocalFactorsTheory.Laurent (qv v) a ∧ LocalFactorsTheory.Laurent (qv v) b ∧
  NonzeroOnDiagonalLines a ∧ NonzeroOnDiagonalLines b ∧ ∃ η > 0, ∀ W ∈ 𝒲, ∀ Φ f D m (ρ : Fin m → 𝔣.Z → ℂ) f', FlatSec M 𝔣 false f →
    IsIntertwiningExpansion M 𝔣 Λ false f D ρ f' → ∀ z : 𝔣.Z, (∀ i, |(z i).re| < η) →
      b z * ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (f' l) z = a z * D z * VectorSectionZeta M 𝔣 Λ false W Φ f z
def WhittakerBoundSp (ψ : AddChar (Fv F v) Circle) : Prop := ∀ θ, IsWhittakerModel₂ ψ 𝒲 →
  JacquetExponentBoundSp 𝒲 θ → ∀ W ∈ 𝒲, ∃ (C : ℝ) (c : ℤ) (D : ℕ), ∀ μ, ∀ k ∈ Kv n v,
    (W (mS (tμ n v μ) * k) ≠ 0 → -c ≤ lastZ μ ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i) ∧
    ‖W (mS (tμ n v μ) * k)‖ ≤ C * δBh n v μ * qv v ^ (θ * ∑ i, (μ i : ℝ)) * (1 + ∑ i, |(μ i : ℝ)|) ^ D
def WhittakerBoundGL (ψ : AddChar (Fv F v) Circle) : Prop := InAdm 𝔣 → InExpGL 𝔣 →
  ∀ Λ, 𝔣.Jac ψ Λ → ∀ du ξ, 𝔣.Flat ξ → ∀ X : ℝ, ∃ (C : ℝ) (c : ℤ) (D : ℕ), ∀ z : 𝔣.Z,
    (∀ i, |(z i).re| ≤ X) → ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n),
    (Λ z (rt (signedDualTwist du (tμ n v μ * k)) (ξ z)) ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i) ∧
    ∃ π : Equiv.Perm (Fin n), ‖Λ z (rt (signedDualTwist du (tμ n v μ * k)) (ξ z))‖ ≤ C * δnh v μ *
      qv v ^ (-∑ i, μ i * (sgn 𝔣 du z (𝔣.β.blk (π i))).re) * (1 + ∑ i, |(μ i : ℝ)|) ^ D
def LocalZetaRationality : Prop := ∀ θ, 0 ≤ θ → IsWhittakerModel₂ ψ 𝒲 → JacquetExponentBoundSp 𝒲 θ → InAdm 𝔣 → InExpGL 𝔣 →
  ∀ Λ, 𝔣.Jac ψ Λ → ∀ du, ∀ W ∈ 𝒲, ∀ Φ f, FlatSec M 𝔣 du f →
    (∀ z, sgn 𝔣 du z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ →
      iwasawaLOneNorm n v (fun g => W g * wPhi M Φ (wh M 𝔣 Λ du z (f z)) g) < ⊤) ∧
    ContinuousOn (fun z => VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z)) (LocalFactorsTheory.shiftedOrthantTubeDomain _ θ) ∧
    ∃ P Q : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) P ∧ LocalFactorsTheory.Laurent (qv v) Q ∧ ∀ z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ,
      Q z ≠ 0 ∧ VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z) * Q z = P z
def ZetaIntegralSphericalSection : Prop := ∀ θ, 0 ≤ θ → OddUnram v ψ → InSchurBd n → IsWhittakerModel₂ ψ 𝒲 → JacquetExponentBoundSp 𝒲 θ →
  ∀ χ : 𝔣.Z, (∀ i, ‖χ i‖ = 1) → ∀ (W' : 𝔣.Z → GL (Fin n) (Fv F v) → ℂ) (f : 𝔣.Z → M.G → GL (Fin n) (Fv F v) → ℂ),
  (∀ z, IsCasselmanShalika ψ (𝔣.y χ z) (W' z) ∧ IsSph M (W' z) (f z)) → ∀ W ∈ 𝒲, ∀ Φ,
    (∀ z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ, iwasawaLOneNorm n v (fun g => W g * wPhi M Φ (f z) g) < ⊤) ∧
    ContinuousOn (fun z => Zeta M W Φ (f z)) (LocalFactorsTheory.shiftedOrthantTubeDomain _ θ)
def DualCasselmanShalikaLaurent (ψ : AddChar (Fv F v) Circle) : Prop := OddUnram v ψ → InSchurDual n →
  (∀ y W, (∀ i, y i ≠ 0) → IsCasselmanShalika (n := n) ψ y W → IsNormalizedSphericalGL W ∧ IsCasselmanShalika ψ (fun i => (y i)⁻¹) (dualWhittaker₂ W)) ∧
  ∀ (χ : 𝔣.Z) (W' : 𝔣.Z → GL (Fin n) (Fv F v) → ℂ), (∀ i, χ i ≠ 0) → (∀ z, IsCasselmanShalika ψ (𝔣.y χ z) (W' z)) →
    (∀ a, LocalFactorsTheory.Laurent (qv v) fun z => W' z a) ∧
    ∀ z (s : ℂ) a, W' (fun i => z i + s) a = (‖a.val.det‖ : ℂ) ^ s * W' z a
def LocalZetaConstantNonzero : Prop := IsWhittakerModel₂ ψ 𝒲 → KirillovModelInduced 𝔣 ψ → ∀ Λ, 𝔣.Jac ψ Λ → ∀ du (z₀ : 𝔣.Z),
  ∃ W ∈ 𝒲, ∃ Φ f c, FlatSec M 𝔣 du f ∧ c ≠ 0 ∧ ∀ s : ℂ, VectorSectionZeta M 𝔣 Λ du W Φ f (fun i => z₀ i + s) = c
def IsCasselmanShalikaSp (t : Fin n → ℂˣ) (W : Sp n (Fv F v) → ℂ) : Prop := ∀ μ, W (mS (tμ n v μ)) =
  if Antitone μ ∧ 0 ≤ lastZ μ then (δBh n v μ : ℂ) * oddOrthogonalCharacter μ (soEig t) else 0
def UnramifiedZetaComputation : Prop := OddUnram v ψ → InHowe n → InSchurBd n → IsWhittakerModel₂ ψ 𝒲 → ∀ W ∈ 𝒲, IsNormalizedSphericalSp W →
  ∀ t y W' f (Φ : SchwartzBruhatSpace n v), IsCasselmanShalikaSp t W → IsCasselmanShalika ψ y W' → (∀ i, y i ≠ 0) → IsSph M W' f → Φ.1 = integralVectorIndicator n v →
  (∀ a i, ‖soEig t a * y i‖ < qv v ^ (1 / 2 : ℝ)) →
  Zeta M W Φ f * ∏ a, ∏ i, (1 - soEig t a * y i * (qv v : ℂ) ^ (-1 / 2 : ℂ)) = iSym y (qv v : ℂ)⁻¹
def LocalGammaFactorStatement : Prop := ∀ θ, 0 ≤ θ → θ < 1 / 2 → IsWhittakerModel₂ ψ 𝒲 → JacquetExponentBoundSp 𝒲 θ → InAdm 𝔣 →
  InExpGL 𝔣 → KirillovModelInduced 𝔣 ψ → InRat M 𝔣 → InInv2 M 𝔣 → InIrr M 𝔣 → SunFourierJacobiUniqueness M 𝔣 →
  ∀ Λ, 𝔣.Jac ψ Λ → ∃ a b, IsGamma M 𝔣 𝒲 Λ a b
def SecAll : Prop := SectionIntegrandEquivariance M ∧ StSph M ∧ ∀ 𝔣 : Fam n v, StFlat M 𝔣 ∧ StOpen M 𝔣 ∧ ∀ 𝒲, LocalZetaConstantNonzero M 𝔣 𝒲
def MatAll (n : ℕ) (ψ : AddChar (Fv F v) Circle) : Prop :=
  (∀ 𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ), StMatG 𝒲 ψ ∧ WhittakerBoundSp 𝒲 ψ) ∧
  ∀ 𝔣 : Fam n v, StMatGL 𝔣 ψ ∧ WhittakerBoundGL 𝔣 ψ
def LocalZetaProperties : Prop := ∀ 𝔣 : Fam n v, DualCasselmanShalikaLaurent 𝔣 ψ ∧ (InAdm 𝔣 → GindikinKarpelevichFactorisation M 𝔣 → UnramifiedIntertwiningFormula M 𝔣) ∧
  ∀ 𝒲, LocalZetaRationality M 𝔣 𝒲 ∧ ZetaIntegralSphericalSection M 𝔣 𝒲 ∧ UnramifiedZetaComputation M 𝒲
def GamAll : Prop := ∀ (𝔣 : Fam n v) 𝒲, LocalGammaFactorStatement M 𝔣 𝒲
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n)
def InExpG : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, ∃ θ < (1 / 2 : ℝ), JacquetExponentBoundSp (𝒲 v) θ
def CasselmanShalikaSp : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, OddUnram v.1 (ψ.loc v) →
  ∀ W ∈ 𝒲 v, IsNormalizedSphericalSp W → ∃ t, IsCasselmanShalikaSp t W ∧ ∀ (𝔣 : Fam n v.1) χ, 𝔣.Unr → 𝔣.IsSat χ → ∀ i (x : ℂ),
    (ℒ v (𝒲 v) 𝔣.β i (𝔣.δ i)).P.eval x = ∏ a, (1 - soEig t a * χ i * x) ∧
    (ℒ v (𝒲 v) 𝔣.β i (𝔣.δ i)).Pd.eval x = ∏ a, (1 - soEig t a * (χ i)⁻¹ * x)
def InputsLoc : Prop := InHowe n ∧ InSchurBd n ∧ InSchurDual n ∧ InExpG ψ m σ0 ∧ CasselmanShalikaSp ψ m σ0 ℒ ∧ ∀ v : Pf F S0,
  IwasawaDecompositionMeasure n v.1 ∧ ∀ 𝔣 : Fam n v.1, InJac 𝔣 (ψ.loc v) ∧ InAdm 𝔣 ∧ InExpGL 𝔣 ∧ KirillovModelInduced 𝔣 (ψ.loc v) ∧
    CasselmanShalikaGL 𝔣 (ψ.loc v) ∧ InRat (M v) 𝔣 ∧ InInv2 (M v) 𝔣 ∧ InIrr (M v) 𝔣 ∧ SunFourierJacobiUniqueness (M v) 𝔣 ∧ GindikinKarpelevichFactorisation (M v) 𝔣
def gN {v : Pf F S0} (𝒲 : Submodule ℂ (Sp n (Fv F v.1) → ℂ)) (𝔣 : Fam n v.1) (z : 𝔣.Z) : ℂ :=
  eps ℒ 𝒲 𝔣 (fun i => z i + 1 / 2) * iL ℒ 𝒲 𝔣 fun i => z i + 1 / 2
def gD {v : Pf F S0} (𝒲 : Submodule ℂ (Sp n (Fv F v.1) → ℂ)) (𝔣 : Fam n v.1) (z : 𝔣.Z) : ℂ :=
  iLd ℒ 𝒲 𝔣 fun i => 1 / 2 - z i
def GammaRatioProportional : Prop := ∀ σ 𝒲 σ' 𝒲', InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → InT ψ m σ0 σ' → IsComp ψ m σ' 𝒲' →
  ∃ c : Pf F S0 → ℂ, (∀ v, c v ≠ 0) ∧ (∀ v, OddUnram v.1 (ψ.loc v) → (∃ W ∈ 𝒲 v, IsNormalizedSphericalSp W) →
    (∃ W ∈ 𝒲' v, IsNormalizedSphericalSp W) → c v = 1) ∧ ∏ᶠ v, c v = 1 ∧
  ∀ v (𝔣 : Fam n v.1) Λ a b a' b', 𝔣.Jac (ψ.loc v) Λ → IsGamma (M v) 𝔣 (𝒲 v) Λ a b →
    IsGamma (M v) 𝔣 (𝒲' v) Λ a' b' → ∀ z, a z * gD ℒ (𝒲 v) 𝔣 z * (b' z * gN ℒ (𝒲' v) 𝔣 z) =
      c v * (a' z * gD ℒ (𝒲' v) 𝔣 z) * (b z * gN ℒ (𝒲 v) 𝔣 z)
def HasLocalFunctionalEquation (c : WMs S0 n → Pf F S0 → ℂ) (v : Pf F S0) (𝔣 : Fam n v.1) (Λ : 𝔣.Lam)
    (cn cd : 𝔣.Z → ℂ) : Prop := LocalFactorsTheory.Laurent (qv v.1) cn ∧ LocalFactorsTheory.Laurent (qv v.1) cd ∧ NonzeroOnDiagonalLines cn ∧ NonzeroOnDiagonalLines cd ∧
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → c 𝒲 v ≠ 0 ∧ ∃ a b, IsGamma (M v) 𝔣 (𝒲 v) Λ a b ∧
    ∀ z, cn z * a z * gD ℒ (𝒲 v) 𝔣 z = c 𝒲 v * (cd z * b z * gN ℒ (𝒲 v) 𝔣 z)
def SymmetricSquareGammaIdentity : Prop := GammaRatioProportional ψ m σ0 ℒ M →
  ∃ (c : WMs S0 n → Pf F S0 → ℂ) (S : Finset (Pf F S0)),
    (∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → (∀ᶠ v in cofinite, c 𝒲 v = 1) ∧ ∏ᶠ v, c 𝒲 v = 1) ∧
    ∀ v (𝔣 : Fam n v.1) Λ, 𝔣.Jac (ψ.loc v) Λ → ∃ cn cd, HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd ∧
      (v ∉ S → 𝔣.Good (ψ.loc v) → ∀ χ, 𝔣.IsSat χ → ∀ z, cn z = iSym (𝔣.y χ z) 1 ∧
        cd z = iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹)
def RamifiedSectionOnLine : Prop := ∀ c v (𝔣 : Fam n v.1) Λ cn cd,
  𝔣.Jac (ψ.loc v) Λ → HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd → ∀ f, FlatSec (M v) 𝔣 false f → ∀ z₀ : 𝔣.Z,
  ∃ (p : ℂ → ℂ) (k : ℕ) (e : Fin k → ℂ → ℂ) (f' : Fin k → 𝔣.Z → (M v).G → 𝔣.Fn),
    LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) p ∧ p ≠ 0 ∧ (∀ l, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) (e l) ∧ FlatSec (M v) 𝔣 true (f' l)) ∧
    ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ Φ, ∃ R, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) R ∧
      ∀ s : ℂ, let z : 𝔣.Z := fun i => z₀ i + s
      ((∀ i, 0 ≤ (z i).re) → p s * VectorSectionZeta (M v) 𝔣 Λ false W Φ f z *
        iL ℒ (𝒲 v) 𝔣 (fun i => z i + 1 / 2) = R s) ∧
      ((∀ i, (z i).re ≤ 0) → (∑ l, e l s * VectorSectionZeta (M v) 𝔣 Λ true W Φ (f' l) z) * gD ℒ (𝒲 v) 𝔣 z =
        c 𝒲 v * eps ℒ (𝒲 v) 𝔣 (fun i => z i + 1 / 2) * R s)
def RamifiedSectionDualSide : Prop := ∀ c v (𝔣 : Fam n v.1) Λ cn cd, 𝔣.Jac (ψ.loc v) Λ → HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd →
  ∀ D, ∃ e p' : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v.1) e ∧ LocalFactorsTheory.Laurent (qv v.1) p' ∧ NonzeroOnDiagonalLines e ∧
    ∀ f' k (ρ : Fin k → 𝔣.Z → ℂ) f, FlatSec (M v) 𝔣 true f' → IsIntertwiningExpansion (M v) 𝔣 Λ true f' D ρ f →
    ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ Φ, ∃ R, LocalFactorsTheory.Laurent (qv v.1) R ∧ ∀ z : 𝔣.Z,
      ((∀ i, 0 ≤ (z i).re) → e z * (∑ l, ρ l z * VectorSectionZeta (M v) 𝔣 Λ false W Φ (f l) z) *
        iL ℒ (𝒲 v) 𝔣 (fun i => z i + 1 / 2) = R z) ∧
      ((∀ i, (z i).re ≤ 0) → p' z * VectorSectionZeta (M v) 𝔣 Λ true W Φ f' z * gD ℒ (𝒲 v) 𝔣 z =
        c 𝒲 v * eps ℒ (𝒲 v) 𝔣 (fun i => z i + 1 / 2) * R z)
def UnramifiedSectionNormalisation : Prop := ∀ c v (𝔣 : Fam n v.1) Λ χ,
  𝔣.Jac (ψ.loc v) Λ → 𝔣.Good (ψ.loc v) → 𝔣.IsSat χ → HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ
    (fun z => iSym (𝔣.y χ z) 1) (fun z => iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹) →
  ∀ (W' : 𝔣.Z → GL (Fin n) (Fv F v.1) → ℂ) (f f' : 𝔣.Z → (M v).G → GL (Fin n) (Fv F v.1) → ℂ),
  (∀ z, IsCasselmanShalika (ψ.loc v) (𝔣.y χ z) (W' z) ∧ IsSph (M v) (W' z) (f z) ∧
    IsSph (M v) (dualWhittaker₂ (W' z)) (f' z)) →
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ Φ, ∃ R, LocalFactorsTheory.Laurent (qv v.1) R ∧ ∀ z : 𝔣.Z,
    ((∀ i, 0 ≤ (z i).re) → (iSym (𝔣.y χ z) (qv v.1 : ℂ)⁻¹)⁻¹ * Zeta (M v) W Φ (f z) *
      iL ℒ (𝒲 v) 𝔣 (fun i => z i + 1 / 2) = R z) ∧
    ((∀ i, (z i).re ≤ 0) → (iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹)⁻¹ * Zeta (M v) W Φ (f' z) *
      gD ℒ (𝒲 v) 𝔣 z = c 𝒲 v * eps ℒ (𝒲 v) 𝔣 (fun i => z i + 1 / 2) * R z)
def LocAll : Prop := ∀ v, SecAll (M v) ∧ MatAll n (ψ.loc v) ∧ LocalZetaProperties (M v) ∧ GamAll (M v)
def ForAllPlaces (Q : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (ψ : AddChar (Fv F v) Circle),
    Mp n v ψ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F)
  (ψ : AddChar (Fv F v) Circle) (M : Mp n v ψ), 1 ≤ n → Continuous ψ → ψ ≠ 1 → IwasawaDecompositionMeasure n v → Q F n v ψ M
def AllGl (Q : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n), Sigma0 F S0 n κ → LT S0 n → Mps ψ n → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n), 1 ≤ n →
    InputsLoc ψ m σ0 ℒ M → LBasic ψ m σ0 ℒ → Q F S0 n κ ψ m σ0 ℒ M
def SectionObligation : Prop := ForAllPlaces fun _ _ _ _ _ _ M => SecAll M
def MatrixObligation : Prop := ForAllPlaces fun _ _ _ n _ ψ M => SecAll M → MatAll n ψ
def LocalZetaObligation : Prop := ForAllPlaces fun _ _ _ n _ ψ M => SecAll M → MatAll n ψ → LocalZetaProperties M
def GammaFactorObligation : Prop := ForAllPlaces fun _ _ _ _ _ _ M => SecAll M → LocalZetaProperties M → GamAll M
def SectionNormalisationObligation : Prop := AllGl fun _ _ _ _ _ _ _ ψ m σ0 ℒ M => LocAll ψ M →
  SymmetricSquareGammaIdentity ψ m σ0 ℒ M ∧ UnramifiedSectionNormalisation ψ m σ0 ℒ M ∧ RamifiedSectionDualSide ψ m σ0 ℒ M
def AdmissibleSectionObligation : Prop := AllGl fun F _ _ _ S0 n _ ψ m σ0 ℒ M => LocAll ψ M → SymmetricSquareGammaIdentity ψ m σ0 ℒ M →
  UnramifiedSectionNormalisation ψ m σ0 ℒ M → RamifiedSectionDualSide ψ m σ0 ℒ M → GammaRatioProportional ψ m σ0 ℒ M →
  ∀ (b0 : ℝ) (φ : Datum F S0 n b0), Nonempty (LocalPack ψ m σ0 ℒ φ M)
def LocalTierStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
  (b0 κ : ℝ) (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n)
  (φ : Datum F S0 n b0), InputsLoc ψ m σ0 ℒ M → LBasic ψ m σ0 ℒ → GammaRatioProportional ψ m σ0 ℒ M → 1 ≤ n →
  Nonempty (LocalPack ψ m σ0 ℒ φ M)
theorem localTierStatement_of (h1 : SectionObligation) (h2 : MatrixObligation) (h3 : LocalZetaObligation) (h4 : GammaFactorObligation) (h5 : SectionNormalisationObligation) (h6 : AdmissibleSectionObligation) : LocalTierStatement := by
  intro F _ _ _ S0 n b0 κ ψ m σ0 ℒ M φ I hb h31 hn
  have hl : LocAll ψ M := fun v => by
    have iw := (I.2.2.2.2.2 v).1
    have a := h1 F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw
    have b := h2 F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a
    have c := h3 F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a b
    exact ⟨a, b, c, h4 F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a c⟩
  obtain ⟨x, y, z⟩ := h5 F S0 n κ ψ m σ0 ℒ M hn I hb hl
  exact h6 F S0 n κ ψ m σ0 ℒ M hn I hb hl x y z h31 b0 φ
end SymplecticTransfer
end
end
