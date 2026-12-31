import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AutomorphyTheorems
import Mathlib.GroupTheory.Transfer
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
def Plus (F k : Fld) : Prop := FiniteDimensional ℚ k ∧ (IsTotallyReal k ∨ IsCMField k) ∧
  ∀ a, a ∈ F ↔ a ∈ k ∧ ∀ φ : Qb →+* ℂ, (starRingEnd ℂ) (φ a) = φ a
def IsChr (H : Subgroup G) (μ : G → Ql l) : Prop := IsHom H μ ∧ μ 1 = 1 ∧ ContinuousOn μ H
def PolAt {A : Type} [Field A] (k : Fld) (r : Rep n A) (μ : G → A) (c : G) (e : A) : Prop :=
  (e = 1 ∨ e = -1) ∧ (IsCMField k → e = -μ c) ∧ ∃ J : Matrix (Fin n) (Fin n) A, Jᵀ = e • J ∧ J.det ≠ 0 ∧
    ∀ g ∈ Gal k, (r g).valᵀ * J * (r (c * g * c)).val = μ g • J
def IsPolarizedPair {A : Type} [Field A] (k : Fld) (r : Rep n A) (μ : G → A) : Prop := ∃ c e, IsCx c ∧ PolAt k r μ c e
def IsTotallyOddPolarized (k : Fld) (r : Rep n (Ql l)) (μ : G → Ql l) : Prop := ∀ c, IsCx c → PolAt k r μ c 1
def IsCyclotomicPowerModTwoUpToFinite (F : Fld) (μ : G → Ql l) (m : ℤ) : Prop := ∃ (a : ℤ) (N : Fld), FiniteDimensional ℚ N ∧
  ∀ g ∈ Gal F ⊓ Gal N, μ g = eps l g ^ (m + 2 * a)
section
variable {F k : Fld} [NumberField F] [NumberField k]
def IsNormPullback (χ : Hecke F) (χ' : Hecke k) : Prop := ∀ P hP (a : (ptk F P hP).Kˣ) (b : (ptk k P hP).Kˣ),
  (a : (ptk F P hP).K) = (ptk F P hP).nm (ptk k P hP) b → χ'.loc _ b = χ.loc _ a
def IsGaloisCharacterOfHecke (ι : Ql l ≃+* ℂ) (χ : Hecke F) (ν : G → Ql l) : Prop := IsChr (Gal F) ν ∧
  ∀ P hP, (l : Zb) ∉ P → ∀ w : (ptk F P hP).W, ι (ν w) = χ.loc _ (weilReciprocityMap (ptk F P hP) w)
def CuspRepIso (π π' : Cusp k (Fin n)) : Prop := ∃ e : π.1 ≃ₗ[ℂ] π'.1,
  ∀ g (φ ψ : π.1), ψ.1 = SymplecticTransfer.rt g φ.1 → (e ψ).1 = SymplecticTransfer.rt g (e φ).1
end
def FC.cc (π : FC n) : Cusp π.k (Fin n) :=
  if h : IsCMField π.k then π.π.cj (IsCMField.complexConj π.k).toRingEquiv else π.π
def IsConjugateDualPair (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) : Prop := Plus F π.k ∧
  (∀ v v', χ.re v (-1) = χ.re v' (-1)) ∧ ∃ χ', IsNormPullback χ χ' ∧ CuspRepIso π.cc (π.π.dual.tw χ')
def IsPolarizedPair₂ (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) : Prop := IsConjugateDualPair π F χ ∧ (IsCMField π.k →
  (∀ v, χ.re v (-1) = (-1) ^ n) ∧ ∃ a : ℤ, ∀ x, ‖(χ.χ x : ℂ)‖ = abI x ^ (2 * a))
structure IsGal0 (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) : Prop where
  rep : IsRep (Gal π.k) r
  ss : IsSemisimpleOn₂ (Gal π.k) (gen r)
  ne : ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP
  pure : ∃ w : ℤ, ∀ P hP, (l : Zb) ∉ P → ∀ a ∈ π.normalizedTwistParameter P hP, a.2 = -(w : ℝ) / 2
  dR : ∀ a, π.π.Wt a → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights n l π.k P r (htOf ι a)
  iw : ∀ P hP, (l : Zb) ∈ P → Fixes (π.loc P hP) (Iw _ n) → WDl ι (π.pt P hP) r (π.normalizedTwistParameter P hP) ∧
    PadicHodge.sst n l π.k P r ∧ ((π.loc P hP).Sph → PadicHodge.cris n l π.k P r)
def PolarizedGaloisRepExistenceWtDivFour : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι,
  0 < n → π.π.IsRegularAlgebraic → IsPolarizedPair₂ π F χ → ∃ ρ ν, IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    IsTotallyOddPolarized π.k (gen ρ) fun g => eps l g ^ (1 - (n : ℤ)) * ν g
def IsShinRegular {K : Type} [Field K] (a : (K →+* ℂ) → Fin n → ℤ) : Prop := Odd n ∨
  (Even n ∧ ∃ τ, ∃ i j : Fin n, Even i.val ∧ j.val = i.val + 1 ∧ a τ j < a τ i)
def B2' : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι a,
  0 < n → π.π.Wt a → IsShinRegular a → IsConjugateDualPair π F χ → ∃ ρ : Rep n (Ol l), IsRep (Gal π.k) ρ ∧
    IsSemisimpleOn₂ (Gal π.k) (gen ρ) ∧ ∀ P hP,
      ((l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen ρ g).val) = π.normalizedTwistParameter P hP) ∧
      ((l : Zb) ∈ P → WDl ι (π.pt P hP) ρ (π.normalizedTwistParameter P hP))
def PA (F : Fld) (π : FC n) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (μ : G → Ql l) : Prop :=
  ∃ (_ : NumberField F) (χ : Hecke F) (ν : G → Ql l), π.π.IsRegularAlgebraic ∧ IsPolarizedPair₂ π F χ ∧ IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    ∀ g ∈ Gal F, μ g = eps l g ^ (1 - (n : ℤ)) * ν g
def Aut' (F k : Fld) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) (μ : G → Ql l) : Prop :=
  ∃ (π : FC n) (ρ : Rep n (Ol l)), π.k = k ∧ PA F π ι ρ μ ∧ Iso (Gal k) R (gen ρ)
def IsAlgebraicGaloisRep (k : Fld) (R : Rep n (Ol l)) : Prop := UnrAE k (gen R) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights n l k P R M
def IsTransferComposite (F k : Fld) (ψ : G → (Ol l)ˣ) (φ : G → Ql l) : Prop :=
  ∃ (_ : ((Gal k).subgroupOf (Gal F)).FiniteIndex) (ψ' : (Gal k).subgroupOf (Gal F) →* (Ol l)ˣ),
    (∀ g, ψ' g = ψ g) ∧ ∀ g : Gal F, φ g = ((MonoidHom.transfer ψ' g : (Ol l)ˣ) : Ol l)
def PolarizedAutomorphyTwist : Prop := ∀ (n : ℕ) (F k : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)) (μ φ : G → Ql l)
  (ψ : G → (Ol l)ˣ), 0 < n → Plus F k → IsRep (Gal k) R → IsChr (Gal F) μ → IsPolarizedPair k (gen R) μ →
  IsRep (Gal k) (TensorProductLifting.dg (n := 1) fun _ => ψ) → IsAlgebraicGaloisRep k (TensorProductLifting.dg (n := 1) fun _ => ψ) →
  (IsCMField k → IsTransferComposite F k ψ φ ∧ IsCyclotomicPowerModTwoUpToFinite F φ 0) →
  (IsTotallyReal k → ∀ g ∈ Gal k, φ g = ((ψ g : Ol l) : Ql l) ^ 2) →
  (Aut' F k ι (gen R) μ ↔ Aut' F k ι (gen (TensorProductLifting.tw R ψ)) (μ * φ))
def PolarizedAutomorphySolubleBaseChange : Prop := ∀ (n : ℕ) (F k F' k' : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)) μ, 0 < n →
  Plus F k → Plus F' k' → (IsCMField k' → IsCMField k) → SolStep k k' → IsRep (Gal k) R →
  IsChr (Gal F) μ → IsPolarizedPair k (gen R) μ → Irr (Gal k') (gen R) →
  (Aut' F k ι (gen R) μ ↔ Aut' F' k' ι (gen R) μ)
def PolarizedAutomorphyInduction : Prop := ∀ (n m : ℕ) (F k F' k' : Fld) (σ : Fin m → G) (l : ℕ) [Fact l.Prime] ι
  (r : Rep n (Ol l)) (R : Rep (n * m) (Ol l)) μ, 0 < n → Plus F k → Plus F' k' →
  (IsCMField k' → IsCMField k ∧ Even (n * (m - 1))) → SolStep k k' → (∀ i, σ i ∈ Gal k) →
  (∀ g ∈ Gal k, ∃! i, (σ i)⁻¹ * g ∈ Gal k') → IsRep (Gal k') r → Irr (Gal k') (gen r) →
  IsChr (Gal F) μ → IsIndN k k' σ r R → IsPolarizedPair k (gen R) μ → Aut' F k ι (gen R) μ →
  Aut' F' k' ι (gen r) μ ∧ IsPolarizedPair k' (gen r) μ
def FC.LevelPotentiallyPrimeTo (π : FC n) (l : ℕ) : Prop := ∀ P hP, (l : Zb) ∈ P → ∃ k' fd, π.k ≤ k' ∧
  SymmetricPowerDeduction.Loc.Unr (resP (π.pt P hP) (ptP k' fd P hP) 1 (π.par P hP))
def PotDiagonalizablyAutomorphic (F : Fld) (π : FC n) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (μ : G → Ql l) : Prop := PA F π ι ρ μ ∧
  π.LevelPotentiallyPrimeTo l ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalLiftingRing.pd phD n l π.k P ρ
def IsResidualCharacter (F : Fld) (μ : G → Ql l) (μb : G → kl l) : Prop :=
  ∀ g ∈ Gal F, ∃ o : Ol l, (o : Ql l) = μ g ∧ IsLocalRing.residue _ o = μb g
def AutBar (F k : Fld) (ι : Ql l ≃+* ℂ) (rb : Rep n (kl l)) (μb : G → kl l) : Prop :=
  ∃ (π : FC n) (ρ : Rep n (Ol l)) (μ' : G → Ql l), π.k = k ∧ PotDiagonalizablyAutomorphic F π ι ρ μ' ∧
    Iso (Gal k) rb (red ρ) ∧ IsResidualCharacter F μ' μb
def PotDiagonalizableAutomorphyLifting₂ : Prop := ∀ (n : ℕ) (F k : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)) μ μb,
  0 < n → Plus F k → IsCMField k → IsRep (Gal k) R → IsChr (Gal F) μ → IsCyclotomicPowerModTwoUpToFinite F μ (1 - (n : ℤ)) →
  IsPolarizedPair k (gen R) μ → UnrAE k (gen R) → Irr (Gal k) (gen R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalLiftingRing.pd phD n l k P R) →
  Irr (Gal k ⊓ Gal (cyc l)) (red R) → 2 * (n + 1) ≤ l → NoZeta l k →
  IsResidualCharacter F μ μb → AutBar F k ι (red R) μb →
  ∃ (π : FC n) (ρ : Rep n (Ol l)), π.k = k ∧ PotDiagonalizablyAutomorphic F π ι ρ μ ∧ Iso (Gal k) (gen R) (gen ρ)
def PotDiagonalizableChangeOfWeightLevel : Prop := ∀ (n : ℕ) (F k : Fld) (l : ℕ) [Fact l.Prime] ι (rb : Rep n (kl l)) (μ : G → Ql l) μb
  (T : Finset (Ideal Zb)) (ρ : Ideal Zb → Rep n (Ol l)), 0 < n → Plus F k → IsCMField k →
  2 * (n + 1) < l → NoZeta l k → (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F k) →
  (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') → IsChr (Gal F) μ → IsCyclotomicPowerModTwoUpToFinite F μ (1 - (n : ℤ)) → IsResidualCharacter F μ μb →
  IsPolarizedPair k rb μb → (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) → (l : Zb) ∉ P ∧
    Unram k P rb ∧ Ine P ⊓ Gal F ≤ Gal k ∧ ∀ g ∈ Ine P ⊓ Gal F, μ g = 1) →
  AutBar F k ι rb μb → Irr (Gal k ⊓ Gal (cyc l)) rb →
  (∀ P ∈ T, IsRep (loc k P) (ρ P) ∧ Iso (loc k P) (red (ρ P)) rb ∧
    ((l : Zb) ∈ P → LocalLiftingRing.pd phD n l k P (ρ P))) →
  ∃ (π : FC n) (ρ' : Rep n (Ol l)), π.k = k ∧ Iso (Gal k) (red ρ') rb ∧ PA F π ι ρ' μ ∧ π.LevelPotentiallyPrimeTo l ∧
    (∀ P hP, (∀ P' ∈ T, ¬ Same F P' P) → (π.loc P hP).Sph) ∧ ∀ P ∈ T, LocalLiftingRing.simB phD n l k P (ρ P) ρ'
end AutomorphicRepresentationsGL
