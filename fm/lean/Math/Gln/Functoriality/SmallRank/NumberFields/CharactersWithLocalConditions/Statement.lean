import Mathlib

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

abbrev Qb : Type := AlgebraicClosure ℚ
abbrev G : Type := Qb ≃ₐ[ℚ] Qb
abbrev Zb : Type := 𝓞 Qb
abbrev Fld : Type := IntermediateField ℚ Qb

noncomputable def Gal (k : Fld) : Subgroup G := k.fixingSubgroup
noncomputable def Dec (P : Ideal Zb) : Subgroup G := MulAction.stabilizer G P
noncomputable def Ine (P : Ideal Zb) : Subgroup G := P.inertia G

def GalOver (k N : Fld) : Prop := k ≤ N ∧ ∀ g ∈ Gal k, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N

def SolStep (k k' : Fld) : Prop :=
  k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    ∃ _ : ((Gal k').subgroupOf (Gal k)).Normal,
      Group.IsSolvable (Gal k ⧸ (Gal k').subgroupOf (Gal k))

def IsFrob (k : Fld) (P : Ideal Zb) (g : G) : Prop :=
  g ∈ Gal k ∧ ∀ x : Zb, g • x - x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ∈ P

def SplitAt (P : Ideal Zb) (k N : Fld) : Prop := Dec P ⊓ Gal k ≤ Gal N

def UnramAt (P : Ideal Zb) (k : Fld) : Prop := Ine P ≤ Gal k

def UnramIn (p : ℕ) (k : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → UnramAt P k

noncomputable def ord {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) : ℤ :=
  - WithZero.log (v.valuation k (u : k))

noncomputable def loc {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    kˣ →* (v.adicCompletion k)ˣ :=
  Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom

def Chebotarev : Prop :=
  ∀ (k N : Fld), FiniteDimensional ℚ N → GalOver k N → ∀ g ∈ Gal k, ∀ B : Finset ℕ,
    (∀ p ∈ B, p.Prime) → ∃ P : Ideal Zb, P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧
      Ine P ⊓ Gal k ≤ Gal N ∧ ∃ φ, IsFrob k P φ ∧ φ⁻¹ * g ∈ Gal N

def ExtensionWithPrescribedCompletions : Prop :=
  ∀ (F : Fld) [NumberField F], NumberField.IsTotallyReal F →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (M : HeightOneSpectrum (𝓞 F) → Fld),
    (∀ v ∈ S, FiniteDimensional ℚ (M v) ∧ GalOver F (M v)) →
    ∃ E : Fld, SolStep F E ∧ NumberField.IsTotallyReal E ∧
      ∀ v ∈ S, ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal →
        Dec P ⊓ Gal E = Dec P ⊓ Gal (M v)

def RealTrivial {k : Fld} {A : Type} [Group A] (ξ : Gal k →* A) : Prop :=
  ∀ (φ : Qb →+* ℂ) (c : Gal k), (∀ x, φ ((c : G) x) = (starRingEnd ℂ) (φ x)) → ξ c = 1

def UnramHom {k : Fld} [NumberField k] {A : Type} [Group A] (ξ : Gal k →* A)
    (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → ∀ g : Gal k, (g : G) ∈ Ine P → ξ g = 1

def FrobVal {k : Fld} [NumberField k] {A : Type} [Group A] (ξ : Gal k →* A)
    (v : HeightOneSpectrum (𝓞 k)) (a : A) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → ∀ g : Gal k, IsFrob k P g → ξ g = a

def PoitouTate : Prop :=
  ∀ (k : Fld) [NumberField k] (r : ℕ), r.Prime → ∀ S : Finset (HeightOneSpectrum (𝓞 k)),
    (∀ v : HeightOneSpectrum (𝓞 k), (r : 𝓞 k) ∈ v.asIdeal → v ∈ S) →
    ∀ χ : (v : HeightOneSpectrum (𝓞 k)) → ((v.adicCompletion k)ˣ →* Multiplicative (ZMod r)),
    (∀ u : kˣ, (∀ v ∉ S, (r : ℤ) ∣ ord v u) → ∏ v ∈ S, χ v (loc v u) = 1) →
    ∃ ξ : Gal k →* Multiplicative (ZMod r), IsOpen (ξ.ker : Set (Gal k)) ∧ RealTrivial ξ ∧
      (∀ v ∉ S, UnramHom ξ v) ∧
      ∀ v ∈ S, (∀ x : (v.adicCompletion k)ˣ,
          Valued.v (x : v.adicCompletion k) = 1 → χ v x = 1) →
        UnramHom ξ v ∧ ∀ ϖ : (v.adicCompletion k)ˣ,
          Valued.v (ϖ : v.adicCompletion k) = WithZero.exp (-1 : ℤ) → FrobVal ξ v (χ v ϖ)

def Criterion : Prop :=
  ∀ (k : Fld) [NumberField k] (r : ℕ), r.Prime → ∀ P T : Finset (HeightOneSpectrum (𝓞 k)),
    Disjoint P T → (∀ v : HeightOneSpectrum (𝓞 k), (r : 𝓞 k) ∈ v.asIdeal → v ∈ P) →
    ∀ a : HeightOneSpectrum (𝓞 k) → ZMod r,
    (∀ u : kˣ, (∀ v ∉ P, (r : ℤ) ∣ ord v u) → (∀ t ∈ T, ∃ z, loc t u = z ^ r) →
      ∑ v ∈ P, a v * (ord v u : ZMod r) = 0) →
    ∃ ξ : Gal k →* Multiplicative (ZMod r), IsOpen (ξ.ker : Set (Gal k)) ∧ RealTrivial ξ ∧
      (∀ v ∉ T, UnramHom ξ v) ∧ ∀ v ∈ P, FrobVal ξ v (Multiplicative.ofAdd (a v))

def SelmerGroupModPowersFinite : Prop :=
  ∀ (k : Fld) [NumberField k] (r : ℕ), 0 < r → ∀ P : Finset (HeightOneSpectrum (𝓞 k)),
    ∃ U : Finset kˣ, ∀ u : kˣ, (∀ v ∉ P, (r : ℤ) ∣ ord v u) → ∃ u₀ ∈ U, ∃ b : kˣ, u = u₀ * b ^ r

def ExistsSolubleTotallyRealTower : Prop :=
  ∀ (F₁ L : Fld), FiniteDimensional ℚ L → GalOver F₁ L → NumberField.IsTotallyReal F₁ →
    ∀ (S₁ : Finset ℕ) (l₂ p₀ p₁ : ℕ), (∀ p ∈ S₁, p.Prime) → l₂.Prime → p₀.Prime → p₁.Prime →
    (∀ p : ℕ, p.Prime → p ≠ l₂ → ¬ UnramIn p L → p ∈ S₁) → l₂ ∉ S₁ → UnramIn l₂ F₁ →
    ∃ F' : Fld, Relation.ReflTransGen SolStep F₁ F' ∧ NumberField.IsTotallyReal F' ∧
      (∀ g ∈ Gal F₁, ∃ h ∈ Gal F', h⁻¹ * g ∈ Gal L) ∧
      (∀ p ∈ ({l₂, p₀, p₁} ∪ (F₁.relfinrank L).primeFactors) \ S₁,
        ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → SplitAt P F₁ F') ∧
      ∀ P : Ideal Zb, P.IsMaximal → ((∃ p ∈ S₁, (p : Zb) ∈ P) ∨ ¬ UnramAt P F') → SplitAt P F' L

end CharactersWithLocalConditions
