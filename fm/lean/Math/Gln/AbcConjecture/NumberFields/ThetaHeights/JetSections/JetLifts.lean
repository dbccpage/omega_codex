module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.JetSections.Algebra
public import Gln.AbcConjecture.NumberFields.ThetaHeights.JetSections.SmoothFamilies

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

def LocalLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : Datum g n n' ι B S R K) (ε : R)
    (δ : B → R), IsJet p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, IsJet p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.liftChart c, δ' v ∈ 𝒟.chart c

def LocalLiftOf : Prop := JetSmooth → LocalLift

def TwistedExpansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : Datum g n n' ι B S R K) (π : S →+* A) (h : S → A), IsJet p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.liftField a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.liftField b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def TwistedExpansionOf : Prop := TwistedKaehler → TwistedExpansion

def GlobalLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : Datum g n n' ι B S R K) (ε : R)
    (δ : B → R), IsJet p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.IsLift p ε δ δ'

def GlobalLiftOf : Prop := LocalLift → TwistedExpansion → GlobalLift

def FormsOfLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : Datum g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.IsLift p ε δ δ' → ∃ ϖ : Fin g → 𝒟.forms, 𝒟.HasForms p ε δ ϖ

def FormsOfLiftOf : Prop := CarryDerivation → TwistedExpansion → FormsOfLift

def Transport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : Datum g n n' ι B S R K) (𝒟' : Datum g n n' ι B' S' R' K') (φ : 𝒟.TargetMap 𝒟')
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.forms) (ε' : R') (δ' : B → R')
    (ϖ' : Fin g → 𝒟'.forms) (t : I → R') (w : R'),
    (∀ i, 𝒟.HasForms p (ε i) (δ i) (ϖ i)) → φ.HasForms p ε' δ' ϖ' →
    w * ε' = ∑ i, t i * φ.onCoeff (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.onCoeff (δ i b)) →
      ∀ a, ∃ z : 𝒟'.sections n, w • ∑ c, φ.matrix c a ^ p • ϖ' c =
        ∑ i, t i • φ.push (ϖ i a) + 𝒟'.differential z

def TransportOf : Prop := TwistedExpansion → Transport

def FieldSpan : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : Datum g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.chart c, E z ∈ 𝒟.chart c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.chart c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def CartierMap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : Datum g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.forms →ₗ[R] 𝒟.chart 𝒟.origin, (∀ b z, Ψ b (𝒟.differential z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.HasForms p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def CartierMapOf : Prop := DerivationIterate → DerivationPowerIdentity → FieldSpan → CartierMap

def MinorLinear : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : Datum g n n' ι B S R K) (μ : 𝒟.Marking J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.minorAt y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.minorAt y β γ u

def MinorModulo : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : Datum g n n' ι B S R K)
    (μ : 𝒟.Marking J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.sections n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.values y (𝒟.differential z))) →
      μ.minorAt y β γ u = μ.minorAt y β γ u'

def MinorModuloOf : Prop := DependentColumns → MinorModulo

def PolynomialNonzero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : Datum g n n' ι B S R K) (μ : 𝒟.Marking J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (ϖ₀ : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) (y : R →+* A) (t : σ → A)
    (e : 𝒟.chart 𝒟.origin →+* A) (β : Fin r → J), μ.Split → 𝒟.HasForms p ε δ₀ ϖ₀ →
    (∀ s, 𝒟.HasForms p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.values y (𝒟.differential (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ ϖ₀ ϖ) ≠ 0

def PolynomialNonzeroOf : Prop := CartierMap → MinorNonzero → PolynomialNonzero

def FrameJets : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : WeakFrame ℤ f W) (π : B →+* R) (δ : B → R),
    IsJet p π 1 δ →
      IsJet p π (π W ^ p) (F.baseJet p π δ) ∧ (∀ i, IsJet p π 0 (F.partJet p π i)) ∧
      (∀ j, F.baseJet p π δ (f j) = 0) ∧
      (∀ i j, F.partJet p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        IsJet p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.baseJet p π δ b) + ∑ i, δ' (f i) * x (F.partJet p π i b)

def FrameJetsOf : Prop := TwistedKaehler → FrameJets

def ScaledForms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : Datum g n n' ι B S R K)
    (Γ : 𝒟.Grading) (φ : 𝒟.TargetMap 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.forms),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.HasForms p 1 δ ϖ → ∃ δ' : B → R, IsJet p (φ.onCoeff.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.baseDegree 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.HasForms p 1 δ' ϖ

def ScaledFormsOf : Prop := JetRing → CarryDerivation → ScaledForms

def Represents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : Datum g n n' ι B S R K)
    (𝒟' : Datum g n n' ι B' S' R' K') (φ : 𝒟.TargetMap 𝒟') (μ : 𝒟.Marking J L)
    (μ' : 𝒟'.Marking J L) (u v : R') (f : σ → B) (W : B) (F : WeakFrame ℤ f W) (δ : B → R)
    (ϖ₀ : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) (δ' : B → R') (ϖ' : Fin g → 𝒟'.forms)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (𝒟'.sections n) ≤ r + 1 →
    μ.Compatible μ' φ u v → IsJet p 𝒟.base 1 δ → 𝒟.HasFrameForms p F δ ϖ₀ ϖ →
    IsJet p (φ.onCoeff.comp 𝒟.base) 1 δ' → φ.HasForms p 1 δ' ϖ' →
      MvPolynomial.eval₂ φ.onCoeff (fun i => δ' (f i)) (μ.polynomial β γ ϖ₀ ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.onCoeff (𝒟.base W) ^ (p * g) *
          μ'.minorAt (RingHom.id R') β γ fun a => μ'.values (RingHom.id R') (ϖ' a)

def RepresentsOf : Prop := FrameJets → Transport → MinorLinear → MinorModulo → Represents

def CrossIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : Datum g n n' ι B S R K) (μ : 𝒟.Marking J L)
    (f f' : σ → B) (W W' : B) (F : WeakFrame ℤ f W) (F' : WeakFrame ℤ f' W') (δ : B → R)
    (ϖ₀ ϖ₀' : Fin g → 𝒟.forms) (ϖ ϖ' : σ → Fin g → 𝒟.forms) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.sections n) ≤ r + 1 →
    IsJet p 𝒟.base 1 δ → 𝒟.HasFrameForms p F δ ϖ₀ ϖ → 𝒟.HasFrameForms p F' δ ϖ₀' ϖ' →
    IsJet p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ ϖ₀ ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ ϖ₀' ϖ')

def CrossIdentityOf : Prop := FrameJets → Transport → MinorLinear → MinorModulo → CrossIdentity

end AbcNumberFields.ThetaHeights.Section
