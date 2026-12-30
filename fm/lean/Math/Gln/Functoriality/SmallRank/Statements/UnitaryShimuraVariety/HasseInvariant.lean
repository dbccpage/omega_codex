import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange {Ω Ω' : Type} [Field Ω] [Field Ω'] {s : 𝓞 k →+* Ω} {s' : 𝓞 k →+* Ω'} (σ : Ω →+* Ω') (p : InfiniteLevelPoint₂ D s)
    (p' : InfiniteLevelPoint₂ D s') : Prop := ∃ g : p'.X.A ⟶ p.X.A, p.toPObj.IsPolarisedObjectBaseChange σ p'.toPObj g ∧
  ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1
def TowerPointCalculus : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω Ω' : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (s : 𝓞 k →+* Ω) (s' : 𝓞 k →+* Ω') (σ : Ω →+* Ω'),
  σ.comp s = s' → IsUnit (s D.dis) →
  (∀ p : InfiniteLevelPoint₂ D s, ∃ p' : InfiniteLevelPoint₂ D s', InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p') ∧
  (∀ (p q : InfiniteLevelPoint₂ D s) (p' q' : InfiniteLevelPoint₂ D s') δ, InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p' → InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ q q' → (Rel δ p q ↔ Rel δ p' q')) ∧
  (∀ (p : InfiniteLevelPoint₂ D s) (p' p'' : InfiniteLevelPoint₂ D s'), InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p' → InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p'' → Rel 1 p' p'') ∧
  (∀ (i : Lev D) (p : InfiniteLevelPoint₂ D s) (p' : InfiniteLevelPoint₂ D s') (u : NaiveModuliObject₂ i Ω) (u' : NaiveModuliObject₂ i Ω') (g : u'.X.A ⟶ u.X.A),
    InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p' → u.IsNaiveObjectBaseChange₂ σ u' g → IsImageAtLevel₂ i p u → IsImageAtLevel₂ i p' u') ∧
  ∀ (p : InfiniteLevelPoint₂ D s) (p' : InfiniteLevelPoint₂ D s') (δ : D.G) (m : ℕ) (φ : Hom p.X p.X) (φ' : Hom p'.X p'.X) (μ : Ω) (μ' : Ω'),
    InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p' → (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y)) →
    (∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) → LieScal p φ μ → LieScal p' φ' μ' → μ' = σ μ
def LieScalEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (_ : Loc D w) (Ω : Type)
  [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₂ D s) (φ : Hom p.X p.X), Function.Injective s →
  IsOrderLinearHom p.i p.i φ → ∃ μ, LieScal p φ μ
def IsTangentBaseChange {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') {g : ℕ} {X : AbS T g} {X' : AbS T' g}
    (d : X.Lie) (d' : X'.Lie) (gA : X'.A ⟶ X.A) {I : Type} (f : I → d.V) (f' : I → d'.V) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra T' A] (J : Ideal A) (h : J * J = ⊥) (a : J) (j : I),
    letI : Algebra T A := ((algebraMap T' A).comp φ).toAlgebra
    (d'.τ A J h (a ⊗ₜ f' j)).1 ≫ gA = (d.τ A J h (a ⊗ₜ f j)).1
structure HodgeBundleData {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (ω : Coc S.X) : Type 1 where
  str : ∀ a, R →+* Γ(S.X, ω.U a)
  u : ∀ a, NaiveModuliObject₂ i Γ(S.X, ω.U a)
  hu : ∀ a, (ω.aff a).fromSpec ≫ S.c = S.pt (str a) (u a)
  d : ∀ a, (u a).X.Lie
  Da : ∀ a, Module.End Γ(S.X, ω.U a) (d a).V
  hD : ∀ a, Lie.IsDifferentialOf (d a) (d a) (End.h ((u a).ι D.a)) (Da a)
  f : ∀ a, Fin D.N → (d a).V
  ind : ∀ a, LinearIndependent Γ(S.X, ω.U a) (f a)
  spn : ∀ a, Submodule.span _ (Set.range (f a)) =
    LinearMap.ker (Da a - str a (s₀ (D.τ D.a)) • (1 : Module.End _ (d a).V))
  chg : ∀ a a' (T : Type) [CommRing T] (φ : Γ(S.X, ω.U a) →+* T) (φ' : Γ(S.X, ω.U a') →+* T) (v : NaiveModuliObject₂ i T)
    (e : v.X.Lie) (g : v.X.A ⟶ (u a).X.A) (g' : v.X.A ⟶ (u a').X.A) (b b' : Fin D.N → e.V)
    (h : ⊤ ≤ (spm φ ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a')),
    (u a).IsNaiveObjectBaseChange₂ φ v g → (u a').IsNaiveObjectBaseChange₂ φ' v g' → spm φ ≫ (ω.aff a).fromSpec = spm φ' ≫ (ω.aff a').fromSpec →
    IsTangentBaseChange φ (d a) e g (f a) b → IsTangentBaseChange φ' (d a') e g' (f a') b' →
    ∃ m : Matrix (Fin D.N) (Fin D.N) T, (∀ j, b j = ∑ l, m j l • b' l) ∧
      m.det = evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))
def HodgeBundleExists₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀), Function.Injective s₀ → i.Ok s₀ →
  ∃ ω : Coc S.X, Nonempty (HodgeBundleData S ω)
def Hasse : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (i : Lev D)
  (R : Type) [CommRing R] [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (ω : Coc S.X) (_ : HodgeBundleData S ω)
  (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ) (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S.X),
  Function.Injective s₀ → i.Ok s₀ → l.LiesOverPlace₃ (ρ.comp s₀) → qw w = l.p →
  Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ) → IsPullback b h S.f (spm ρ) →
  ∃ s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a), ω.Sec b (l.p - 1) s ∧
    ∀ (z : Sp κ ⟶ Z) (v : NaiveModuliObject₂ i κ), z ≫ h = 𝟙 _ → z ≫ b ≫ S.c = S.pt ρ v →
      (⊤ ≤ z ⁻¹ᵁ ω.nz b s ↔ Nat.card {x : v.X.P κ // Loc.Tor l v.ι 1 x} = qw w ^ (D.N * (D.N - 1)))
def ShField : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (K K' : Type) [Field K]
  [CharZero K] [Field K'] (σ : K →+* K') (s₀ : 𝓞 k →+* K) (S : Sh i s₀), Function.Injective s₀ →
  ∃ (S' : Sh i (σ.comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X), IsPullback j S'.f S.f (spm σ) ∧
    j ≫ S.c = S'.c ≫ jM ∧ (∀ (T : Type) [CommRing T] (s : K' →+* T) (u : NaiveModuliObject₂ i T),
      S'.pt s u ≫ jM = S.pt (s.comp σ) u) ∧
    ∀ n : ℕ, (∀ Z ∈ irreducibleComponents S'.X, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z) →
      ∀ Z ∈ irreducibleComponents S.X, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z
end UnitaryShimuraModels
