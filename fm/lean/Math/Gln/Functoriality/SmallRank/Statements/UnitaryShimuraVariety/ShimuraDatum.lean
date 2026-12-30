import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.FinitelyManyEigenlines
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.SimilitudeConjugacy
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Uniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B]
def trA (y : Ad k ⊗[k] B) : Ad k := LinearMap.trace (Ad k) _ (LinearMap.mulLeft (Ad k) y)
def trQ (k : Fld) [NumberField k] {B : Type} [DivisionRing B] [Algebra k B] (y : B) : ℚ :=
  Algebra.trace ℚ k (LinearMap.trace k B (LinearMap.mulLeft k y))
structure Br (D : Dat k) (C : AdConj k) (E₀ : Fld) (φ₀ : Qb →+* ℂ) where
  eO : D.O →+* Bᵐᵒᵖ
  integersEquivInjective : Function.Injective eO
  orderEquiv_star : ∀ b, (eO (star b)).unop = star (eO b).unop
  orderEmbedding_span : ∀ b : B, ∃ (n : ℕ) (o : D.O), 0 < n ∧ n • b = (eO o).unop
  orderEmbedding_center : ∀ z : D.Z, (eO z).unop = algebraMap k B (D.τ z : k)
  a_mem : ((D.τ D.a : k) : Qb) ∈ E₀
  disNotMemOfSplit : ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → D.dis ∉ w.asIdeal
  eV : D.V ≃+ Ad k ⊗[k] B
  eV_lin : ∀ (b : D.O) y, eV (b • y) = eV y * (1 ⊗ₜ[k] (eO b).unop)
  eG : D.G ≃* UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C
  groupEquiv_smul : ∀ (δ : D.G) y, eV (δ • y) = ((eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * eV y
  χ : Ad k →+ RatModInt
  χ_rat : ∀ a : k, χ (algebraMap k (Ad k) a) = (Algebra.trace ℚ k a : ℚ)
  χ_int : ∀ z : Ad k, (∀ u : Pl k, Valued.v (z u) ≤ 1) → χ z = 0
  ξ : k
  ξ_star : star ξ = -ξ
  ξ_ne : ξ ≠ 0
  ξ_sign : ∀ φ : k →+* ℂ, φ (D.τ D.a : k) = φ₀ ((D.τ D.a : k) : Qb) → φ ≠ φ₀.comp (algebraMap k Qb) →
    (φ ξ).im * (φ₀ (ξ : Qb)).im < 0
  ψ_eq : ∀ y y', D.ψ y y' = χ (algebraMap k (Ad k) ξ * trA (dag B (adc C) (eV y) * eV y'))
  Λ_open : IsOpen (eV '' D.Λ)
  Λ_cpt : IsCompact (eV '' D.Λ)
variable {D : Dat k} {C : AdConj k} {E₀ : Fld} {φ₀ : Qb →+* ℂ}
def Br.IsLoc (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : Loc D w) (ψ : Spl B D.N w) : Prop :=
  (∀ δ, l.cw δ = UnitarySimilitudeShimura.cw ψ (b.eG δ)) ∧ ∃ g : GL (Fin D.N) (Ew k w), ∀ Y,
    ψ (pr B w (b.eV (l.ι Y))) = Y * g.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0
def Br.K (b : Br (B := B) D C E₀ φ₀) (i : Lev D) : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) := i.K.map b.eG.toMonoidHom
def DivisionAlgebraDatumExists : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (φ₀ : Qb →+* ℂ), UnitarySimilitudeShimura.Base k E₀ → 1 < N → Datum B N C S →
  ∃ (D : Dat k) (b : Br (B := B) D C E₀ φ₀), D.N = N ∧
    (∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → Nonempty (Spl B D.N w) → ∃ (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ) ∧
    ∀ s ∈ S, ∃ dv : Div D, (dv.l : 𝓞 k) ∈ s.asIdeal
def PELDatumDictionary : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (φ₀ : Qb →+* ℂ) (D : Dat k) [NeZero D.N]
  (b : Br (B := B) D C E₀ φ₀), UnitarySimilitudeShimura.Base k E₀ →
  (∀ i : Lev D, IsOpen (b.K i : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) ∧ IsCompact (b.K i : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C))) ∧
  (∀ (i : Lev D) (U : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)), IsOpen (U : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → ∃ (j : Lev D),
    b.K j ≤ b.K i ⊓ U ∧ ∀ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) → ∀ x ∈ j.K, a * x * a⁻¹ ∈ j.K) ∧
  (∀ (δ : D.G) (c : ℚ), 0 < c → (D.Sim δ c ↔ ∃ ν, UnitarySimilitudeShimura.Sim C (1 : B) (b.eG δ).1 ν ∧
    ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = Valued.v (c : Ew k u))) ∧
  (∀ (i : Lev D) (h : D.G), ∃ R : Finset (Pl k), ∀ w ∉ R, ∀ (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ →
    l.Good i ∧ IsIntegralMatrix₅ (l.cw h) ∧ IsIntegralMatrix₅ (l.cw h⁻¹)) ∧
  ∀ (w : Pl k) (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE E₀ w →
    (∀ δ, l.Triv δ ↔ ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) ∧
    (∀ δ, l.InMirabolicUnitSubgroup δ ↔ UnitarySimilitudeShimura.ActsTriviallyOnIgusa ψ E₀ (b.eG δ)) ∧
    (∀ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) → l.InP a → (∀ y, l.Et y → a • y - y ∈ D.Λ) →
      (∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0) → l.InMirabolicUnitSubgroup a) ∧
    (∀ δ c (a : ℕ), UnitarySimilitudeShimura.AtW w (b.eG δ) → IsIntegralMatrix₅ (l.cw δ⁻¹) → Valued.v (l.cw δ).det = WithZero.exp (a : ℤ) →
      UnitarySimilitudeShimura.IsOppositeCentral E₀ w (((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹) (b.eG c) → l.FrT (δ * c) a ∧ l.cw (δ * c) = l.cw δ) ∧
    (∀ i : Lev D, l.Good i → UnitarySimilitudeShimura.GoodAt E₀ (b.K i) ψ) ∧
    (∀ K₁ : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C), IsOpen (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → UnitarySimilitudeShimura.GoodAt E₀ K₁ ψ →
      ∃ i : Lev D, l.Good i ∧ b.K i ≤ K₁) ∧
    ∀ ψ' : Spl B D.N w, ∃ h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C, UnitarySimilitudeShimura.AtW w h ∧ ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ
def UnC (sg : ℝ) (b : Br (B := B) D C E₀ φ₀) (I : UnitarySimilitudeShimura.Inf k B D.N) {s : 𝓞 k →+* ℂ} (p : InfiniteLevelPoint₂ D s)
    (τ : UnitarySimilitudeShimura.Tri C I) : Prop :=
  ∃ (Γ : Submodule ℤ (Fin D.g → ℂ)) (e : _) (d : p.X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin D.g → ℂ)) (Da : Module.End ℂ d.V)
    (j : B →+ (Fin D.g → ℂ)) (E : (Fin D.g → ℂ) →ₗ[ℝ] (Fin D.g → ℂ) →ₗ[ℝ] ℝ) (c : ℚ)
    (κ : (Fin D.N → ℂ) →ₗ[ℂ] (Fin D.g → ℂ)),
    UnitarySimilitudeShimura.Unif p.X.f p.X.L D.g Γ e ∧ IsLieDifferentialOfUniformization d Γ e ℓ ∧ Lie.IsDifferentialOf d d (End.h (p.i D.a)) Da ∧
    (∀ y, j y ∈ Γ ↔ b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[k] y)) ∈ D.Λ) ∧ (∀ z ∈ Γ, ∃ y, j y = z) ∧
    (∀ y, (p.μ.η (b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[k] y)))).1 = (e.symm (QuotientAddGroup.mk (j y))).1) ∧
    UnitarySimilitudeShimura.RForm Γ E ∧ UnitarySimilitudeShimura.HasWeilPairingOfForm sg p.X.f p.X.L Γ e p.L E ∧
    (∀ y y', E (j y) (j y') = (c * trQ k (algebraMap k B b.ξ * (star y * τ.β * y')) : ℚ)) ∧
    Function.Injective κ ∧ ∀ y, ℓ (Da (ℓ.symm (j y))) - s (D.τ D.a') • j y = κ (star τ.v ᵥ* (I.ψ τ.β * I.ψ y))
abbrev sC (k : Fld) (φ₀ : Qb →+* ℂ) : 𝓞 k →+* ℂ := φ₀.comp ((algebraMap k Qb).comp (algebraMap (𝓞 k) k))
structure UnitaryAlgebraSetting : Type 1 where
  k : Fld
  E₀ : Fld
  [nk : NumberField k]
  [cm : IsCMField k]
  B : Type
  [dr : DivisionRing B]
  [al : Algebra k B]
  [sr : StarRing B]
  [sm : StarModule k B]
  [fd : FiniteDimensional k B]
  C : AdConj k
  S : Finset (Pl k)
  D : Dat k
  [nz : NeZero D.N]
  I : UnitarySimilitudeShimura.Inf k B D.N
  b : Br (B := B) D C E₀ I.φ
  base : UnitarySimilitudeShimura.Base k E₀
  one_lt : 1 < D.N
  odd : Odd D.N
  dat : Datum B D.N C S
  loc : ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → Nonempty (Spl B D.N w) → ∃ (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ
  div : ∀ s ∈ S, ∃ dv : Div D, (dv.l : 𝓞 k) ∈ s.asIdeal
  sg : ℝ
  hsg : sg = 1 ∨ sg = -1
  un1 : UnitarySimilitudeShimura.WeilPairingFromForm sg
  un2 : UnitarySimilitudeShimura.RiemannFormAlgebraisation sg
attribute [instance] UnitaryAlgebraSetting.nk UnitaryAlgebraSetting.cm UnitaryAlgebraSetting.dr UnitaryAlgebraSetting.al UnitaryAlgebraSetting.sr UnitaryAlgebraSetting.sm UnitaryAlgebraSetting.fd UnitaryAlgebraSetting.nz
namespace UnitaryAlgebraSetting
variable (c : UnitaryAlgebraSetting)
abbrev ComplexInfiniteLevelPoint : Type 1 := InfiniteLevelPoint₂ c.D (sC c.k c.I.φ)
abbrev Tri : Type := UnitarySimilitudeShimura.Tri c.C c.I
abbrev Un (p : c.ComplexInfiniteLevelPoint) (τ : c.Tri) : Prop := UnC c.sg c.b c.I p τ
end UnitaryAlgebraSetting
def UniformisationExists₂ : Prop := ∀ c : UnitaryAlgebraSetting, (∀ p : c.ComplexInfiniteLevelPoint, ∃ τ, c.Un p τ)
def UniformisationSurjective₃ : Prop := ∀ c : UnitaryAlgebraSetting, (∀ τ, ∃ p : c.ComplexInfiniteLevelPoint, c.Un p τ)
def UnIff : Prop := ∀ c : UnitaryAlgebraSetting,
  (∀ (p p' : c.ComplexInfiniteLevelPoint) τ τ' (δ : c.D.G), c.Un p τ → c.Un p' τ' →
    (Rel δ p' p ↔ ∃ γ lam, τ.Hom τ' γ lam (c.b.eG δ).1)) ∧
  (∀ (p : c.ComplexInfiniteLevelPoint) τ τ' γ lam, c.Un p τ → τ.Hom τ' γ lam 1 → c.Un p τ') ∧
  (∀ (p p' : c.ComplexInfiniteLevelPoint) τ, c.Un p τ → Rel 1 p p' → c.Un p' τ) ∧
  ∀ (p : c.ComplexInfiniteLevelPoint) τ γ lam (δ : c.D.G) (m : ℕ) (φ : Hom p.X p.X) (μ : ℂ), c.Un p τ →
    τ.Hom τ γ lam (c.b.eG δ).1 → (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y)) → LieScal p φ μ →
    μ * lam = m
def PerEx : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (R : Type) [CommRing R] [IsDedekindDomain R] (s₀ : 𝓞 c.k →+* R)
  (S₀ : Sh i s₀) (ρ : R →+* ℂ) (Y : SmallScheme₄) (f : Y ⟶ Sp ℂ) (a : Y ⟶ S₀.X), Function.Injective ρ →
  ρ.comp s₀ = sC c.k c.I.φ → i.Ok s₀ → IsPullback a f S₀.f (spm ρ) →
  ∃ (P : Per f c.D.N) (β : P.J → c.Bˣ) (x : P.J → UnitaryTraceComparison.FiniteAdelicUnits c.k c.B),
    (∀ j, P.Q j = -(c.I.ψ ((β j)⁻¹ : c.Bˣ))ᵀ ∧ star (β j : c.B) = β j) ∧
    (∀ j, ∀ u ∈ UnitarySimilitudeShimura.Neg (P.Q j), ∃ (τ : c.Tri) (p : c.ComplexInfiniteLevelPoint) (o : NaiveModuliObject₂ i ℂ), τ.β = β j ∧ τ.x = x j ∧
      star τ.v ᵥ* c.I.ψ τ.β = u ∧ c.Un p τ ∧ IsImageAtLevel₂ i p o ∧ P.π j u ≫ a ≫ S₀.c = S₀.pt ρ o) ∧
    ∀ ω : Coc S₀.X, HodgeBundleData S₀ ω → Nonempty (P.Taut ω a)
def RealApp : Prop := ∀ (c : UnitaryAlgebraSetting) (τ : c.Tri), ∀ u ∈ UnitarySimilitudeShimura.Neg (-(c.I.ψ (τ.β⁻¹ : c.Bˣ))ᵀ),
  UnitarySimilitudeShimura.Neg (-(c.I.ψ (τ.β⁻¹ : c.Bˣ))ᵀ) ⊆ closure {w | ∃ γ : c.Bˣ, star (γ : c.B) * τ.β * γ = τ.β ∧
    ∃ z : ℂ, z ≠ 0 ∧ w = z • ((c.I.ψ γ)ᵀ *ᵥ u)}
def GenFib : Prop := ∀ (c : UnitaryAlgebraSetting) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 c.k →+* K), Function.Injective s₀ →
  ∀ (i : Lev c.D) (S : Sh i s₀), IsProj S.f
def GenPure : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)),
  (∀ Z ∈ irreducibleComponents S.X, ((c.D.N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z)
def GenSmooth : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)),
  SmoothOfRelativeDimension (c.D.N - 1) S.f
abbrev sQ (k : Fld) : 𝓞 k →+* Qb := (algebraMap k Qb).comp (algebraMap (𝓞 k) k)
def CMPointsAlgebraic : Prop := ∀ (c : UnitaryAlgebraSetting) (τ : c.Tri) γ lam δ, τ.Hom τ γ lam δ → (minpoly c.k (γ : c.B)).natDegree = c.D.N →
  ∃ (p : InfiniteLevelPoint₂ c.D (sQ c.k)) (p' : c.ComplexInfiniteLevelPoint), InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace UnitaryShimuraModels
open AbS
abbrev cj {G : Type} [Group G] (h : G) (K : Subgroup G) : Subgroup G := K.map (MulAut.conj h).toMonoidHom
structure ShimuraTowerIdentification₂ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) : Type 1 where
  cls : InfiniteLevelPoint₂ c.D (sQ c.k) → T.Pt
  surj : Function.Surjective cls
  rel : ∀ p p' δ, cls p' = T.act (cls p) (c.b.eG δ) ↔ Rel δ p p'
  sm : ∀ K, T.sm K ↔ ∃ (i : Lev c.D) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C), K = cj h (c.b.K i)
  iso : ∀ (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)), ∃ e : T.S (c.b.K i) ≅ S.X,
    e.hom ≫ S.f = T.f _ ∧ ∀ p u, IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (cls p)).1 ≫ e.hom ≫ S.c = S.pt (algebraMap c.k Qb) u
  un : ∀ p τ, T.Un (cls p) τ ↔ ∃ p' : c.ComplexInfiniteLevelPoint, InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ
def TowerEx : Prop := ∀ c : UnitaryAlgebraSetting, ∃ T : UnitarySimilitudeShimura.Tower c.C c.I, Nonempty (ShimuraTowerIdentification₂ c T)
abbrev sW {k : Fld} (w : HeightOneSpectrum (𝓞 k)) : 𝓞 k →+* UnitarySimilitudeShimura.LocalizedIntegers w := algebraMap _ _
def OrdAff {k : Fld} [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) {i : Lev D} (S : Sh i (sW w)) : Prop :=
  ∀ v : UnitarySimilitudeShimura.Over k w, ∃ U : S.X.Opens, IsAffine (UnitarySimilitudeShimura.bc (U.ι ≫ S.f) v.toRes) ∧
    ∀ (z : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ S.X) (o : NaiveModuliObject₂ i (UnitarySimilitudeShimura.primeResidueField v.P)), z ≫ S.c = S.pt v.toRes o → ¬ (⊤ ≤ z ⁻¹ᵁ U) →
      Nat.card {x : o.X.P (UnitarySimilitudeShimura.primeResidueField v.P) // Loc.Tor l o.ι 1 x} ≠ qw w ^ (D.N * (D.N - 1))
def ModelEx : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (_ : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (S : Sh i (sW w)), c.b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE c.E₀ w → UnitarySimilitudeShimura.Far c.S w →
  l.Good i → ∃ M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ, OrdAff l S → M.Aff
def ModelConj : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : UnitarySimilitudeShimura.Inf k B N) (T : UnitarySimilitudeShimura.Tower C I)
  (K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ ψ' : Spl B N w) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (M : UnitarySimilitudeShimura.Model T E₀ K ψ),
  T.sm K → (∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) →
  (UnitarySimilitudeShimura.GoodAt E₀ K ψ → UnitarySimilitudeShimura.GoodAt E₀ (cj h K) ψ') ∧ ∃ M' : UnitarySimilitudeShimura.Model T E₀ (cj h K) ψ', M.Aff → M'.Aff
def AffEx : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D), ∃ R : Finset (Pl c.k), ∀ w ∉ R, ∀ l : Loc c.D w, qw w = l.p →
  Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ) → ∃ S : Sh i (sW w), OrdAff l S
def InfinitelyManySplitPlaces : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k], UnitarySimilitudeShimura.Base k E₀ → ∀ R : Finset (Pl k),
  ∃ w ∉ R, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ w.asIdeal ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ qw w = p ∧
    Valued.v ((p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ)
def ExistsLocalSetting : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k) [NeZero D.N] (w : FinitePlace₂ k) (l : Loc D w) (i : Lev D)
  (S : Sh i (sW w)) (v : UnitarySimilitudeShimura.Over k w), l.Good i → IsProper S.f →
  ∃ (𝒪 : ValuationSubring Qb) (e : UnitarySimilitudeShimura.ClosureValuationRing v.P ≃+* 𝒪), (∀ x, ((e x : 𝒪) : Qb) = UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P x) ∧
    l.LiesOverPlace₃ ((e.toRingHom.comp v.toO).comp (sW w)) ∧ IsLocalHom (e.toRingHom.comp v.toO) ∧
    Function.Injective (e.toRingHom.comp v.toO) ∧ i.Ok (sW w) ∧ Finite (ResidueField (UnitarySimilitudeShimura.LocalizedIntegers w)) ∧
    𝒪.subtype.comp ((e.toRingHom.comp v.toO).comp (sW w)) = sQ k
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k}

theorem sim_mul {β : B} {g h : UnitaryTraceComparison.FiniteAdelicUnits k B} {a b : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (ha : UnitarySimilitudeShimura.Sim C β g a) (hb : UnitarySimilitudeShimura.Sim C 1 h b) :
    UnitarySimilitudeShimura.Sim C β (g * h) (a * b) := by
  simp only [UnitarySimilitudeShimura.Sim, ← Algebra.TensorProduct.one_def, mul_one, Units.val_mul, adjointInvolution_mul] at *
  calc _ = dag B (adc C) h.val * (dag B (adc C) g.val * (1 ⊗ₜ[k] β) * g.val) * h.val := by
        simp only [mul_assoc]
    _ = _ := by
      rw [ha, ← UnitarySimilitudeShimura.cen, mul_assoc, hb]
      simp

theorem sim_inv {g : UnitaryTraceComparison.FiniteAdelicUnits k B} {a : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (ha : UnitarySimilitudeShimura.Sim C 1 g a) : UnitarySimilitudeShimura.Sim C 1 g⁻¹ a⁻¹ := by
  simp only [UnitarySimilitudeShimura.Sim, ← Algebra.TensorProduct.one_def, mul_one] at *
  have h1 : dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * dag B (adc C) g.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have h2 : ((((a : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) : Ad k ⊗[k] B) * ((((a⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, Units.mul_inv]
    simp [Algebra.TensorProduct.one_def]
  have h3 : dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (((a : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) = g.val := by
    rw [← ha, ← mul_assoc, h1, one_mul]
  calc _ = dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((((a : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) *
        ((((a⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1)) * (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h3, ← UnitarySimilitudeShimura.cen, mul_assoc, Units.mul_inv, mul_one]

theorem sim_conj (h δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) {a : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (ha : UnitarySimilitudeShimura.Sim C 1 δ.1 a) :
    UnitarySimilitudeShimura.Sim C 1 (h⁻¹ * δ * h).1 a := by
  obtain ⟨b, hb⟩ := h.2
  have := sim_mul (sim_mul (sim_inv hb) ha) hb
  have e : b⁻¹ * a * b = a := by rw [mul_comm b⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rwa [e] at this

theorem component_conj_eq_one (u : Pl k) (h δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (hδ : pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    pr B u ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  have e : ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = ((h.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := rfl
  rw [e, map_mul, map_mul, hδ, mul_one, ← map_mul, Units.inv_mul, map_one]

theorem atPlace_conj₂ {w : Pl k} (h δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (hδ : UnitarySimilitudeShimura.AtW w δ) : UnitarySimilitudeShimura.AtW w (h⁻¹ * δ * h) := by
  obtain ⟨g, hg, e⟩ := hδ
  have hU : dag B (adc C) ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
    have h1 : UnitarySimilitudeShimura.Sim C 1 δ.1 1 := by
      have h0 : dag B (adc C) (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := g.2
      simp only [UnitarySimilitudeShimura.Sim, ← Algebra.TensorProduct.one_def, mul_one, ← e]
      exact h0.trans Algebra.TensorProduct.one_def
    have := sim_conj h δ h1
    simpa [UnitarySimilitudeShimura.Sim, ← Algebra.TensorProduct.one_def] using this
  refine ⟨⟨(h⁻¹ * δ * h).1, hU⟩, ?_, rfl⟩
  simp only [LocalUnitarySubgroup₂, Subgroup.mem_iInf] at hg ⊢
  intro u hu
  have := hg u hu
  rw [MonoidHom.mem_ker] at this ⊢
  apply Units.ext
  have h2 : pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
    rw [← e]; exact congrArg Units.val this
  exact component_conj_eq_one u h δ h2

theorem mul_comm_of_isCz {E₀ : Fld} {w : Pl k} {a : ℚ} {δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (hδ : UnitarySimilitudeShimura.IsOppositeCentral E₀ w a δ) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) :
    δ * h = h * δ := by
  obtain ⟨z, hz, -⟩ := hδ
  apply Subtype.ext; apply Units.ext
  show (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
  rw [hz, UnitarySimilitudeShimura.cen]

section
variable [NeZero N] {w : Pl k} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}
  (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ)
include hc
theorem inP_conj_iff (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : UnitarySimilitudeShimura.InP ψ (h⁻¹ * δ * h) ↔ UnitarySimilitudeShimura.InP ψ' δ := by
  simp only [UnitarySimilitudeShimura.InP, hc]
theorem slope_iff (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : UnitarySimilitudeShimura.Slope ψ (h⁻¹ * δ * h) ↔ UnitarySimilitudeShimura.Slope ψ' δ := by
  simp only [UnitarySimilitudeShimura.Slope, inP_conj_iff hc, hc]
theorem inN_conj {E₀ : Fld} (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (hδ : UnitarySimilitudeShimura.ActsTriviallyOnIgusa ψ' E₀ δ) : UnitarySimilitudeShimura.ActsTriviallyOnIgusa ψ E₀ (h⁻¹ * δ * h) := by
  obtain ⟨h1, h2, h3, h4, ν, h5, h6⟩ := hδ
  exact ⟨(inP_conj_iff hc δ).2 h1, by rwa [hc], by simpa only [hc] using h3,
    fun u hu hu' => component_conj_eq_one u h δ (h4 u hu hu'), ν, sim_conj h δ h5, h6⟩
end
end Tw
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}

theorem mem_conjSubgroup_iff₉ {G : Type} [Group G] {h a : G} {K : Subgroup G} : a ∈ cj h K ↔ h⁻¹ * a * h ∈ K := by
  rw [cj, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem t_comp' (T : UnitarySimilitudeShimura.Tower C I) {g h l : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} {K'' K' K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (e : g * h = l)
    (h₀ : T.sm K'') (h₁ : T.sm K') (h₂ : T.sm K) (h₃ : ∀ a ∈ K'', g⁻¹ * a * g ∈ K')
    (h₄ : ∀ a ∈ K', h⁻¹ * a * h ∈ K) (h₅ : ∀ a ∈ K'', l⁻¹ * a * l ∈ K) :
    T.t g K'' K' h₀ h₁ h₃ ≫ T.t h K' K h₁ h₂ h₄ = T.t l K'' K h₀ h₂ h₅ := by
  subst e; exact T.t_comp _ _ _ _ _ _ _ _ _ _ _

theorem t_iso (T : UnitarySimilitudeShimura.Tower C I) (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (K' K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (h' : T.sm K') (h : T.sm K)
    (c : ∀ a ∈ K', g⁻¹ * a * g ∈ K) (c' : ∀ a ∈ K, g * a * g⁻¹ ∈ K') : IsIso (T.t g K' K h' h c) := by
  have c2 : ∀ a ∈ K, (g⁻¹)⁻¹ * a * g⁻¹ ∈ K' := by simpa using c'
  have o1 : ∀ a ∈ K', (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K' := by simp
  have o2 : ∀ a ∈ K, (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := by simp
  refine ⟨T.t g⁻¹ K K' h h' c2, ?_, ?_⟩
  · rw [t_comp' T (mul_inv_cancel g) h' h h' c c2 o1, T.t_mem 1 K' h' o1 (one_mem _)]
  · rw [t_comp' T (inv_mul_cancel g) h h' h c2 c o2, T.t_mem 1 K h o2 (one_mem _)]

theorem isPullback_iso_comp₂ {X X' Y Z W : UnitarySimilitudeShimura.SmallScheme₃} {j : X ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ W} {s : Z ⟶ W} (P : IsPullback j a b s)
    (e : X' ⟶ X) [IsIso e] {a' : X' ⟶ Z} (h : e ≫ a = a') : IsPullback (e ≫ j) a' b s := by
  have q : IsPullback e a' a (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [h, Category.comp_id]⟩
  simpa using q.paste_horiz P

def shift (τ : UnitarySimilitudeShimura.Tri C I) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : UnitarySimilitudeShimura.Tri C I :=
  { τ with
    x := τ.x * h.1
    sim := by
      obtain ⟨a, ha⟩ := τ.sim
      obtain ⟨b, hb⟩ := h.2
      exact ⟨a * b, sim_mul ha hb⟩ }

theorem v_ne (τ : UnitarySimilitudeShimura.Tri C I) : τ.v ≠ 0 := by
  intro e
  have := τ.line
  simp [e] at this

theorem complexUniformisation_act_shift (T : UnitarySimilitudeShimura.Tower C I) {p : T.Pt} {τ : UnitarySimilitudeShimura.Tri C I} (hp : T.Un p τ) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) :
    T.Un (T.act p h) (shift τ h) := by
  obtain ⟨τ₂, h2⟩ := T.un_ex (T.act p h)
  have e : p = T.act (T.act p h) h⁻¹ := by rw [← T.act_mul, mul_inv_cancel, T.act_one]
  obtain ⟨γ, lam, ⟨c, c0, hb⟩, hv, hx⟩ := (T.un_iff p τ _ τ₂ h⁻¹ hp h2).1 e
  have hl : lam ≠ 0 := by
    rintro rfl
    have h1 : I.ψ (γ : B) *ᵥ τ.v = 0 := by simpa using hv
    have h2' : I.ψ ((γ⁻¹ : Bˣ) : B) * I.ψ (γ : B) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have := congrArg (fun m => m *ᵥ τ.v) h2'
    simp only [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, Matrix.one_mulVec] at this
    exact v_ne τ this.symm
  refine T.hom_property _ τ₂ _ γ⁻¹ lam⁻¹ h2 ⟨⟨c⁻¹, inv_pos.2 c0, ?_⟩, ?_, ?_⟩
  · show (τ₂.β : B) = algebraMap k B ((c⁻¹ : ℚ) : k) * (star ((γ⁻¹ : Bˣ) : B) * τ.β * ((γ⁻¹ : Bˣ) : B))
    rw [hb]
    have s1 : star ((γ⁻¹ : Bˣ) : B) * star (γ : B) = 1 := by
      rw [← star_mul, Units.mul_inv, star_one]
    have e2 : star ((γ⁻¹ : Bˣ) : B) * (algebraMap k B (c : k) * (star (γ : B) * τ₂.β * γ)) * ((γ⁻¹ : Bˣ) : B) =
        algebraMap k B (c : k) * τ₂.β := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc (algebraMap k B _), mul_assoc (algebraMap k B _)]
      rw [show star ((γ⁻¹ : Bˣ) : B) * (star (γ : B) * τ₂.β * γ) * ((γ⁻¹ : Bˣ) : B) =
        (star ((γ⁻¹ : Bˣ) : B) * star (γ : B)) * τ₂.β * ((γ : B) * ((γ⁻¹ : Bˣ) : B)) by simp only [mul_assoc]]
      rw [s1, Units.mul_inv, one_mul, mul_one]
    rw [e2, ← mul_assoc, ← map_mul]
    have : ((c⁻¹ : ℚ) : k) * (c : k) = 1 := by
      rw [← Rat.cast_mul, inv_mul_cancel₀ c0.ne', Rat.cast_one]
    rw [this, map_one, one_mul]
  · have h3 : I.ψ ((γ⁻¹ : Bˣ) : B) * I.ψ (γ : B) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have := congrArg (fun u => I.ψ ((γ⁻¹ : Bˣ) : B) *ᵥ u) hv
    simp only [Matrix.mulVec_mulVec, h3, Matrix.one_mulVec, Matrix.mulVec_smul] at this
    show _ = lam⁻¹ • τ.v
    rw [this, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · show UnitaryTraceComparison.rationalToFiniteAdelicUnits γ⁻¹ * τ₂.x = (τ.x * h.1) * 1
    have hx' : τ₂.x = UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x * h.1 := by
      rw [hx, Subgroup.coe_inv, inv_mul_cancel_right]
    rw [hx', map_inv, mul_one, mul_assoc, inv_mul_cancel_left]
end Tw
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}

theorem conj_inv {G : Type} [Group G] (h δ : G) : (h⁻¹ * δ * h)⁻¹ = h⁻¹ * δ⁻¹ * h := by group
theorem conj_conj {G : Type} [Group G] (h δ : G) : h⁻¹ * (h * δ * h⁻¹) * h = δ := by group
theorem conj_conj' {G : Type} [Group G] (h δ : G) : h * (h⁻¹ * δ * h) * h⁻¹ = δ := by group

theorem goodAt_conj {E₀ : Fld} {K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}
    (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ) (H : UnitarySimilitudeShimura.GoodAt E₀ K ψ) : UnitarySimilitudeShimura.GoodAt E₀ (cj h K) ψ' := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨fun δ hδ => ?_, fun δ hA hi hi' => mem_conjSubgroup_iff₉.2 ?_, fun a δ ha hz => mem_conjSubgroup_iff₉.2 ?_⟩
  · rw [← hc]; exact h1 _ (mem_conjSubgroup_iff₉.1 hδ)
  · refine h2 _ (atPlace_conj₂ h δ hA) (by rwa [hc]) ?_
    rwa [conj_inv, hc]
  · rw [mul_assoc, mul_comm_of_isCz hz h, inv_mul_cancel_left]
    exact h3 a δ ha hz

variable (T : UnitarySimilitudeShimura.Tower C I)
theorem act_conj (p : T.Pt) (h δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : T.act (T.act p δ) h = T.act (T.act p h) (h⁻¹ * δ * h) := by
  rw [← T.act_mul, ← T.act_mul]; congr 1; group
theorem act_back (p : T.Pt) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : T.act (T.act p h⁻¹) h = p := by
  rw [← T.act_mul, inv_mul_cancel, T.act_one]

variable {T} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}

theorem cjK (a) (ha : a ∈ cj h K) : h⁻¹ * a * h ∈ K := mem_conjSubgroup_iff₉.1 ha
theorem conj_mem_conjSubgroup₃ (a) (ha : a ∈ K) : h * a * h⁻¹ ∈ cj h K := mem_conjSubgroup_iff₉.2 (by rwa [conj_conj])

def conjugatedModelMap (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (hK : T.sm K) : T.S (cj h K) ⟶ M.X :=
  T.t h (cj h K) K (T.sm_conj K h hK) hK cjK ≫ M.j

theorem isPullback_conjModel (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) :
    IsPullback (conjugatedModelMap M h hK) (T.f (cj h K)) M.f (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) := by
  have hK' := T.sm_conj K h hK
  haveI := t_iso T h (cj h K) K hK' hK cjK conj_mem_conjSubgroup₃
  exact isPullback_iso_comp₂ M.pb _ (T.t_over _ _ _ hK' hK cjK)

theorem correspondence_conjModel (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) (g) (K' : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (s' : T.sm K')
    (hK2 : T.sm (cj h K)) (hle : ∀ a ∈ K', (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ cj h K)
    (hg : ∀ a ∈ K', g⁻¹ * a * g ∈ cj h K) :
    ∃ (c : UnitarySimilitudeShimura.IntegralCorrespondence M.f) (j' : T.S K' ⟶ c.C), IsPullback j' (T.f K') c.g (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) ∧
      j' ≫ c.c₂ = T.t 1 K' (cj h K) s' hK2 hle ≫ conjugatedModelMap M h hK ∧
      j' ≫ c.c₁ = T.t g K' (cj h K) s' hK2 hg ≫ conjugatedModelMap M h hK := by
  set K₀ := cj h⁻¹ K' with hK₀
  have s₀ : T.sm K₀ := T.sm_conj K' h⁻¹ s'
  have m₀ : ∀ a ∈ K', h⁻¹ * a * h ∈ K₀ := fun a ha => mem_conjSubgroup_iff₉.2 (by simpa [mul_assoc] using ha)
  have m₁ : ∀ a ∈ K₀, h * a * h⁻¹ ∈ K' := fun a ha => by simpa using mem_conjSubgroup_iff₉.1 ha
  have hle' : K' ≤ cj h K := fun a ha => by simpa using hle a ha
  have le₀ : K₀ ≤ K := fun a ha => by
    have := cjK _ (hle' (m₁ a ha))
    rwa [conj_conj] at this
  have c₀ : ∀ a ∈ K₀, (h⁻¹ * g * h)⁻¹ * a * (h⁻¹ * g * h) ∈ K := fun a ha => by
    have := cjK _ (hg _ (m₁ a ha))
    have e : h⁻¹ * (g⁻¹ * (h * a * h⁻¹) * g) * h = (h⁻¹ * g * h)⁻¹ * a * (h⁻¹ * g * h) := by group
    rwa [e] at this
  have c1 : ∀ a ∈ K₀, (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by simpa using le₀ ha
  obtain ⟨c, j₀, P, e2, e1⟩ := M.corr (h⁻¹ * g * h) K₀ s₀ hK c1 c₀
  haveI := t_iso T h K' K₀ s' s₀ m₀ m₁
  have d1 : ∀ a ∈ K', h⁻¹ * a * h ∈ K := fun a ha => le₀ (m₀ a ha)
  have d2 : ∀ a ∈ K', (g * h)⁻¹ * a * (g * h) ∈ K := fun a ha => by
    have := cjK _ (hg a ha)
    have e : h⁻¹ * (g⁻¹ * a * g) * h = (g * h)⁻¹ * a * (g * h) := by group
    rwa [e] at this
  refine ⟨c, T.t h K' K₀ s' s₀ m₀ ≫ j₀, isPullback_iso_comp₂ P _ (T.t_over _ _ _ s' s₀ m₀), ?_, ?_⟩
  · rw [Category.assoc, e2, conjugatedModelMap, ← Category.assoc, ← Category.assoc,
      t_comp' T (mul_one h) s' s₀ hK m₀ c1 d1, t_comp' T (one_mul h) s' hK2 hK hle cjK d1]
  · rw [Category.assoc, e1, conjugatedModelMap, ← Category.assoc, ← Category.assoc,
      t_comp' T (by group : h * (h⁻¹ * g * h) = g * h) s' s₀ hK m₀ c₀ d2, t_comp' T rfl s' hK2 hK hg cjK d2]
end Tw
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}
  {T : UnitarySimilitudeShimura.Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}

theorem inN_conj_inv (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (hδ : UnitarySimilitudeShimura.ActsTriviallyOnIgusa ψ E₀ δ) :
    UnitarySimilitudeShimura.ActsTriviallyOnIgusa ψ' E₀ (h * δ * h⁻¹) := by
  have := inN_conj (ψ := ψ') (ψ' := ψ) (h := h⁻¹) (by simpa using hc') δ hδ
  simpa using this

def conjModel₂ (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ)
    (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) : UnitarySimilitudeShimura.Model T E₀ (cj h K) ψ' where
  X := M.X
  f := M.f
  sp := M.sp
  j := conjugatedModelMap M h hK
  pb := isPullback_conjModel M hK
  corr := fun g K' h₁ h₂ h₃ h₄ => correspondence_conjModel M hK g K' h₁ h₂ h₃ h₄
  red := fun v p => M.red v (T.act p h)
  red_spec := fun v p x hx => M.red_spec v _ x (by
    rw [hx, conjugatedModelMap, ← Category.assoc, T.pt_t])
  red_surj := fun v z => by
    obtain ⟨p, hp⟩ := M.red_surj v z
    exact ⟨T.act p h⁻¹, by show M.red v (T.act (T.act p h⁻¹) h) = z; rw [act_back, hp]⟩
  W := fun v p => M.W v (T.act p h)
  W_act := fun v p δ => by rw [act_conj, M.W_act, hc]
  W_ne := fun v p => M.W_ne v _
  W_red := fun v p p' e => M.W_red v _ _ e
  frob := fun v p δ c a hA hI hy hd hz => by
    have e : T.act (T.act p (δ * c)) h = T.act (T.act p h) ((h⁻¹ * δ * h) * c) := by
      rw [act_conj]; congr 1
      rw [mul_assoc h⁻¹ δ h, mul_assoc h⁻¹ (δ * c) h, mul_assoc h⁻¹ (δ * h) c, mul_assoc δ c h,
        mul_comm_of_isCz hz h, mul_assoc δ h c]
    show v.Fr a (M.red v (T.act p h)) (M.red v (T.act (T.act p (δ * c)) h))
    rw [e]
    exact M.frob v _ _ c a (atPlace_conj₂ h δ hA) (by rwa [conj_inv, hc]) (by rw [hc]; exact hy) (by rwa [hc]) hz
  Ig := fun v p p' => M.Ig v (T.act p h) (T.act p' h)
  igusa_standard_line := fun v p p' H => M.igusa_standard_line v _ _ H
  ig_N := fun v p δ hW hN => by
    show M.Ig v _ (T.act (T.act p δ) h)
    rw [act_conj]
    exact M.ig_N v _ _ hW (inN_conj hc δ hN)
  ig_symm := fun v p p' H => M.ig_symm v _ _ H
  ig_trans := fun v p p' p'' H H' => M.ig_trans v _ _ _ H H'
  ig_act := fun v p p' δ H hP => by
    show M.Ig v (T.act (T.act p δ) h) (T.act (T.act p' δ) h)
    rw [act_conj T p h δ, act_conj T p' h δ]
    exact M.ig_act v _ _ _ H ((inP_conj_iff hc δ).2 hP)
  ig_red := fun v p p' H H' => (M.ig_red v _ _ H H').trans (by
    constructor
    · rintro ⟨a, ha, hP, hI⟩
      refine ⟨h * a * h⁻¹, conj_mem_conjSubgroup₃ a ha, (inP_conj_iff hc _).1 (by rwa [conj_conj]), ?_⟩
      show M.Ig v (T.act (T.act p (h * a * h⁻¹)) h) _
      rwa [act_conj, conj_conj]
    · rintro ⟨a, ha, hP, hI⟩
      refine ⟨h⁻¹ * a * h, cjK a ha, (inP_conj_iff hc a).2 hP, ?_⟩
      rw [← act_conj]; exact hI)
  ig_free := fun v p a ha H => by
    have H' : M.Ig v (T.act p h) (T.act (T.act p h) (h⁻¹ * a * h)) := by rw [← act_conj]; exact H
    have := inN_conj_inv hc' _ (M.ig_free v _ _ (cjK a ha) H')
    rwa [conj_conj'] at this
  lift := fun v p δ hS H => by
    have H' : M.Ig v (T.act p h) (T.act (T.act p h) (h⁻¹ * δ * h)) := by rw [← act_conj]; exact H
    obtain ⟨q, n, h1, h2, h3⟩ := M.lift v _ _ ((slope_iff hc δ).2 hS) H'
    refine ⟨T.act q h⁻¹, h * n * h⁻¹, ?_, inN_conj_inv hc' n h2, ?_⟩
    · show M.Ig v _ (T.act (T.act q h⁻¹) h)
      rwa [act_back]
    · conv_rhs => rw [← h3]
      rw [← T.act_mul, ← T.act_mul]; congr 1; group
  lift_uniq := fun v p p' δ n n' hS H hn hn' e e' => by
    have e1 : T.act (T.act p h) ((h⁻¹ * δ * h) * (h⁻¹ * n * h)) = T.act p h := by
      conv_rhs => rw [← e]
      rw [← T.act_mul, ← T.act_mul]; congr 1; group
    have e2 : T.act (T.act p' h) ((h⁻¹ * δ * h) * (h⁻¹ * n' * h)) = T.act p' h := by
      conv_rhs => rw [← e']
      rw [← T.act_mul, ← T.act_mul]; congr 1; group
    obtain ⟨m, h1, h2⟩ := M.lift_uniq v _ _ _ _ _ ((slope_iff hc δ).2 hS) H (inN_conj hc n hn)
      (inN_conj hc n' hn') e1 e2
    refine ⟨h * m * h⁻¹, inN_conj_inv hc' m h1, ?_⟩
    have e3 : p' = T.act (T.act p' h) h⁻¹ := by rw [← T.act_mul, mul_inv_cancel, T.act_one]
    rw [e3, h2, ← T.act_mul, ← T.act_mul]
    simp only [mul_assoc]
  lie := fun v p τ γ lam δ hU hH hS => by
    have hH' : (shift τ h).Hom (shift τ h) γ (I.φ lam) (h⁻¹ * δ * h).1 := by
      refine ⟨hH.1, hH.2.1, ?_⟩
      show UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * (τ.x * h.1) = (τ.x * h.1) * ((h.1)⁻¹ * δ.1 * h.1)
      rw [← mul_assoc, hH.2.2, mul_assoc τ.x, mul_assoc τ.x, mul_assoc (h.1)⁻¹, mul_inv_cancel_left]
    have := M.lie v _ _ γ lam _ (complexUniformisation_act_shift T hU h) hH' ((slope_iff hc δ).2 hS)
    rwa [hc] at this

theorem aff_C (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ)
    (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) (H : M.Aff) : (conjModel₂ M hK hc hc').Aff := fun v => by
  obtain ⟨U, h1, h2⟩ := H v
  exact ⟨U, h1, fun p hp => h2 (T.act p h) hp⟩
end Tw

theorem modelConj_holds : ModelConj := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ ψ' h M hK hψ
  have hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ := fun δ => by
    rw [← hψ, Tw.conj_conj']
  exact ⟨Tw.goodAt_conj hc, Tw.conjModel₂ M hK hc hψ, Tw.aff_C M hK hc hψ⟩
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitaryShimuraModels.ModelsAtPlaces
open UnitarySimilitudeShimura UnitarySimilitudeShimura.B1

section mat
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem integralMatrix_sub {a b : Matrix (Fin N) (Fin N) (Ew E w)} (ha : IsIntegralMatrix₅ a) (hb : IsIntegralMatrix₅ b) : IsIntegralMatrix₅ (a - b) := fun i j =>
  (Valuation.map_sub _ _ _).trans (max_le (ha i j) (hb i j))

theorem integralMatrix_add {a b : Matrix (Fin N) (Fin N) (Ew E w)} (ha : IsIntegralMatrix₅ a) (hb : IsIntegralMatrix₅ b) : IsIntegralMatrix₅ (a + b) := fun i j =>
  (Valuation.map_add _ _ _).trans (max_le (ha i j) (hb i j))

theorem integralMatrix_single (i j : Fin N) : IsIntegralMatrix₅ (Matrix.single i j (1 : Ew E w)) := fun a b => by
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [Matrix.single_apply, h]

theorem single_conj (x y : Matrix (Fin N) (Fin N) (Ew E w)) (i j a b : Fin N) :
    (x * Matrix.single i j (1 : Ew E w) * y) a b = x a i * y j b := by
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, mul_comm, ite_and]

theorem norm_scalar (hN : 1 < N) (g : GLw w N)
    (h : ∀ Y : GLw w N, IsIntegralMatrix₅ Y.val → IsIntegralMatrix₅ (Y⁻¹).val → IsIntegralMatrix₅ (g.val * Y.val * (g⁻¹).val)) :
    ∃ (c : Ew E w) (u : GLw w N), c ≠ 0 ∧ IsIntegralMatrix₅ u.val ∧ IsIntegralMatrix₅ (u⁻¹).val ∧ g.val = c • u.val := by
  let i₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨ab, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N × Fin N))
    (fun p => Valued.v (g.val p.1 p.2)) ⟨(i₀, i₀), Finset.mem_univ _⟩
  obtain ⟨a, b⟩ := ab
  have hmax' : ∀ i j, Valued.v (g.val i j) ≤ Valued.v (g.val a b) := fun i j => hmax (i, j) (Finset.mem_univ _)
  set c := g.val a b with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have hz : g.val = 0 := by
      refine Matrix.ext fun i j => ?_
      have := hmax' i j
      rw [h0, map_zero] at this
      exact (Valuation.zero_iff _).1 (le_zero_iff.1 this)
    have := g.mul_inv
    have h1 : (g.val * (g⁻¹).val) i₀ i₀ = (1 : Matrix (Fin N) (Fin N) (Ew E w)) i₀ i₀ := by
      rw [show g.val * (g⁻¹).val = 1 from g.mul_inv]
    rw [hz] at h1
    simp at h1
  let x : Matrix (Fin N) (Fin N) (Ew E w) := c⁻¹ • g.val
  let y : Matrix (Fin N) (Fin N) (Ew E w) := c • (g⁻¹).val
  have hgg : g.val * (g⁻¹).val = 1 := g.mul_inv
  have hgg' : (g⁻¹).val * g.val = 1 := g.inv_mul
  have hxy : x * y = 1 := by
    simp only [x, y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgg, inv_mul_cancel₀ hc0, mul_inv_cancel₀ hc0, one_smul]
  have hyx : y * x = 1 := by
    simp only [x, y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgg', inv_mul_cancel₀ hc0, mul_inv_cancel₀ hc0, one_smul]
  have hxint : IsIntegralMatrix₅ x := fun i j => by
    simp only [x, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [inv_mul_le_iff₀ (zero_lt_iff.2 (by simpa using hc0)), mul_one]
    exact hmax' i j
  have hxab : x a b = 1 := by simp [x, ← hc, inv_mul_cancel₀ hc0]
  have hconj : ∀ M : Matrix (Fin N) (Fin N) (Ew E w), g.val * M * (g⁻¹).val = x * M * y := fun M => by
    simp only [x, y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc0, mul_inv_cancel₀ hc0, one_smul]
  have hQ : ∀ i j : Fin N, i ≠ j → IsIntegralMatrix₅ (x * Matrix.single i j (1 : Ew E w) * y) := by
    intro i j hij
    have hEE : Matrix.single i j (1 : Ew E w) * Matrix.single i j (1 : Ew E w) = 0 := by
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    let Y : GLw w N := ⟨1 + Matrix.single i j 1, 1 - Matrix.single i j 1, by
      simp [mul_sub, add_mul, hEE], by simp [sub_mul, mul_add, hEE]⟩
    have h1 := h Y (integralMatrix_add isIntegralLocalMatrix_one (integralMatrix_single i j)) (integralMatrix_sub isIntegralLocalMatrix_one (integralMatrix_single i j))
    rw [hconj] at h1
    have h2 : x * Y.val * y = 1 + x * Matrix.single i j 1 * y := by
      simp [Y, mul_add, add_mul, hxy]
    rw [h2] at h1
    have := integralMatrix_sub h1 (isIntegralLocalMatrix_one (E := E) (w := w) (n := Fin N))
    simpa using this
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, j₀ ≠ b := by
    by_cases hb : b = i₀
    · exact ⟨⟨1, hN⟩, fun e => by rw [hb] at e; simpa [i₀, Fin.ext_iff] using e⟩
    · exact ⟨i₀, fun e => hb e.symm⟩
  have hyint : IsIntegralMatrix₅ y := by
    intro j b'
    by_cases hj : j = b
    · subst hj
      have h1 := isIntegralLocalMatrix_mul (hQ j j₀ hj₀.symm) (hQ j₀ j hj₀)
      have e : x * Matrix.single j j₀ (1 : Ew E w) * y * (x * Matrix.single j₀ j 1 * y) = x * Matrix.single j j 1 * y := by
        calc _ = x * Matrix.single j j₀ (1 : Ew E w) * (y * x) * Matrix.single j₀ j 1 * y := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hyx, Matrix.mul_one, Matrix.mul_assoc x, Matrix.single_mul_single_same, mul_one]
      rw [e] at h1
      have := h1 a b'
      rwa [single_conj, hxab, one_mul] at this
    · have := hQ b j (Ne.symm hj) a b'
      rwa [single_conj, hxab, one_mul] at this
  exact ⟨c, ⟨x, y, hxy, hyx⟩, hc0, hxint, hyint, by
    simp only [x, smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
end mat
end UnitaryShimuraModels.ModelsAtPlaces
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitaryShimuraModels.ModelsAtPlaces
open UnitarySimilitudeShimura UnitarySimilitudeShimura.B1

theorem mem_conjSubgroup₂ {G : Type} [Group G] (g : G) (K : Subgroup G) (x : G) : x ∈ cj g K ↔ g⁻¹ * x * g ∈ K := by
  rw [cj, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem isOpen_conjSubgroup₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) {K : Subgroup G}
    (h : IsOpen (K : Set G)) : IsOpen (cj g K : Set G) := by
  have e : (cj g K : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' (K : Set G) := by
    ext x; exact mem_conjSubgroup₂ g K x
  rw [e]
  exact h.preimage (by fun_prop)

theorem conjSubgroup_eq_self {G : Type} [Group G] {g : G} {K : Subgroup G} (h : g ∈ K) : cj g K = K := by
  ext x
  rw [mem_conjSubgroup₂]
  constructor
  · intro hx
    have := K.mul_mem (K.mul_mem h hx) (K.inv_mem h)
    simpa [mul_assoc] using this
  · intro hx
    exact K.mul_mem (K.mul_mem (K.inv_mem h) hx) h

section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {E₀ : Fld}

theorem atPlace_mul {a b : UnitarySimilitudeGroupType B C} (ha : AtW w a) (hb : AtW w b) : AtW w (a * b) := by
  obtain ⟨g, hg, e⟩ := ha
  obtain ⟨g', hg', e'⟩ := hb
  exact ⟨g * g', mul_mem hg hg', by simp [e, e']⟩

theorem atPlace_inv {a : UnitarySimilitudeGroupType B C} (ha : AtW w a) : AtW w a⁻¹ := by
  obtain ⟨g, hg, e⟩ := ha
  exact ⟨g⁻¹, inv_mem hg, by simp [e]⟩

theorem conj_eq_self_of_isCz (h δ : UnitarySimilitudeGroupType B C) {a : ℚ} (hz : IsOppositeCentral E₀ w a δ) : h * δ * h⁻¹ = δ := by
  obtain ⟨z, hz, -⟩ := hz
  have hc : ((h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)).val * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by
    rw [hz]; exact (cen z _).symm
  have : h * δ = δ * h := Subtype.ext (Units.ext hc)
  rw [this, mul_inv_cancel_right]

theorem localComponent_conj₂ (ψ : Spl B N w) (h δ : UnitarySimilitudeGroupType B C) : cw ψ (h * δ * h⁻¹) = cw ψ h * cw ψ δ * cw ψ h⁻¹ := by
  rw [splitComponent_mul, splitComponent_mul]

theorem good_conj {K : Subgroup (UnitarySimilitudeGroupType B C)} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeGroupType B C} (hA : AtW w h)
    (hcw : ∀ δ, cw ψ' (h * δ * h⁻¹) = cw ψ δ) (hg : GoodAt E₀ K ψ') : GoodAt E₀ (cj h⁻¹ K) ψ := by
  refine ⟨fun δ hδ => ?_, fun δ hδ h1 h2 => ?_, fun a δ ha hz => ?_⟩
  · rw [mem_conjSubgroup₂, inv_inv] at hδ
    rw [← hcw]
    exact hg.1 _ hδ
  · rw [mem_conjSubgroup₂, inv_inv]
    refine hg.2.1 _ (atPlace_mul (atPlace_mul hA hδ) (atPlace_inv hA)) (by rw [hcw]; exact h1) ?_
    have : (h * δ * h⁻¹)⁻¹ = h * δ⁻¹ * h⁻¹ := by group
    rw [this, hcw]
    exact h2
  · rw [mem_conjSubgroup₂, inv_inv, conj_eq_self_of_isCz h δ hz]
    exact hg.2.2 a δ ha hz

def matrixConjAlgEquiv {F : Type} [Field F] (g : GL (Fin N) F) : Matrix (Fin N) (Fin N) F ≃ₐ[F] Matrix (Fin N) (Fin N) F :=
  AlgEquiv.ofAlgHom
    { toFun := fun m => g.val * m * (g⁻¹).val
      map_one' := by simp
      map_mul' := fun a b => by
        calc _ = g.val * a * ((g⁻¹).val * g.val) * b * (g⁻¹).val := by simp [mul_assoc]
          _ = _ := by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, add_mul]
      commutes' := fun a => by
        simp [Algebra.algebraMap_eq_smul_one] }
    { toFun := fun m => (g⁻¹).val * m * g.val
      map_one' := by simp
      map_mul' := fun a b => by
        calc _ = (g⁻¹).val * a * (g.val * (g⁻¹).val) * b * g.val := by simp [mul_assoc]
          _ = _ := by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, add_mul]
      commutes' := fun a => by
        simp [Algebra.algebraMap_eq_smul_one] }
    (by ext1 m; simp [mul_assoc]) (by ext1 m; simp [mul_assoc])

theorem matrixConjAlgEquiv_apply {F : Type} [Field F] (g : GL (Fin N) F) (m : Matrix (Fin N) (Fin N) F) :
    matrixConjAlgEquiv g m = g.val * m * (g⁻¹).val := rfl

theorem exists_spl (ψ : Spl B N w) (h : UnitarySimilitudeGroupType B C) : ∃ ψ₁ : Spl B N w, ∀ δ, cw ψ₁ (h * δ * h⁻¹) = cw ψ δ := by
  refine ⟨ψ.trans (matrixConjAlgEquiv (cwG ψ h)⁻¹), fun δ => ?_⟩
  have : ∀ x : UnitarySimilitudeGroupType B C, cw (ψ.trans (matrixConjAlgEquiv (cwG ψ h)⁻¹)) x = ((cwG ψ h)⁻¹).val * cw ψ x * (((cwG ψ h)⁻¹)⁻¹).val := fun x => rfl
  rw [this, localComponent_conj₂, ← val_splitComponentGL ψ h, ← val_splitComponentGL ψ h⁻¹, map_inv, inv_inv]
  have e1 : ((cwG ψ h)⁻¹).val * (cwG ψ h).val = 1 := (cwG ψ h).inv_mul
  have e2 : ((cwG ψ h)⁻¹).val * (cwG ψ h).val = 1 := (cwG ψ h).inv_mul
  calc _ = (((cwG ψ h)⁻¹).val * (cwG ψ h).val) * cw ψ δ * (((cwG ψ h)⁻¹).val * (cwG ψ h).val) := by
        simp only [mul_assoc]
    _ = _ := by rw [e1, one_mul, mul_one]

theorem good_move (hN : 1 < N) (ψ ψ₁ : Spl B N w) (a : GLw w N →* UnitarySimilitudeGroupType B C) (inc : IsInc ψ a) (K : Subgroup (UnitarySimilitudeGroupType B C))
    (g₁ : UnitarySimilitudeGroupType B C) (hg : ∀ δ, cw ψ₁ δ = cw ψ (g₁ * δ * g₁⁻¹)) (hK : GoodAt E₀ K ψ) (hK₁ : GoodAt E₀ K ψ₁) :
    ∃ e ∈ K, ∀ δ, cw ψ (e * δ * e⁻¹) = cw ψ₁ δ := by
  have hcw : ∀ Y : GLw w N, cw ψ (a Y) = Y.val := fun Y => by rw [← val_splitComponentGL, (inc Y).2]
  have hcw' : ∀ Y : GLw w N, cw ψ (a Y)⁻¹ = (Y⁻¹).val := fun Y => by rw [← map_inv, hcw]
  have hmem : ∀ Y : GLw w N, IsIntegralMatrix₅ Y.val → IsIntegralMatrix₅ (Y⁻¹).val → a Y ∈ K := fun Y h1 h2 =>
    hK.2.1 _ (inc Y).1 (by rw [hcw]; exact h1) (by rw [hcw']; exact h2)
  obtain ⟨c, u, hc, hu, hu', hgu⟩ := norm_scalar hN (cwG ψ g₁) (fun Y h1 h2 => by
    have := hK₁.1 _ (hmem Y h1 h2)
    rw [hg, localComponent_conj₂, hcw] at this
    rw [val_splitComponentGL, ← map_inv, val_splitComponentGL]
    exact this)
  refine ⟨a u, hmem u hu hu', fun δ => ?_⟩
  rw [localComponent_conj₂, hcw, hcw', hg, localComponent_conj₂, ← val_splitComponentGL ψ g₁, ← val_splitComponentGL ψ g₁⁻¹, map_inv]
  have hinv : ((cwG ψ g₁)⁻¹).val = c⁻¹ • (u⁻¹).val := by
    have h1 : (cwG ψ g₁).val * (c⁻¹ • (u⁻¹).val) = 1 := by
      rw [hgu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact u.mul_inv
    calc _ = ((cwG ψ g₁)⁻¹).val * ((cwG ψ g₁).val * (c⁻¹ • (u⁻¹).val)) := by rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, (cwG ψ g₁).inv_mul, one_mul]
  rw [hinv, hgu]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
end
end UnitaryShimuraModels.ModelsAtPlaces
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.PointsWithModels
open AbS
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
theorem proper_of {R : Type} [CommRing R] {X : SmallScheme₄} {f : X ⟶ Sp R} (h : IsProj f) : IsProper f := by
  obtain ⟨m, i, hi, rfl⟩ := h
  infer_instance

section ow
variable {k : Fld} [NumberField k] (w : HeightOneSpectrum (𝓞 k))
theorem toK_comp_eq_algebraMap : (UnitarySimilitudeShimura.LocalizedIntegers.toK w).comp (sW w) = algebraMap (𝓞 k) k := IsLocalization.lift_comp _
theorem toLocalRing_injective : Function.Injective (sW w) :=
  IsLocalization.injective (UnitarySimilitudeShimura.LocalizedIntegers w) w.asIdeal.primeCompl_le_nonZeroDivisors
theorem localRing_dvr : IsDiscreteValuationRing (UnitarySimilitudeShimura.LocalizedIntegers w) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot _
theorem charZero_ow : CharZero (UnitarySimilitudeShimura.LocalizedIntegers w) := charZero_of_injective_ringHom (toLocalRing_injective w)
theorem localRing_res (x : UnitarySimilitudeShimura.LocalizedIntegers w) : ∃ a, x - sW w a ∈ maximalIdeal (UnitarySimilitudeShimura.LocalizedIntegers w) := by
  haveI := w.isMaximal
  obtain ⟨a, ha⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (UnitarySimilitudeShimura.LocalizedIntegers w)).surjective
    (Ideal.Quotient.mk _ x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨a, Ideal.Quotient.eq.1 ha.symm⟩
theorem auxiliary_finiteness : Finite (ResidueField (UnitarySimilitudeShimura.LocalizedIntegers w)) := by
  haveI := w.isMaximal
  haveI : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (UnitarySimilitudeShimura.LocalizedIntegers w)).toEquiv
theorem localRing_unit {x : 𝓞 k} (hx : x ∉ w.asIdeal) : IsUnit (sW w x) :=
  IsLocalization.map_units (UnitarySimilitudeShimura.LocalizedIntegers w) (⟨x, hx⟩ : w.asIdeal.primeCompl)
abbrev localRingAlgebra₂ : Algebra (UnitarySimilitudeShimura.LocalizedIntegers w) k := (UnitarySimilitudeShimura.LocalizedIntegers.toK w).toAlgebra
theorem localRing_frac : letI := localRingAlgebra₂ w; IsFractionRing (UnitarySimilitudeShimura.LocalizedIntegers w) k := by
  letI := localRingAlgebra₂ w
  haveI : IsScalarTower (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) k := IsScalarTower.of_algebraMap_eq' (toK_comp_eq_algebraMap w).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization w.asIdeal.primeCompl _ _
theorem over_ex : Nonempty (UnitarySimilitudeShimura.Over k w) := by
  haveI := w.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 k) Zb)]; exact bot_le)
  exact ⟨P, hP, e.symm⟩
theorem nat_not {D : Dat k} (l : Loc D w) {n : ℕ} (hn : ¬ l.p ∣ n) : (n : 𝓞 k) ∉ w.asIdeal := by
  simpa using (LocalAnnihilatorLattice.etaleCentral_natCast l hn).1
theorem ok_of_good₂ {D : Dat k} (l : Loc D w) {i : Lev D} (hi : l.Good i) : i.Ok (sW w) :=
  ⟨by simpa using localRing_unit w (nat_not w l hi.1), by simpa using localRing_unit w (nat_not w l hi.2.1), localRing_unit w l.dis_notMem⟩
end ow

theorem fe_bcMap_of_finite_etale {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X C X' C' : SmallScheme₄} {f : X ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} {g : C ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}
    {c : C ⟶ X} (hc : c ≫ f = g) {f' : X' ⟶ Sp k} {g' : C' ⟶ Sp k} {e : X' ⟶ X} {j : C' ⟶ C} {a : C' ⟶ X'}
    (he : IsPullback e f' f (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w))) (hj : IsPullback j g' g (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w))) (ha : a ≫ f' = g')
    (hs : j ≫ c = a ≫ e) (h1 : IsFinite a) (h2 : Etale a) : UnitarySimilitudeShimura.IsFiniteEtale (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c hc) := by
  have p1 : IsPullback j a c e := IsPullback.of_bot (by rw [ha, hc]; exact hj) hs he
  have q : spm (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = spm (algebraMap k Qb) ≫ spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w) := specMap_comp₂₈ _ _
  let m : UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ⟶ X' := he.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spm (algebraMap k Qb))
    (by rw [pullback.condition, Category.assoc, ← q])
  have b1 : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c hc ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c := pullback.lift_fst _ _ _
  have b2 : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c hc ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have p2 : IsPullback (pullback.fst g (spm (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c hc) c (pullback.fst _ _) :=
    IsPullback.of_bot (by rw [b2, hc]; exact IsPullback.of_hasPullback _ _) b1.symm (IsPullback.of_hasPullback _ _)
  have hm : m ≫ e = pullback.fst _ _ := he.lift_fst _ _ _
  have w1 : pullback.fst g (spm (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) ≫ c = (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c hc ≫ m) ≫ e := by
    rw [Category.assoc, hm, b1]
  have p3 : IsPullback (p1.lift _ _ w1) (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c hc) a m :=
    IsPullback.of_right (by rw [p1.lift_fst, hm]; exact p2) (p1.lift_snd _ _ _) p1
  exact ⟨MorphismProperty.of_isPullback p3 h1, MorphismProperty.of_isPullback p3 h2⟩

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T)
def IsTowerModelIso {s₀ : 𝓞 c.k →+* c.k} {i : Lev c.D} (S : Sh i s₀) (e : T.S (c.b.K i) ≅ S.X) : Prop :=
  e.hom ≫ S.f = T.f _ ∧ ∀ p u, IsImageAtLevel₂ i p u → (T.pt (c.b.K i) (L.cls p)).1 ≫ e.hom ≫ S.c = S.pt (algebraMap c.k Qb) u
theorem iso_ex {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _) {i : Lev c.D} (S : Sh i s₀) : ∃ e, IsTowerModelIso L S e := by
  subst hs; exact L.iso i S
include L in
theorem smK (i : Lev c.D) : T.sm (c.b.K i) := (L.sm _).2 ⟨i, 1, by ext; simp [cj]⟩
theorem mem_K {i : Lev c.D} {a : c.D.G} : c.b.eG a ∈ c.b.K i ↔ a ∈ i.K :=
  Subgroup.mem_map_iff_mem c.b.eG.injective
theorem dis_ne_zero {k : Type} [Field k] [NumberField k] (D : Dat k) : D.dis ≠ 0 := sub_ne_zero.2 D.a_ne

theorem exists_heckeMap_eq_transition₂ (gf : GenFib) (hm : HeckeMap) (gl : Glue) (en : Entry) {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _)
    {i j : Lev c.D} (Sj : Sh j s₀) (Si : Sh i s₀) {ej ei} (hj : IsTowerModelIso L Sj ej) (hi : IsTowerModelIso L Si ei)
    (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) (h₁ h₂ h₃) : ∃ a, IsHeckeMap₂ Sj Si (c.b.eG.symm g) a ∧ IsFinite a ∧ Etale a ∧
      ej.hom ≫ a = T.t g (c.b.K j) (c.b.K i) h₁ h₂ h₃ ≫ ei.hom := by
  subst hs
  obtain ⟨δ, rfl⟩ := c.b.eG.surjective g
  have inj : Function.Injective (algebraMap (𝓞 c.k) c.k) := RingOfIntegers.coe_injective
  have pr : ∀ (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)), IsProper S.f :=
    fun i S => proper_of (gf c _ _ inj i S)
  obtain ⟨a, a1, a2, a3, -⟩ := hm _ c.D _ _ inj pr j i δ Sj Si fun a ha => by
    have := h₃ _ (mem_K.2 ha)
    rwa [← map_inv, ← map_mul, ← map_mul, mem_K] at this
  rw [MulEquiv.symm_apply_apply]
  refine ⟨a, a1, a2, a3, ?_⟩
  rw [← Iso.eq_inv_comp]
  haveI := pr _ Sj
  haveI := pr _ Si
  haveI := Sj.red
  haveI := Si.cl
  refine (gl c.k Qb (algebraMap _ _) _ _ Sj.f Si.f).1 inferInstance _ _ a1.1 ?_ fun x hx => ?_
  · rw [Category.assoc, Category.assoc, hi.1, T.t_over, ← hj.1, Iso.inv_hom_id_assoc]
  · obtain ⟨y, hy⟩ := T.pt_surj _ h₁ ⟨x ≫ ej.inv, by rw [← hj.1, Category.assoc, Iso.inv_hom_id_assoc]; exact hx⟩
    obtain ⟨p, rfl⟩ := L.surj y
    obtain ⟨p', hp'⟩ := L.surj (T.act (L.cls p) (c.b.eG δ))
    obtain ⟨u, hu⟩ := en _ c.D _ _ j p
    obtain ⟨u', hu'⟩ := en _ c.D _ _ i p'
    have e1 : (T.pt (c.b.K j) (L.cls p)).1 = x ≫ ej.inv := congrArg Subtype.val hy
    have e2 := hj.2 p u hu
    rw [e1, Category.assoc, Iso.inv_hom_id_assoc] at e2
    have e3 := a1.2 Qb _ p p' u u' x ((L.rel _ _ _).1 hp') hu hu' e2
    rw [← cancel_mono Si.c, Category.assoc, e3, ← hi.2 p' u' hu', hp', ← T.pt_t _ _ _ h₁ h₂ h₃, e1]
    simp

theorem conj_iso {K' : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C)} (h₁ : T.sm K') : ∃ (j : Lev c.D) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C)
    (ε : T.S K' ≅ T.S (c.b.K j)), ε.hom ≫ T.f _ = T.f _ ∧ ∀ g K h₂ h₃, ∃ h₄,
      ε.hom ≫ T.t (h⁻¹ * g) _ K (smK L j) h₂ h₄ = T.t g K' K h₁ h₂ h₃ := by
  obtain ⟨j, h, rfl⟩ := (L.sm _).1 h₁
  have m1 : ∀ a ∈ cj h (c.b.K j), h⁻¹ * a * h ∈ c.b.K j := by
    rintro _ ⟨a, ha, rfl⟩; simpa [mul_assoc] using ha
  have m2 : ∀ a ∈ c.b.K j, h⁻¹⁻¹ * a * h⁻¹ ∈ cj h (c.b.K j) := fun a ha => ⟨a, ha, by simp⟩
  refine ⟨j, h, ⟨T.t h _ _ h₁ (smK L j) m1, T.t h⁻¹ _ _ (smK L j) h₁ m2, ?_, ?_⟩, T.t_over _ _ _ _ _ _,
    fun g K h₂ h₃ => ⟨fun a ha => ?_, ?_⟩⟩
  · rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (by simp), T.t_mem _ _ _ _ (by simp)]
  · rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (by simp), T.t_mem _ _ _ _ (by simp)]
  · have := h₃ _ (m2 a ha)
    simpa [mul_assoc] using this
  · rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (by simpa using h₃)]
    congr 1; simp
end UnitaryShimuraModels.PointsWithModels
end
end
section
open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
noncomputable section
namespace UnitaryShimuraModels
namespace UniformisationClosure

theorem sel {α ι : Type} (S : Set ι) (hS : S.Countable) (R : α → ι → Prop) :
    ∃ (Cd : Type) (_ : Countable Cd) (f : α → Cd), ∀ a a', (∃ e ∈ S, R a e) → (∃ e ∈ S, R a' e) →
      f a = f a' → ∃ e, R a e ∧ R a' e := by
  classical
  have := hS.to_subtype
  refine ⟨Option S, inferInstance, fun a => if h : ∃ e ∈ S, R a e then
    some ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else none, ?_⟩
  intro a a' h h' he
  simp only [dif_pos h, dif_pos h', Option.some.injEq, Subtype.mk.injEq] at he
  exact ⟨_, (Classical.choose_spec h).2, he ▸ (Classical.choose_spec h').2⟩

instance countable_algebraicNumbers : Countable Qb := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb
  rw [← Cardinal.mk_le_aleph0_iff]
  exact h.trans (max_le Cardinal.mk_le_aleph0 le_rfl)

theorem countable_units (k : Fld) (B : Type) [DivisionRing B] [Algebra k B] [FiniteDimensional k B] :
    Countable Bˣ := by
  have : Countable B := (Module.finBasis k B).equivFun.injective.countable
  exact Function.Injective.countable (f := fun u : Bˣ => (u : B)) Units.val_injective

variable (c : UnitaryAlgebraSetting)

theorem v_ne (t : c.Tri) : t.v ≠ 0 := by
  intro h
  have := t.line
  simp [h] at this

theorem code (i : Lev c.D) (hr : i.r = 0) (δ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B) (τ : c.Tri) (γ : c.Bˣ) (lam : ℂ)
    (hom : τ.Hom τ γ lam δ) (hd : (minpoly c.k (γ : c.B)).natDegree = c.D.N) :
    ∃ (Cd : Type) (_ : Countable Cd) (f : c.Tri → Cd), ∀ (t₁ t₂ : c.Tri) (γ₁ γ₂ : c.Bˣ) (l₁ l₂ : ℂ),
      t₁.Hom t₁ γ₁ l₁ δ → t₂.Hom t₂ γ₂ l₂ δ → f t₁ = f t₂ →
      ∃ (z : ℂ) (a : c.D.G), a ∈ i.K ∧ t₂.Hom t₁ 1 z (c.b.eG a).1 := by
  classical
  have descentField1 := c.dat.central
  have hcB := countable_units c.k c.B
  have heig := fun (g : c.Bˣ) (h : (minpoly c.k (g : c.B)).natDegree = c.D.N) =>
    eig_finite (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ c.I.arch.1 (g : c.B) h
  choose! F hFfin hF using heig
  let E : Set (Fin c.D.N → ℂ) := ⋃ g : c.Bˣ, ⋃ (_ : (minpoly c.k (g : c.B)).natDegree = c.D.N), F g
  have hE : E.Countable := Set.countable_iUnion fun g => Set.countable_iUnion fun h => (hFfin g h).countable
  obtain ⟨C₁, _, f₁, hf₁⟩ := sel E hE (fun (t : c.Tri) e => ∃ z : ℂ, t.v = z • e)
  obtain ⟨C₀, _, f₀, hf₀⟩ := countable_cosets c.D i hr
  let x₀ : c.Bˣ → UnitaryTraceComparison.FiniteAdelicUnits c.k c.B := fun b => if h : ∃ t : c.Tri, t.β = b then (Classical.choose h).x else 1
  have hx₀ : ∀ t : c.Tri, ∃ ν, UnitarySimilitudeShimura.Sim c.C (t.β : c.B) (x₀ t.β) ν := by
    intro t
    have h : ∃ t' : c.Tri, t'.β = t.β := ⟨t, rfl⟩
    simp only [x₀, dif_pos h]
    have := (Classical.choose h).sim
    rwa [Classical.choose_spec h] at this
  let gu : c.Tri → UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C := fun t => ⟨(x₀ t.β)⁻¹ * t.x, by
    obtain ⟨ν₁, h1⟩ := hx₀ t
    obtain ⟨ν₂, h2⟩ := t.sim
    exact ⟨_, sim_quot h1 h2⟩⟩
  refine ⟨c.Bˣ × C₁ × C₀, inferInstance, fun t => (t.β, f₁ t, f₀ (c.b.eG.symm (gu t))), ?_⟩
  intro t₁ t₂ γ₁ γ₂ l₁ l₂ h₁ h₂ he
  obtain ⟨eβ, e₁, e₀⟩ : t₁.β = t₂.β ∧ f₁ t₁ = f₁ t₂ ∧ f₀ (c.b.eG.symm (gu t₁)) = f₀ (c.b.eG.symm (gu t₂)) := by
    simpa using he
  have hline : ∀ (t : c.Tri) (g : c.Bˣ) (l : ℂ), t.Hom t g l δ → ∃ e ∈ E, ∃ z : ℂ, t.v = z • e := by
    intro t g l ht
    have hm := minpoly_conj hom.2.2 ht.2.2
    have hdg : (minpoly c.k (g : c.B)).natDegree = c.D.N := by rw [hm, hd]
    obtain ⟨e, he, z, hz⟩ := hF g hdg t.v l (v_ne c t) ht.2.1
    exact ⟨e, Set.mem_iUnion.2 ⟨g, Set.mem_iUnion.2 ⟨hdg, he⟩⟩, z, hz⟩
  obtain ⟨e, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hf₁ t₁ t₂ (hline _ _ _ h₁) (hline _ _ _ h₂) e₁
  have hz₁0 : z₁ ≠ 0 := by
    rintro rfl
    exact v_ne c t₁ (by simpa using hz₁)
  refine ⟨z₂ / z₁, (c.b.eG.symm (gu t₁))⁻¹ * c.b.eG.symm (gu t₂), hf₀ _ _ e₀, ?_, ?_, ?_⟩
  · refine ⟨1, one_pos, ?_⟩
    simp [eβ]
  · simp [hz₁, hz₂, smul_smul, div_mul_cancel₀ _ hz₁0]
  · have h3 : ((c.b.eG ((c.b.eG.symm (gu t₁))⁻¹ * c.b.eG.symm (gu t₂))).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B) =
        ((x₀ t₁.β)⁻¹ * t₁.x)⁻¹ * ((x₀ t₂.β)⁻¹ * t₂.x) := by
      simp [gu]
    rw [h3, eβ, map_one, one_mul]
    group

end UniformisationClosure
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace UniformisationClosure
variable (c : UnitaryAlgebraSetting)

def levelThreeFour₂ : Lev c.D := ⟨3, 4, 0, 1, Fin.elim0, by norm_num, by norm_num, one_pos, fun s => s.elim0⟩

theorem datum_dis_ne_zero : c.D.dis ≠ 0 := sub_ne_zero.2 c.D.a_ne

theorem unit_of_inj {Ω : Type} [Field Ω] (s : 𝓞 c.k →+* Ω) (hs : Function.Injective s) : IsUnit (s c.D.dis) :=
  IsUnit.mk0 _ fun h => datum_dis_ne_zero c (hs (by rw [h, map_zero]))

theorem sQ_inj : Function.Injective (sQ c.k) :=
  (algebraMap c.k Qb).injective.comp (RingOfIntegers.coe_injective)

theorem sC_inj : Function.Injective (sC c.k c.I.φ) := c.I.φ.injective.comp (sQ_inj c)

theorem delta_mem {τ : c.Tri} {γ : c.Bˣ} {lam : ℂ} {δ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B} (hom : τ.Hom τ γ lam δ) :
    δ ∈ UnitarySimilitudeShimura.GUs c.B c.C := by
  obtain ⟨q, hq, hβ⟩ := hom.1
  obtain ⟨ν, hν⟩ := τ.sim
  have h1 := sim_quot hν (sim_hom hq.ne' hβ hν)
  rw [hom.2.2, inv_mul_cancel_left] at h1
  exact ⟨_, h1⟩

theorem pts_countable (ue : UniformisationExists₂) (ui : UnIff) (lv : LevelStructureCalculus) (i : Lev c.D) (hr : i.r = 0)
    {s₀ : 𝓞 c.k →+* c.k} (S : Sh i s₀) (s : c.k →+* ℂ) (δ₀ : c.D.G)
    {τ : c.Tri} {γ : c.Bˣ} {lam : ℂ} (hom : τ.Hom τ γ lam (c.b.eG δ₀).1)
    (hd : (minpoly c.k (γ : c.B)).natDegree = c.D.N) :
    {x : Sp ℂ ⟶ S.X | ∃ (q : c.ComplexInfiniteLevelPoint) (u : NaiveModuliObject₂ i ℂ), Rel δ₀ q q ∧ IsImageAtLevel₂ i q u ∧ x ≫ S.c = S.pt s u}.Countable := by
  obtain ⟨Cd, _, f, hf⟩ := code c i hr (c.b.eG δ₀).1 τ γ lam hom hd
  have key : ∀ x : {x : Sp ℂ ⟶ S.X | ∃ (q : c.ComplexInfiniteLevelPoint) (u : NaiveModuliObject₂ i ℂ), Rel δ₀ q q ∧ IsImageAtLevel₂ i q u ∧ x ≫ S.c = S.pt s u},
      ∃ (q : c.ComplexInfiniteLevelPoint) (u : NaiveModuliObject₂ i ℂ) (t : c.Tri) (γ₁ : c.Bˣ) (l₁ : ℂ), IsImageAtLevel₂ i q u ∧ x.1 ≫ S.c = S.pt s u ∧
        c.Un q t ∧ t.Hom t γ₁ l₁ (c.b.eG δ₀).1 := by
    rintro ⟨x, q, u, h1, h2, h3⟩
    obtain ⟨t, ht⟩ := ue c q
    obtain ⟨γ₁, l₁, hh⟩ := ((ui c).1 q q t t δ₀ ht ht).1 h1
    exact ⟨q, u, t, γ₁, l₁, h2, h3, ht, hh⟩
  choose q u t γ₁ l₁ h1 h2 h3 h4 using key
  have hinj : Function.Injective fun x => f (t x) := by
    intro x y he
    obtain ⟨z, a, ha, hh⟩ := hf _ _ _ _ _ _ (h4 x) (h4 y) he
    have hrel : Rel a (q x) (q y) := ((ui c).1 (q y) (q x) (t y) (t x) a (h3 y) (h3 x)).2 ⟨1, z, hh⟩
    have hunit := unit_of_inj c (sC c.k c.I.φ) (sC_inj c)
    have hiso := ((lv c.k c.D ℂ (sC c.k c.I.φ) i hunit).2.2 (q x) (q y) (u x) (u y) (h1 x) (h1 y)).2 ⟨a, ha, hrel⟩
    have hpt := (S.pt_iff s (u x) (u y)).2 hiso
    have : IsClosedImmersion S.c := S.cl
    have : Mono S.c := inferInstance
    exact Subtype.ext ((cancel_mono S.c).1 (by rw [h2 x, h2 y, hpt]))
  exact Set.countable_coe_iff.1 hinj.countable

end UniformisationClosure

theorem cmPointsAlgebraic_holds₃ (ue : UniformisationExists₂) (us : UniformisationSurjective₃) (ui : UnIff) (tc : TowerPointCalculus) (sx : ShEx) (en : Entry)
    (lv : LevelStructureCalculus) (rc : RelCalc) (ac : Act) (ob : ModuliObjectBaseChange) : CMPointsAlgebraic := by
  intro c τ γ lam δ hom hd
  obtain ⟨p, hp⟩ := us c τ
  let δ₀ : c.D.G := c.b.eG.symm ⟨δ, UniformisationClosure.delta_mem c hom⟩
  have heδ : (c.b.eG δ₀).1 = δ := by simp [δ₀]
  have hom' : τ.Hom τ γ lam (c.b.eG δ₀).1 := by rw [heδ]; exact hom
  have rel₀ : Rel δ₀ p p := ((ui c).1 p p τ τ δ₀ hp hp).2 ⟨γ, lam, hom'⟩
  let i := UniformisationClosure.levelThreeFour₂ c
  let s₀ : 𝓞 c.k →+* c.k := algebraMap (𝓞 c.k) c.k
  have hs₀ : Function.Injective s₀ := RingOfIntegers.coe_injective
  have hok : i.Ok s₀ := ⟨IsUnit.mk0 _ (by simp [i, UniformisationClosure.levelThreeFour₂]), IsUnit.mk0 _ (by simp [i, UniformisationClosure.levelThreeFour₂]),
    UniformisationClosure.unit_of_inj c s₀ hs₀⟩
  obtain ⟨⟨S⟩, -⟩ := sx c.k c.D i c.k s₀ hs₀ hok
  let ak : c.k →+* Qb := algebraMap c.k Qb
  let φ₀ : Qb →+* ℂ := c.I.φ
  let s : c.k →+* ℂ := φ₀.comp ak
  have hcnt := UniformisationClosure.pts_countable c ue ui lv i rfl S s δ₀ hom' hd
  have hC := UniformisationClosure.unit_of_inj c (sC c.k c.I.φ) (UniformisationClosure.sC_inj c)
  have hQ := UniformisationClosure.unit_of_inj c (sQ c.k) (UniformisationClosure.sQ_inj c)
  have lvC := lv c.k c.D ℂ (sC c.k c.I.φ) i hC
  obtain ⟨u, hu⟩ := en c.k c.D ℂ (sC c.k c.I.φ) i p
  obtain ⟨x, hx⟩ := (S.adm s u s.injective).2 ((lvC.1 u).2 ⟨p, hu⟩)
  have horb : {y : Sp ℂ ⟶ S.X | ∃ α : ℂ →+* ℂ, α.comp φ₀ = φ₀ ∧ y = spm α ≫ x} ⊆
      {x : Sp ℂ ⟶ S.X | ∃ (q : c.ComplexInfiniteLevelPoint) (u : NaiveModuliObject₂ i ℂ), Rel δ₀ q q ∧ IsImageAtLevel₂ i q u ∧ x ≫ S.c = S.pt s u} := by
    rintro y ⟨α, hα, rfl⟩
    have hαs : α.comp s = s := by rw [← RingHom.comp_assoc, hα]
    have hαC : α.comp (sC c.k c.I.φ) = sC c.k c.I.φ := by
      show (α.comp φ₀).comp _ = _
      rw [hα]
    obtain ⟨t1, t2, -, t4, -⟩ := tc c.k c.D ℂ ℂ (sC c.k c.I.φ) (sC c.k c.I.φ) α hαC hC
    obtain ⟨p', hb⟩ := t1 p
    obtain ⟨u', g, hg⟩ := (ob c.k c.D ℂ ℂ α).1 i u
    refine ⟨p', u', (t2 p p p' p' δ₀ hb hb).1 rel₀, t4 i p p' u u' g hb hg hu, ?_⟩
    have := S.pt_bc s α u u' g hg
    rw [hαs] at this
    rw [this, Category.assoc, hx]
  obtain ⟨x₀, rfl⟩ := UniformisationClosure.factor φ₀ x (hcnt.mono (horb.trans fun _ h => h))
  have hover : (x₀ ≫ S.c) ≫ S.π = spm ak := by
    have h1 : spm φ₀ ≫ (x₀ ≫ S.c) ≫ S.π = spm s := by
      have := S.pt_over s u
      rw [← hx, Category.assoc, Category.assoc] at this
      simpa using this
    have h2 : (spm (Spec.preimage ((x₀ ≫ S.c) ≫ S.π)).hom) = (x₀ ≫ S.c) ≫ S.π := Spec.map_preimage _
    set r := (Spec.preimage ((x₀ ≫ S.c) ≫ S.π)).hom
    rw [← h2] at h1 ⊢
    have h3 : spm (φ₀.comp r) = spm (φ₀.comp ak) := by
      have e : ∀ f : c.k →+* Qb, spm (φ₀.comp f) = spm φ₀ ≫ spm f := fun f => by
        simp [spm, CommRingCat.ofHom_comp, Spec.map_comp]
      rw [e r]; exact h1
    have h4 : φ₀.comp r = φ₀.comp ak := congrArg CommRingCat.Hom.hom (Spec.map_injective h3)
    have h5 : r = ak := RingHom.ext fun a => φ₀.injective (congrFun (congrArg DFunLike.coe h4) a)
    rw [h5]
  obtain ⟨u₀, hu₀⟩ := S.pt_surj ak (x₀ ≫ S.c) hover
  have adm₀ : u₀.Adm (sQ c.k) := (S.adm ak u₀ ak.injective).1 ⟨x₀, hu₀.symm⟩
  obtain ⟨p₀, hp₀⟩ := ((lv c.k c.D Qb (sQ c.k) i hQ).1 u₀).1 adm₀
  obtain ⟨q1, q2, -, q4, -⟩ := tc c.k c.D Qb ℂ (sQ c.k) (sC c.k c.I.φ) φ₀ rfl hQ
  obtain ⟨p₀', hb₀⟩ := q1 p₀
  obtain ⟨u₀', g₀, hg₀⟩ := (ob c.k c.D Qb ℂ φ₀).1 i u₀
  have hLv := q4 i p₀ p₀' u₀ u₀' g₀ hb₀ hg₀ hp₀
  have hpt : S.pt s u₀' = S.pt s u := by
    have h := S.pt_bc ak φ₀ u₀ u₀' g₀ hg₀
    rw [hu₀] at h
    exact h.trans (by rw [← hx, Category.assoc])
  obtain ⟨a, -, ha⟩ := (lvC.2.2 p₀' p u₀' u hLv hu).1 ((S.pt_iff s u₀' u).1 hpt)
  obtain ⟨p₁, hp₁⟩ := ac c.k c.D Qb (sQ c.k) p₀ a hQ
  obtain ⟨p₁', hb₁⟩ := q1 p₁
  have rel' : Rel a p₀' p₁' := (q2 p₀ p₁ p₀' p₁' a hb₀ hb₁).1 hp₁
  have R := rc c.k c.D ℂ (sC c.k c.I.φ)
  have r1 : Rel 1 p₁' p := by
    have := R.2.1 a⁻¹ a p₁' p₀' p (R.2.2.1 a p₀' p₁' rel') ha
    simpa using this
  have r2 : Rel 1 p p₁' := by
    have := R.2.2.1 1 p₁' p r1
    simpa using this
  exact ⟨p₁, p₁', hb₁, (ui c).2.2.1 p p₁' τ hp r2⟩

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
namespace GenericFibreUniqueness
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem isProj_baseChange₂ {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {X X' : SmallScheme₄} {f : X ⟶ Sp R}
    {f' : X' ⟶ Sp R'} {j : X' ⟶ X} (h : IsPullback j f' f (spm φ)) (hp : IsProj f) : IsProj f' := by
  obtain ⟨m, ι, hf, rfl⟩ := hp
  letI := φ.toAlgebra
  have hP : IsPullback (ProjSpace.map R R' m) (ProjSpace.π R' m) (ProjSpace.π R m) (spm φ) :=
    ProjSpace.isPullback_map R R' m
  let ι' := hP.lift (j ≫ ι) f' (by rw [Category.assoc, h.w])
  have hs : ι' ≫ ProjSpace.π R' m = f' := hP.lift_snd _ _ _
  have big : IsPullback j (ι' ≫ ProjSpace.π R' m) (ι ≫ ProjSpace.π R m) (spm φ) := by rw [hs]; exact h
  have sq : IsPullback j ι' ι (ProjSpace.map R R' m) :=
    IsPullback.of_bot big (hP.lift_fst _ _ _).symm hP
  exact ⟨m, ι', MorphismProperty.of_isPullback (P := @IsFinite) sq hf, hs⟩

theorem isProj_iso {R : Type} [CommRing R] {X X' : SmallScheme₄} {f : X ⟶ Sp R} {f' : X' ⟶ Sp R} (e : X' ≅ X)
    (h : e.hom ≫ f = f') (hp : IsProj f) : IsProj f' := by
  obtain ⟨m, ι, hf, rfl⟩ := hp
  exact ⟨m, e.hom ≫ ι, inferInstance, by rw [Category.assoc, h]⟩

variable {k : Fld} [NumberField k]

instance localRing_dvr (w : FinitePlace₂ k) : IsDiscreteValuationRing (UnitarySimilitudeShimura.LocalizedIntegers w) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot (UnitarySimilitudeShimura.LocalizedIntegers w)

theorem injective_toLocalRing (w : FinitePlace₂ k) : Function.Injective (sW w) :=
  IsLocalization.injective (UnitarySimilitudeShimura.LocalizedIntegers w) w.asIdeal.primeCompl_le_nonZeroDivisors

theorem localRing_unit (w : FinitePlace₂ k) {x : 𝓞 k} (h : x ∉ w.asIdeal) : IsUnit (sW w x) :=
  IsLocalization.map_units (UnitarySimilitudeShimura.LocalizedIntegers w) (⟨x, h⟩ : w.asIdeal.primeCompl)

instance localRingAtPlace_charZero (w : FinitePlace₂ k) : CharZero (UnitarySimilitudeShimura.LocalizedIntegers w) := charZero_of_injective_ringHom (injective_toLocalRing w)

theorem localRing_res (w : FinitePlace₂ k) (x : UnitarySimilitudeShimura.LocalizedIntegers w) : ∃ a : 𝓞 k, x - sW w a ∈ maximalIdeal (UnitarySimilitudeShimura.LocalizedIntegers w) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (UnitarySimilitudeShimura.LocalizedIntegers w)).symm (Ideal.Quotient.mk _ x))
  refine ⟨a, ?_⟩
  have := congrArg (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (UnitarySimilitudeShimura.LocalizedIntegers w)) ha
  rw [RingEquiv.apply_symm_apply, IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk] at this
  exact Ideal.Quotient.eq.1 this.symm

instance auxiliary_finiteness (w : FinitePlace₂ k) : Finite (ResidueField (UnitarySimilitudeShimura.LocalizedIntegers w)) := by
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (UnitarySimilitudeShimura.LocalizedIntegers w)).toEquiv

@[reducible] def localRingAlgebra (w : FinitePlace₂ k) : Algebra (UnitarySimilitudeShimura.LocalizedIntegers w) k := (UnitarySimilitudeShimura.LocalizedIntegers.toK w).toAlgebra

theorem toK_comp_toLocalRing (w : FinitePlace₂ k) : (UnitarySimilitudeShimura.LocalizedIntegers.toK w).comp (sW w) = algebraMap (𝓞 k) k :=
  RingHom.ext fun x => IsLocalization.lift_eq (M := w.asIdeal.primeCompl) (S := UnitarySimilitudeShimura.LocalizedIntegers w) _ x

theorem localRing_frac (w : FinitePlace₂ k) : letI := localRingAlgebra w; IsFractionRing (UnitarySimilitudeShimura.LocalizedIntegers w) k := by
  letI := localRingAlgebra w
  have : IsScalarTower (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) k := IsScalarTower.of_algebraMap_eq fun x =>
    (RingHom.congr_fun (toK_comp_toLocalRing w) x).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization w.asIdeal.primeCompl (UnitarySimilitudeShimura.LocalizedIntegers w) k

variable {D : Dat k} {i : Lev D}

theorem to_k (hSE : ShEx) (w : FinitePlace₂ k) (hok : i.Ok (sW w)) (S₁ : Sh i (sW w)) :
    ∃ (S₂ : Sh i (algebraMap (𝓞 k) k)) (j : S₂.X ⟶ S₁.X),
      letI := localRingAlgebra w; IsPullback j S₂.f S₁.f (spm (algebraMap (UnitarySimilitudeShimura.LocalizedIntegers w) k)) := by
  letI := localRingAlgebra w
  have := localRing_frac w
  obtain ⟨S', -, j, h, -⟩ := (hSE k D i (UnitarySimilitudeShimura.LocalizedIntegers w) (sW w) (injective_toLocalRing w) hok).2 S₁ |>.1 k (nonZeroDivisors _)
  have e : (algebraMap (UnitarySimilitudeShimura.LocalizedIntegers w) k).comp (sW w) = algebraMap (𝓞 k) k := toK_comp_toLocalRing w
  revert S' j
  rw [e]
  exact fun S' j h => ⟨S', j, h⟩

end GenericFibreUniqueness
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
namespace GenericFibreUniqueness
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {k : Fld} [NumberField k]

theorem finite_mem (a : 𝓞 k) (ha : a ≠ 0) : {w : FinitePlace₂ k | a ∈ w.asIdeal}.Finite := by
  have := Ideal.finite_factors (R := 𝓞 k) (I := Ideal.span {a}) (by simpa using ha)
  exact this.subset fun w hw => Ideal.dvd_span_singleton.2 hw

theorem pick (hMW : InfinitelyManySplitPlaces) {E₀ : Fld} [IsCMField k] (hb : UnitarySimilitudeShimura.Base k E₀) (R : Finset (Pl k)) (a : 𝓞 k) (ha : a ≠ 0) :
    ∃ w ∉ R, a ∉ w.asIdeal ∧ UnitarySimilitudeShimura.SplitE E₀ w := by
  classical
  obtain ⟨w, hw, p, -, -, hs, -⟩ := hMW k E₀ hb (R ∪ (finite_mem a ha).toFinset)
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or] at hw
  exact ⟨w, hw.1, hw.2, hs⟩

variable {D : Dat k}

theorem of_not_mem {i : Lev D} (w : FinitePlace₂ k) (h1 : ((i.n : 𝓞 k)) ∉ w.asIdeal) (h2 : ((i.t : 𝓞 k)) ∉ w.asIdeal)
    (h3 : D.dis ∉ w.asIdeal) : i.Ok (sW w) :=
  ⟨by simpa using localRing_unit w h1, by simpa using localRing_unit w h2, localRing_unit w h3⟩

theorem setup (hMW : InfinitelyManySplitPlaces) (c : UnitaryAlgebraSetting) (i : Lev c.D) (R : Finset (Pl c.k)) :
    ∃ (dv : Div c.D) (w : FinitePlace₂ c.k), w ∉ R ∧ UnitarySimilitudeShimura.SplitE c.E₀ w ∧ i.Ok (sW w) ∧ IsUnit ((dv.l : ℕ) : UnitarySimilitudeShimura.LocalizedIntegers w) := by
  obtain ⟨s, hs⟩ := c.dat.ne
  obtain ⟨dv, -⟩ := c.div s hs
  have hn : i.n ≠ 0 := by have := i.hn; omega
  have ht : i.t ≠ 0 := by have := i.ht; omega
  have hl : dv.l ≠ 0 := dv.prime.ne_zero
  obtain ⟨w, hw, ha, hsp⟩ := pick hMW c.base R ((i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * (dv.l : 𝓞 c.k)) (by
    simp [hn, ht, hl])
  have hI : ∀ {x y : 𝓞 c.k}, x * y ∉ w.asIdeal → x ∉ w.asIdeal ∧ y ∉ w.asIdeal := fun h =>
    ⟨fun hx => h (Ideal.mul_mem_right _ _ hx), fun hy => h (Ideal.mul_mem_left _ _ hy)⟩
  obtain ⟨h12, h3⟩ := hI ha
  obtain ⟨h1, h2⟩ := hI h12
  exact ⟨dv, w, hw, hsp, of_not_mem w h1 h2 (c.b.disNotMemOfSplit w hsp), by simpa using localRing_unit w h3⟩

theorem proj_model (hSE : ShEx) (hSP : ShProj) (hMW : InfinitelyManySplitPlaces) (c : UnitaryAlgebraSetting) (i : Lev c.D) (R : Finset (Pl c.k)) :
    ∃ (w : FinitePlace₂ c.k) (S₁ : Sh i (sW w)), w ∉ R ∧ UnitarySimilitudeShimura.SplitE c.E₀ w ∧ i.Ok (sW w) ∧ IsProj S₁.f := by
  obtain ⟨dv, w, hw, hsp, hok, hu⟩ := setup hMW c i R
  obtain ⟨S₁⟩ := (hSE c.k c.D i (UnitarySimilitudeShimura.LocalizedIntegers w) (sW w) (injective_toLocalRing w) hok).1
  exact ⟨w, S₁, hw, hsp, hok, hSP c.k c.D dv i (UnitarySimilitudeShimura.LocalizedIntegers w) (sW w) S₁ (injective_toLocalRing w) hok hu⟩

end GenericFibreUniqueness

theorem genFib_holds (hMW : InfinitelyManySplitPlaces) (hSE : ShEx) (hSP : ShProj) (hSF : ShField) (hOB : ModuliObjectBaseChange) : GenFib := by
  intro c K _ _ s₀ hs i S
  obtain ⟨w, S₁, -, -, hok, hp⟩ := GenericFibreUniqueness.proj_model hSE hSP hMW c i ∅
  obtain ⟨S₂, j, h⟩ := GenericFibreUniqueness.to_k hSE w hok S₁
  letI := GenericFibreUniqueness.localRingAlgebra w
  have hp₂ : IsProj S₂.f := GenericFibreUniqueness.isProj_baseChange₂ _ h hp
  let σ : c.k →+* K := IsFractionRing.lift hs
  have hσ : σ.comp (algebraMap (𝓞 c.k) c.k) = s₀ := RingHom.ext fun x => IsFractionRing.lift_algebraMap hs x
  obtain ⟨S₃, -, j₃, h₃, -⟩ := hSF c.k c.D i c.k K σ (algebraMap _ _) S₂ (RingOfIntegers.coe_injective)
  have hp₃ : IsProj S₃.f := GenericFibreUniqueness.isProj_baseChange₂ _ h₃ hp₂
  revert S₃ j₃
  rw [hσ]
  intro S₃ j₃ h₃ hp₃
  obtain ⟨-, e, -, -, he, -⟩ := GenericFibreUniqueness.sh_iso hOB hs S S₃
  exact GenericFibreUniqueness.isProj_iso e he hp₃

end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace GenericFibreUniqueness

theorem toQ_comp_toO₂ {k : Fld} [NumberField k] {w : FinitePlace₂ k} (v : UnitarySimilitudeShimura.Over k w) :
    (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P).comp v.toO = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  refine IsLocalization.ringHom_ext w.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  have h1 : v.toO (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) a) =
      algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (algebraMap (𝓞 k) Zb a) := Localization.localRingHom_to_map _ _ _ _ a
  have h2 : UnitarySimilitudeShimura.LocalizedIntegers.toK w (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) a) = algebraMap (𝓞 k) k a :=
    RingHom.congr_fun (toK_comp_toLocalRing w) a
  simp only [RingHom.comp_apply, UnitarySimilitudeShimura.LocalizedIntegers.toQ, h1, h2]
  exact IsLocalization.lift_eq (M := v.P.primeCompl) (S := UnitarySimilitudeShimura.ClosureValuationRing v.P) _ _

theorem toQ_inj (P : Ideal Zb) [P.IsPrime] : Function.Injective (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
  have h : UnitarySimilitudeShimura.ClosureValuationRing.toQ P (IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) a s) = (a : Qb) / (s.1 : Qb) := by
    rw [eq_div_iff (fun h0 => s.2 (by
      rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h0]; exact P.zero_mem))]
    have := IsLocalization.lift_mk'_spec (M := P.primeCompl) (S := UnitarySimilitudeShimura.ClosureValuationRing P) (g := algebraMap Zb Qb)
      (hg := fun y => (IsUnit.mk0 _ fun h => y.2 (by
        rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h]; exact P.zero_mem))) a
      (UnitarySimilitudeShimura.ClosureValuationRing.toQ P (IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) a s)) s
    rw [mul_comm]
    exact (this.1 rfl).symm
  rw [h, div_eq_zero_iff] at hx
  rcases hx with hx | hx
  · rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 hx, IsLocalization.mk'_zero]
  · exact absurd (by rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 hx]; exact P.zero_mem) s.2

theorem mem_or_inv (P : Ideal Zb) [P.IsMaximal] (x : Qb) :
    x ∈ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).range ∨ x⁻¹ ∈ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).range := by
  let F : Fld := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  haveI : NumberField F := CharactersWithLocalConditions.nf F
  let w : FinitePlace₂ F := placeUnderMaximalIdeal₃ F P
  let v : UnitarySimilitudeShimura.Over F w := ⟨P, inferInstance, rfl⟩
  let x' : F := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  letI := localRingAlgebra w
  have := localRing_frac w
  have hq : ∀ y : UnitarySimilitudeShimura.LocalizedIntegers w, UnitarySimilitudeShimura.ClosureValuationRing.toQ P (v.toO y) = ((UnitarySimilitudeShimura.LocalizedIntegers.toK w y : F) : Qb) := fun y =>
    RingHom.congr_fun (toQ_comp_toO₂ v) y
  rcases ValuationRing.isInteger_or_isInteger (UnitarySimilitudeShimura.LocalizedIntegers w) x' with ⟨y, hy⟩ | ⟨y, hy⟩
  · left
    refine ⟨v.toO y, (hq y).trans ?_⟩
    exact congrArg (fun z : F => (z : Qb)) hy
  · right
    refine ⟨v.toO y, (hq y).trans ?_⟩
    have := congrArg (fun z : F => (z : Qb)) hy
    exact this.trans (by simp [x'])

def opV (P : Ideal Zb) [P.IsMaximal] : ValuationSubring Qb :=
  { (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).range with mem_or_inv_mem' := mem_or_inv P }

theorem mem_valuationSubring_iff_mem_range (P : Ideal Zb) [P.IsMaximal] (x : Qb) : x ∈ opV P ↔ x ∈ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).range := Iff.rfl

def opE (P : Ideal Zb) [P.IsMaximal] : UnitarySimilitudeShimura.ClosureValuationRing P ≃+* opV P :=
  RingEquiv.ofBijective
    ((UnitarySimilitudeShimura.ClosureValuationRing.toQ P).codRestrict (opV P).toSubring fun x => ⟨x, rfl⟩)
    ⟨fun a b h => toQ_inj P (congrArg Subtype.val h), fun ⟨y, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

theorem coe_valuationSubringEquiv (P : Ideal Zb) [P.IsMaximal] (x : UnitarySimilitudeShimura.ClosureValuationRing P) : ((opE P x : opV P) : Qb) = UnitarySimilitudeShimura.ClosureValuationRing.toQ P x := rfl

theorem toK_injective₃ {k : Fld} [NumberField k] (w : FinitePlace₂ k) : Function.Injective (UnitarySimilitudeShimura.LocalizedIntegers.toK w) := by
  letI := localRingAlgebra w
  have := localRing_frac w
  exact IsFractionRing.injective (UnitarySimilitudeShimura.LocalizedIntegers w) k

theorem nat_not_mem {k : Fld} [NumberField k] (w : FinitePlace₂ k) {p n : ℕ} (hp : p.Prime) (hpw : (p : 𝓞 k) ∈ w.asIdeal)
    (h : ¬ p ∣ n) : (n : 𝓞 k) ∉ w.asIdeal := fun hn => by
  have c : IsCoprime (n : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm
  obtain ⟨a, b, hab⟩ := c
  have e := congrArg (Int.cast : ℤ → 𝓞 k) hab
  push_cast at e
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (e ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_left _ _ hpw)))

end GenericFibreUniqueness

theorem existsLocalSetting_holds : ExistsLocalSetting := by
  intro k _ D _ w l i S v hg hp
  let e := GenericFibreUniqueness.opE v.P
  let f : UnitarySimilitudeShimura.LocalizedIntegers w →+* GenericFibreUniqueness.opV v.P := e.toRingHom.comp v.toO
  have hl0 : IsLocalHom v.toO := by unfold UnitarySimilitudeShimura.Over.toO; infer_instance
  have hloc : IsLocalHom f := ⟨fun a ha => by
    have h1 : IsUnit (v.toO a) := by
      have := ha.map e.symm.toRingHom
      simpa [f] using this
    exact isUnit_of_map_unit v.toO a h1⟩
  have hq : ∀ x, ((f x : GenericFibreUniqueness.opV v.P) : Qb) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w x := fun x => RingHom.congr_fun (GenericFibreUniqueness.toQ_comp_toO₂ v) x
  have hinj : Function.Injective f := fun a b h => by
    have h1 : UnitarySimilitudeShimura.LocalizedIntegers.toQ w a = UnitarySimilitudeShimura.LocalizedIntegers.toQ w b := by rw [← hq, ← hq, h]
    exact GenericFibreUniqueness.toK_injective₃ w ((algebraMap k Qb).injective h1)
  refine ⟨GenericFibreUniqueness.opV v.P, e, fun x => rfl, fun x hx => ?_, hloc, hinj, GenericFibreUniqueness.of_not_mem w
    (GenericFibreUniqueness.nat_not_mem w l.prime l.p_mem hg.1) (GenericFibreUniqueness.nat_not_mem w l.prime l.p_mem hg.2.1) l.dis_notMem,
    GenericFibreUniqueness.auxiliary_finiteness w, RingHom.ext fun a => ?_⟩
  · have h1 : sW w x ∈ IsLocalRing.maximalIdeal (UnitarySimilitudeShimura.LocalizedIntegers w) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.LocalizedIntegers w) w.asIdeal x).2 hx
    refine fun hu => h1 (isUnit_of_map_unit f _ hu)
  · change ((f (sW w a) : GenericFibreUniqueness.opV v.P) : Qb) = _
    rw [hq]
    change algebraMap k Qb (UnitarySimilitudeShimura.LocalizedIntegers.toK w (sW w a)) = _
    rw [show UnitarySimilitudeShimura.LocalizedIntegers.toK w (sW w a) = algebraMap (𝓞 k) k a from RingHom.congr_fun (GenericFibreUniqueness.toK_comp_toLocalRing w) a]
    rfl

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
namespace GenericFibreUniqueness

theorem isProper_of_isProj {R : Type} [CommRing R] {X : SmallScheme₄} {f : X ⟶ Sp R} (h : IsProj f) : IsProper f := by
  obtain ⟨m, ι, hf, rfl⟩ := h
  infer_instance

theorem exists_Over {k : Fld} [NumberField k] (w : FinitePlace₂ k) : Nonempty (UnitarySimilitudeShimura.Over k w) := by
  obtain ⟨P, hP, rfl⟩ := CharactersWithLocalConditions.exists_over w
  exact ⟨⟨P, hP, rfl⟩⟩

theorem alg_range (R' : Subring Qb) (x : Qb) : IsAlgebraic R' x := by
  have h : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨p, hp, hx⟩ := h
  have : CharZero R' := RingHom.charZero R'.subtype
  refine ⟨p.map (algebraMap ℤ R'), (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hp, ?_⟩
  rwa [Polynomial.aeval_map_algebraMap]

end GenericFibreUniqueness

theorem genSmooth_holds (hMW : InfinitelyManySplitPlaces) (hSE : ShEx) (hSP : ShProj) (hOB : ModuliObjectBaseChange) (hCx : ExistsLocalSetting) (hSS : ShSmooth)
    (hBD : PELDatumDictionary) (hGP : GenPure) : GenSmooth := by
  classical
  intro c i S
  obtain ⟨R, hR⟩ := (hBD c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.1 i 1
  obtain ⟨w, S₁, hw, hsp, hok, hproj⟩ := GenericFibreUniqueness.proj_model hSE hSP hMW c i (R ∪ c.S)
  simp only [Finset.mem_union, not_or] at hw
  have hspl : Nonempty (Spl c.B c.D.N w) := c.dat.split w hw.2
  obtain ⟨l, ψ, hl⟩ := c.loc w hsp hspl
  have hgood : l.Good i := (hR w hw.1 l ψ hl).1
  have hprop : IsProper S₁.f := GenericFibreUniqueness.isProper_of_isProj hproj
  obtain ⟨v⟩ := GenericFibreUniqueness.exists_Over w
  obtain ⟨𝒪, e, -, hov, hloc, hinj, -, hfin, -⟩ := hCx c.k c.D w l i S₁ v hgood hprop
  let c' : Ctx := { k := c.k, D := c.D, w := w, l := l, Ω := Qb,
                    alg := fun x => Algebra.IsAlgebraic.isAlgebraic x, 𝒪 := 𝒪,
                    s := (e.toRingHom.comp v.toO).comp (sW w), ov := hov, t := i.t, ht := hgood.2.1 }
  let h : ProjectiveModelSetting c' := { i := i, ht := rfl, good := hgood, R := UnitarySimilitudeShimura.LocalizedIntegers w, s₀ := sW w,
                                         r := e.toRingHom.comp v.toO, loc := hloc, inj := hinj, inj₀ := GenericFibreUniqueness.injective_toLocalRing w,
                                         alg := fun x => GenericFibreUniqueness.alg_range _ x, hs := rfl, res := GenericFibreUniqueness.localRing_res w, S := S₁,
                                         proper := hprop }
  letI := GenericFibreUniqueness.localRingAlgebra w
  have := GenericFibreUniqueness.localRing_frac w
  obtain ⟨S₂, j, hpb⟩ := GenericFibreUniqueness.to_k hSE w hok S₁
  have hsm : SmoothOfRelativeDimension (c.D.N - 1) S₁.f :=
    hSS c' h c.k S₂.X S₂.f j hfin hpb (hGP c i S₂)
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.N - 1)
  have hsm₂ : SmoothOfRelativeDimension (c.D.N - 1) S₂.f :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (c.D.N - 1)) hpb hsm
  obtain ⟨-, e', -, -, he, -⟩ := GenericFibreUniqueness.sh_iso hOB RingOfIntegers.coe_injective S S₂
  rw [← he]
  have h3 := smoothOfRelativeDimension_comp (n := 0) (m := c.D.N - 1) (f := e'.hom) S₂.f
  rwa [zero_add] at h3

end UnitaryShimuraModels
end
end
