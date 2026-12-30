import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
open AbS
variable {k : Type} [Field k] [NumberField k]
abbrev FinitePlace₂ (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)
abbrev Kw (w : FinitePlace₂ k) : Type := w.adicCompletion k
def IsIntegralMatrix₅ {w : FinitePlace₂ k} {m n : Type} (Y : Matrix m n (Kw w)) : Prop := ∀ i j, Valued.v (Y i j) ≤ 1
def IntV {w : FinitePlace₂ k} {m : Type} (y : m → Kw w) : Prop := ∀ i, Valued.v (y i) ≤ 1
def qw (w : FinitePlace₂ k) : ℕ := Nat.card (𝓞 k ⧸ w.asIdeal)
def integersToCompletion (w : FinitePlace₂ k) : 𝓞 k →+* Kw w := (algebraMap k (Kw w)).comp (algebraMap (𝓞 k) k)
structure Loc (D : Dat k) (w : FinitePlace₂ k) where
  p : ℕ
  prime : p.Prime
  p_mem : (p : 𝓞 k) ∈ w.asIdeal
  r : ℤ
  r_mem : D.τ D.a - r ∈ w.asIdeal
  dis_notMem : D.dis ∉ w.asIdeal
  b₀ : D.Z
  τ_pow : ∀ (n : ℕ) (z : D.Z), D.τ z ∈ w.asIdeal ^ n ↔ ∃ z₁ z₂ : D.Z, z = b₀ ^ n * z₁ + (p : D.Z) ^ n * z₂
  τ_surj : ∀ (n : ℕ) (x : 𝓞 k), ∃ z : D.Z, D.τ z - x ∈ w.asIdeal ^ n
  b₀_val : Valued.v (integersToCompletion w (D.τ b₀)) = WithZero.exp (-1 : ℤ)
  ρ : D.O →+* (Matrix (Fin D.N) (Fin D.N) (Kw w))ᵐᵒᵖ
  ρ_int : ∀ b, IsIntegralMatrix₅ (ρ b).unop
  ρ_cen : ∀ z : D.Z, (ρ z).unop = Matrix.scalar _ (integersToCompletion w (D.τ z))
  ρ_surj : ∀ (n : ℕ) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)), IsIntegralMatrix₅ Y →
    ∃ b, ∀ i j, Valued.v (((ρ b).unop - Y) i j) ≤ WithZero.exp (-n : ℤ)
  ρ_ker : ∀ (n : ℕ) (b : D.O), (∀ i j, Valued.v ((ρ b).unop i j) ≤ WithZero.exp (-n : ℤ)) ↔
    ∃ b₁ b₂ : D.O, b = (b₀ : D.O) ^ n * b₁ + (p : D.O) ^ n * b₂
  ι : Matrix (Fin D.N) (Fin D.N) (Kw w) →+ D.V
  ι_lin : ∀ (b : D.O) Y, ι (Y * (ρ b).unop) = b • ι Y
  ι_mem : ∀ Y, ι Y ∈ D.Λ ↔ IsIntegralMatrix₅ Y
  ι_range : ∀ y, (∃ n : ℕ, (b₀ : D.O) ^ n • y ∈ D.Λ ∧ p ^ n • y ∈ D.Λ) → ∃ Y, y - ι Y ∈ D.Λ
  cw : D.G →* Matrix (Fin D.N) (Fin D.N) (Kw w)
  smul_embedding_eq_localMatrix_mul : ∀ (δ : D.G) Y, δ • ι Y = ι (cw δ * Y)
  sec : ∀ (Y : GL (Fin D.N) (Kw w)) (e : ℤ), ∃ δ : D.G, cw δ = Y.val ∧ D.Sim δ ((p : ℚ) ^ e) ∧
    ∀ y : D.V, ∃ n : ℕ, ((b₀ * (D.a' - r) : D.Z) : D.O) ^ n • (δ • y - y) ∈ D.Λ ∧ p ^ n • (δ • y - y) ∈ D.Λ
namespace Loc
variable {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
def π : D.Z := D.a - l.r
def π' : D.Z := D.a' - l.r
def b : D.Z := l.b₀ * l.π'
def EtC (c : D.Z) : Prop := D.τ c ∉ w.asIdeal ∧ ∃ c' b₁ b₂ : D.Z, c * c' = 1 + l.π' * b₁ + (l.p : D.Z) * b₂
def Et (y : D.V) : Prop := ∃ c, l.EtC c ∧ (c : D.O) • y ∈ D.Λ
def HasTrivialConjugateComponent (y : D.V) : Prop := ∃ m n : ℕ, ¬ l.p ∣ m ∧ (l.π : D.O) ^ n • m • y ∈ D.Λ
def Good (i : Lev D) : Prop := ¬ l.p ∣ i.n ∧ ¬ l.p ∣ i.t ∧ ∀ s, l.Et (i.x s)
def col [NeZero D.N] (y : Fin D.N → Kw w) : D.V := l.ι (Matrix.of fun i j => if j = 0 then y i else 0)
section
variable {R : Type} [CommRing R] {X : AbS R D.g} (ι : D.O →+* End X)
def Tor (n : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : Prop :=
  orderActionOnPoints ι ((l.b₀ : D.O) ^ n) x = 0 ∧ l.p ^ n • x = 0
def HasTrivialConjComponent {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : Prop :=
  ∃ m n : ℕ, ¬ l.p ∣ m ∧ orderActionOnPoints ι ((l.π : D.O) ^ n) (m • x) = 0
end
end Loc
def Ord {R : Type} [CommRing R] {g : ℕ} (X : AbS R g)
    (S : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop) (n : ℕ) : Prop :=
  ∃ (𝒯 : Type) (_ : CommRing 𝒯) (_ : Algebra R 𝒯) (x₀ : X.P 𝒯), Module.Finite R 𝒯 ∧ Module.Free R 𝒯 ∧
    Module.finrank R 𝒯 = n ∧ ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      (S T x ↔ ∃ h : 𝒯 →ₐ[R] T, P.map X h x₀ = x) ∧ ∀ h h' : 𝒯 →ₐ[R] T, P.map X h x₀ = P.map X h' x₀ → h = h'
variable {D : Dat k} {w : FinitePlace₂ k}
def DrinfeldInvariantVanishes (l : Loc D w) {t : ℕ} {R : Type} [CommRing R] (I : Ideal R) (u u' : PObj D t R)
    (u₀ u₀' : PObj D t (R ⧸ I)) (gA : u₀.X.A ⟶ u.X.A) (gA' : u₀'.X.A ⟶ u'.X.A) (θ₀ : Hom u₀.X u₀'.X) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T] (x : u.X.P T) (x' : u'.X.P T)
    (x₀ : Sp (T ⧸ I.map (algebraMap R T)) ⟶ u₀.X.A), l.Tor u.i 1 x →
    x₀ ≫ gA = spm (Ideal.Quotient.mk _) ≫ x.1 → x₀ ≫ Hom.m θ₀ ≫ gA' = spm (Ideal.Quotient.mk _) ≫ x'.1 →
    orderActionOnPoints u'.i (l.b : D.O) x' = 0

structure DiscreteValuationSubring {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) (s : 𝓞 k →+* 𝒪) where
  O : Subring Ω
  [dvr : IsDiscreteValuationRing O]
  inc : O →+* 𝒪
  inc_val : ∀ x : O, (inc x : Ω) = x
  [loc : IsLocalHom inc]
  alg : ∀ x : Ω, IsAlgebraic O x
  s₀ : 𝓞 k →+* O
  s_eq : inc.comp s₀ = s
  fin : ∃ F : Finset Ω, ∀ σ : Ω ≃+* Ω, (∀ x, σ x ∈ 𝒪 ↔ x ∈ 𝒪) → (∀ x ∈ 𝒪, 𝒪.valuation (σ x - x) < 1) →
    (∀ x ∈ F, σ x = x) → ∀ x ∈ O, σ x = x
attribute [instance] DiscreteValuationSubring.dvr DiscreteValuationSubring.loc
def DiscreteValuationSubring.IsStrictlyHenselianSubring {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {s : 𝓞 k →+* 𝒪} (B : DiscreteValuationSubring 𝒪 s) : Prop :=
  HenselianLocalRing B.O ∧ Function.Surjective ((residue 𝒪).comp B.inc)
structure IntegralPointModel {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {s : 𝓞 k →+* 𝒪} (B : DiscreteValuationSubring 𝒪 s) (t : ℕ)
    (p : InfiniteLevelPoint₂ D (𝒪.subtype.comp s)) : Type 1 where
  u : PObj D t B.O
  va : Scheme.Modules.ClosedImmersionBySections u.L u.X.f
  kott : KottwitzCondition₂ D B.s₀ u.X u.i
  gA : p.X.A ⟶ u.X.A
  bc : IsBC B.O.subtype u.X p.X gA
  lin : ∀ b, Hom.m (End.h (p.i b)) ≫ gA = gA ≫ Hom.m (End.h (u.i b))
  pol : LocallyIsomorphicOnBase p.X (pb gA u.L) (tp p.L t)
  v : PObj D t (ResidueField 𝒪)
  gv : v.X.A ⟶ u.X.A
  bcv : u.IsPolarisedObjectBaseChange ((residue 𝒪).comp B.inc) v gv
  sp : D.V →+ v.X.P (ResidueField 𝒪)
  specialisation_spec : ∀ y, ∃ z : Sp 𝒪 ⟶ u.X.A, z ≫ u.X.f = spm B.inc ∧ spm 𝒪.subtype ≫ z = (p.μ.η y).1 ≫ gA ∧
    spm (residue 𝒪) ≫ z = (sp y).1 ≫ gv
namespace IntegralPointModel
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {s : 𝓞 k →+* 𝒪} {t : ℕ} {B B' : DiscreteValuationSubring 𝒪 s}
  {p p' : InfiniteLevelPoint₂ D (𝒪.subtype.comp s)}
def W [NeZero D.N] (l : Loc D w) (M : IntegralPointModel B t p) : Submodule (Kw w) (Fin D.N → Kw w) where
  carrier := {y | ∀ c : Kw w, M.sp (l.col (c • y)) = 0}
  zero_mem' := fun c => by
    have : l.col (c • (0 : Fin D.N → Kw w)) = 0 := by
      rw [smul_zero, Loc.col, ← map_zero l.ι]; congr 1; ext i j; simp
    rw [this, map_zero]
  add_mem' := fun {a b} ha hb c => by
    have : l.col (c • (a + b)) = l.col (c • a) + l.col (c • b) := by
      rw [Loc.col, Loc.col, Loc.col, ← map_add]; congr 1; ext i j; by_cases h : j = 0 <;> simp [h, mul_add]
    rw [this, map_add, ha, hb, add_zero]
  smul_mem' := fun a y hy c => by rw [smul_smul]; exact hy _
def Std [NeZero D.N] (l : Loc D w) (M : IntegralPointModel B t p) : Prop := M.W l = Submodule.span _ {Pi.single 0 1}
def Match (M : IntegralPointModel B t p) (M' : IntegralPointModel B' t p') (S : D.V → Prop) (θ : Hom M.v.X M'.v.X) : Prop :=
  PObj.IsIsoBy M.v M'.v θ ∧ ∀ y, S y → Hom.app θ _ (M.sp y) = M'.sp y
def IsSameIgusaPoint (l : Loc D w) (M : IntegralPointModel B t p) (M' : IntegralPointModel B' t p') : Prop := ∃ θ, Match M M' l.HasTrivialConjugateComponent θ
def FrMatch (M : IntegralPointModel B t p) (M' : IntegralPointModel B' t p') (σ : ResidueField 𝒪 →+* ResidueField 𝒪) (S : D.V → Prop) : Prop :=
  ∃ g : M'.v.X.A ⟶ M.v.X.A, M.v.IsPolarisedObjectBaseChange σ M'.v g ∧ ∀ y, S y → (M'.sp y).1 ≫ g = spm σ ≫ (M.sp y).1
def Cong (M : IntegralPointModel B t p) (M' : IntegralPointModel B t p') (j : ℕ) (θ : Hom M.v.X M'.v.X) : Prop :=
  ∃ (u₁ u₁' : PObj D t (B.O ⧸ maximalIdeal B.O ^ j)) (g : u₁.X.A ⟶ M.u.X.A) (g' : u₁'.X.A ⟶ M'.u.X.A)
    (h : M.v.X.A ⟶ u₁.X.A) (h' : M'.v.X.A ⟶ u₁'.X.A) (θ₁ : Hom u₁.X u₁'.X),
    M.u.IsPolarisedObjectBaseChange (Ideal.Quotient.mk _) u₁ g ∧ M'.u.IsPolarisedObjectBaseChange (Ideal.Quotient.mk _) u₁' g' ∧ h ≫ g = M.gv ∧ h' ≫ g' = M'.gv ∧
    PObj.IsIsoBy u₁ u₁' θ₁ ∧ h ≫ Hom.m θ₁ = Hom.m θ ≫ h'
end IntegralPointModel
namespace Loc
variable (l : Loc D w)
def LiesOverPlace₃ {R : Type} [CommRing R] [IsLocalRing R] (_ : Loc D w) (s : 𝓞 k →+* R) : Prop :=
  ∀ x ∈ w.asIdeal, s x ∈ maximalIdeal R
def Triv (δ : D.G) : Prop := ∀ y : D.V, ∃ n : ℕ, (l.b : D.O) ^ n • (δ • y - y) ∈ D.Λ ∧ l.p ^ n • (δ • y - y) ∈ D.Λ
variable [NeZero D.N]
def InP (δ : D.G) : Prop := ∀ i, i ≠ 0 → l.cw δ i 0 = 0
def InMirabolicUnitSubgroup (δ : D.G) : Prop := l.InP δ ∧ Valued.v (l.cw δ 0 0) = 1 ∧
  (∀ i j, i ≠ 0 → j ≠ 0 → l.cw δ i j = if i = j then 1 else 0) ∧ l.Triv δ ∧ D.Sim δ 1
def Slope (δ : D.G) : Prop := l.InP δ ∧ ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (l.cw δ i j) < Valued.v (l.cw δ 0 0)
def Diag (δ : D.G) : Prop := l.InP δ ∧ ∀ j, j ≠ 0 → l.cw δ 0 j = 0
omit [NeZero D.N] in
def FrT (δ : D.G) (a : ℕ) : Prop := (∀ y ∈ D.Λ, δ⁻¹ • y ∈ D.Λ) ∧ l.Triv δ ∧ D.Sim δ ((qw w : ℚ) ^ a)⁻¹ ∧
  Valued.v (l.cw δ).det = WithZero.exp (a : ℤ)
end Loc
def Lev.Pts (i : Lev D) (y : D.V) : Prop := (∃ j, y = (i.n : ℚ)⁻¹ • D.e j) ∨ ∃ r, y = i.x r
section
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
def RedPt (S : Sh i s₀) (r : R →+* 𝒪) (p : InfiniteLevelPoint₂ D (𝒪.subtype.comp (r.comp s₀))) (z : Sp (ResidueField 𝒪) ⟶ S.X) :
    Prop := ∃ (u : NaiveModuliObject₂ i Ω) (y : Sp 𝒪 ⟶ S.X), IsImageAtLevel₂ i p u ∧ y ≫ S.f = spm r ∧
  spm 𝒪.subtype ≫ y ≫ S.c = S.pt (𝒪.subtype.comp r) u ∧ spm (residue 𝒪) ≫ y = z
end
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}
def LocAlg : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w),
  (∀ y, l.HasTrivialConjugateComponent y ↔ ∃ y' Y, l.Et y' ∧ y - y' - l.ι Y ∈ D.Λ) ∧
  (∀ y Y, l.Et y → y + l.ι Y ∈ D.Λ → y ∈ D.Λ) ∧
  (∀ y, ∃ y' z, l.HasTrivialConjugateComponent y' ∧ (∃ n : ℕ, (l.π' : D.O) ^ n • z ∈ D.Λ ∧ l.p ^ n • z ∈ D.Λ) ∧ y = y' + z) ∧
  (∀ y (n : ℕ), l.HasTrivialConjugateComponent y → (l.π' : D.O) ^ n • y ∈ D.Λ → l.p ^ n • y ∈ D.Λ → y ∈ D.Λ) ∧
  (∀ δ : D.G, D.Sim δ 1 → l.Triv δ → IsIntegralMatrix₅ (l.cw δ) → IsIntegralMatrix₅ (l.cw δ⁻¹) → ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧
  (∀ δ δ' : D.G, l.Triv δ → l.Triv δ' → l.Triv (δ * δ') ∧ l.Triv δ⁻¹) ∧
  (∀ δ a : D.G, l.Triv δ → (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) → ∀ y, l.Et y → a • y - y ∈ D.Λ →
    (∀ z, (δ⁻¹ * a * δ) • z ∈ D.Λ ↔ z ∈ D.Λ) → (δ⁻¹ * a * δ) • y - y ∈ D.Λ) ∧
  (∀ (δ : D.G) (m : ℕ), l.Triv δ → (∀ y ∈ D.Λ, m • δ • y ∈ D.Λ) → ∀ y, l.Et y → m • δ • y - m • y ∈ D.Λ) ∧
  ∃ n m : ℤ, (l.π * l.π' : D.Z) = n ∧ (l.π + l.π' : D.Z) = m ∧ n ≠ 0 ∧ (l.p : ℤ) ∣ n ∧ ¬ (l.p : ℤ) ∣ m ∧
    star (l.π : D.O) = l.π'
def IsogenyDeterminedByVisibleKernel : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (t : ℕ)
  (R : Type) [CommRing R] [IsNoetherianRing R] (u u₁ u₂ : PObj D t R) (φ₁ : Hom u.X u₁.X) (φ₂ : Hom u.X u₂.X)
  (c c' : ℕ), ¬ l.p ∣ t → 0 < c → 0 < c' → IsOrderLinearHom u.i u₁.i φ₁ → IsOrderLinearHom u.i u₂.i φ₂ → HasQuasiInverse φ₁ → HasQuasiInverse φ₂ →
  SameCl u.X (tp (pb (Hom.m φ₁) u₁.L) c') (tp u.L c) → SameCl u.X (tp (pb (Hom.m φ₂) u₂.L) c') (tp u.L c) →
  (∀ (T : Type) [CommRing T] [Algebra R T] (x : u.X.P T), Loc.HasTrivialConjComponent l u.i x →
    (Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0)) →
  ∃ θ, PObj.IsIsoBy u₁ u₂ θ ∧ Hom.comp θ φ₁ = φ₂
abbrev KernelPrimaryTorsion (l : Loc D w) {R : Type} [CommRing R] {X Y : AbS R D.g} (ι : D.O →+* End X) (φ : Hom X Y) (j : ℕ) :
    ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop :=
  fun _ _ _ x => Hom.app φ _ x = 0 ∧ Loc.Tor l ι j x
def OrdCalc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w),
  (∀ n : ℕ, 0 < n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (X Y : AbS R D.g) (ι : D.O →+* End X) (ι' : D.O →+* End Y) (φ : Hom X Y) (ψ : Hom Y X), IsOrderLinearHom ι ι' φ →
    Hom.comp ψ φ = n • Hom.id X → ∃ d, Ord X (KernelPrimaryTorsion l ι φ j) d) ∧
  (∀ (j : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (X : AbS R D.g) (ι : D.O →+* End X),
    Ord X (fun _ _ _ x => Loc.Tor l ι j x) (qw w ^ (j * D.N ^ 2))) ∧
  (∀ (R R' : Type) [CommRing R] [CommRing R'] [Nontrivial R'] (σ : R →+* R') (X Y : AbS R D.g) (X' Y' : AbS R' D.g)
    (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (ι : D.O →+* End X) (ι' : D.O →+* End X') (φ : Hom X Y) (φ' : Hom X' Y')
    (j d : ℕ), IsBC σ X X' gX → IsBC σ Y Y' gY →
    (∀ b, Hom.m (End.h (ι' b)) ≫ gX = gX ≫ Hom.m (End.h (ι b))) → Hom.m φ' ≫ gY = gX ≫ Hom.m φ →
    Ord X (KernelPrimaryTorsion l ι φ j) d → Ord X' (KernelPrimaryTorsion l ι' φ' j) d) ∧
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (X Y : AbS Ω D.g) (ι : D.O →+* End X) (φ : Hom X Y) (j d : ℕ),
    (l.p : Ω) ≠ 0 → Ord X (KernelPrimaryTorsion l ι φ j) d → Nat.card {x : X.P Ω // KernelPrimaryTorsion l ι φ j Ω x} = d
def VisibleKernelByPointsAndOrder : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (κ : Type)
  [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ) (X Y₁ Y₂ : AbS κ D.g) (ι : D.O →+* End X) (ι₁ : D.O →+* End Y₁)
  (ι₂ : D.O →+* End Y₂) (φ₁ : Hom X Y₁) (φ₂ : Hom X Y₂), l.LiesOverPlace₃ s → KottwitzCondition₂ D s X ι → IsOrderLinearHom ι ι₁ φ₁ → IsOrderLinearHom ι ι₂ φ₂ →
  HasQuasiInverse φ₁ → HasQuasiInverse φ₂ → (∀ x : X.P κ, Loc.HasTrivialConjComponent l ι x → (Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0)) →
  (∃ j₁, ∀ j ≥ j₁, ∃ d, Ord X (KernelPrimaryTorsion l ι φ₁ j) d ∧ Ord X (KernelPrimaryTorsion l ι φ₂ j) d) →
  ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), Loc.HasTrivialConjComponent l ι x →
    (Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0)
def IsFrob {T : Type} [CommRing T] {g : ℕ} {X X' : AbS T g} (gA : X'.A ⟶ X.A) (Q : ℕ) (F : Hom X X') : Prop :=
  ∀ (T' : Type) [CommRing T'] [Algebra T T'] (σ' : T' →+* T') (x : X.P T'), (∀ y, σ' y = y ^ Q) →
    (Hom.app F _ x).1 ≫ gA = spm σ' ≫ x.1
def Frob : Prop := ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (p f g : ℕ) (σ : T →+* T) (X X' : AbS T g)
  (gA : X'.A ⟶ X.A), p.Prime → (p : T) = 0 → (∀ y, σ y = y ^ p ^ f) → IsBC σ X X' gA →
  ∃ F : Hom X X', IsFrob gA (p ^ f) F ∧ IsIsog F ∧ (∃ V : Hom X' X, Hom.comp V F = p ^ f • Hom.id X) ∧
    (∀ L, Inv L → LocallyIsomorphicOnBase X (pb (Hom.m F) (pb gA L)) (tp L (p ^ f))) ∧
    ∀ (β : Hom X X) (β' : Hom X' X'), Hom.m β' ≫ gA = gA ≫ Hom.m β → Hom.comp F β = Hom.comp β' F
def FrobOrd : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (κ : Type)
  [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ) (σ : κ →+* κ) (a : ℕ) (X X' : AbS κ D.g) (gA : X'.A ⟶ X.A)
  (ι : D.O →+* End X) (F : Hom X X'), l.LiesOverPlace₃ s → KottwitzCondition₂ D s X ι → (∀ y, σ y = y ^ qw w ^ a) → IsBC σ X X' gA →
  IsFrob gA (qw w ^ a) F → ∀ j ≥ a, Ord X (KernelPrimaryTorsion l ι F j) (qw w ^ (a * D.N))
structure TorsionToLieAdditiveMap (l : Loc D w) {κ : Type} [Field κ] {X : AbS κ D.g} (ι : D.O →+* End X) (d : X.Lie)
    (Dv : D.O →+* Module.End κ d.V) where
  z : ∀ (T : Type) [CommRing T] [Algebra κ T], X.P T → T ⊗[κ] d.V
  add : ∀ (T : Type) [CommRing T] [Algebra κ T] (x y : X.P T), Loc.Tor l ι 1 x → Loc.Tor l ι 1 y →
    z T (x + y) = z T x + z T y
  nat : ∀ (T T' : Type) [CommRing T] [Algebra κ T] [CommRing T'] [Algebra κ T'] (h : T →ₐ[κ] T') (x : X.P T),
    Loc.Tor l ι 1 x → z T' (P.map X h x) = h.toLinearMap.rTensor d.V (z T x)
  lin : ∀ (T : Type) [CommRing T] [Algebra κ T] (b : D.O) (x : X.P T), Loc.Tor l ι 1 x →
    z T (orderActionOnPoints ι b x) = (Dv b).lTensor T (z T x)
  strict : ∀ x : X.P (DualNumber κ), Loc.Tor l ι 1 x → P.map X (TrivSqZeroExt.fstHom κ κ κ) x = 0 → z _ x = 0
def TorsionToLieMapDimensionBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (κ : Type)
  [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ) (X : AbS κ D.g) (ι : D.O →+* End X) (d : X.Lie)
  (Dv : D.O →+* Module.End κ d.V), l.LiesOverPlace₃ s → KottwitzCondition₂ D s X ι → (∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) →
  (∀ z : Fin D.N → TorsionToLieAdditiveMap l ι d Dv, ∃ c : Fin D.N → κ, c ≠ 0 ∧ ∀ (T : Type) [CommRing T] [Algebra κ T]
    (x : X.P T), Loc.Tor l ι 1 x → ∑ j, c j • (z j).z T x = 0) ∧
  (Nat.card {x : X.P κ // Loc.Tor l ι 1 x} < qw w ^ D.N ^ 2) ∧
  (Nat.card {x : X.P κ // Loc.Tor l ι 1 x} = qw w ^ (D.N * (D.N - 1)) → ∀ z : TorsionToLieAdditiveMap l ι d Dv,
    (∀ x : X.P κ, Loc.Tor l ι 1 x → z.z κ x = 0) →
    ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), Loc.Tor l ι 1 x → z.z T x = 0)
def IsoLiftsOfInvariantVanishes : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (t : ℕ)
  (R : Type) [CommRing R] [IsArtinianRing R] [IsLocalRing R] (s : 𝓞 k →+* R) (I : Ideal R) (u u' : PObj D t R)
  (u₀ u₀' : PObj D t (R ⧸ I)) (gA : u₀.X.A ⟶ u.X.A) (gA' : u₀'.X.A ⟶ u'.X.A) (θ₀ : Hom u₀.X u₀'.X),
  ¬ l.p ∣ t → l.LiesOverPlace₃ s → I ≠ ⊤ → maximalIdeal R * I = ⊥ → KottwitzCondition₂ D s u.X u.i → KottwitzCondition₂ D s u'.X u'.i →
  u.IsPolarisedObjectBaseChange (Ideal.Quotient.mk I) u₀ gA → u'.IsPolarisedObjectBaseChange (Ideal.Quotient.mk I) u₀' gA' → PObj.IsIsoBy u₀ u₀' θ₀ →
  DrinfeldInvariantVanishes l I u u' u₀ u₀' gA gA' θ₀ → ∃ θ, PObj.IsIsoBy u u' θ ∧ gA ≫ Hom.m θ = Hom.m θ₀ ≫ gA'
def FirstOrderDeformationBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (t : ℕ)
  (κ : Type) [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ) (W : Type) [AddCommGroup W] [Module κ W]
  [Module κᵐᵒᵖ W] [IsCentralScalar κ W] [Module.Finite κ W] (u : PObj D t (TrivSqZeroExt κ W)),
  ¬ l.p ∣ t → l.LiesOverPlace₃ s → KottwitzCondition₂ D ((algebraMap κ _).comp s) u.X u.i → D.N - 1 < Module.finrank κ W →
  ∃ lam : W →ₗ[κ] κ, lam ≠ 0 ∧ ∀ (u₁ u₀ : PObj D t (DualNumber κ)) (g₁ : u₁.X.A ⟶ u.X.A) (g₀ : u₀.X.A ⟶ u.X.A),
    u.IsPolarisedObjectBaseChange (TrivSqZeroExt.map lam).toRingHom u₁ g₁ → u.IsPolarisedObjectBaseChange (TrivSqZeroExt.map (0 : W →ₗ[κ] κ)).toRingHom u₀ g₀ →
    ∃ θ, PObj.IsIsoBy u₁ u₀ θ ∧ ∀ (S : SmallScheme₄) (x : S ⟶ u₁.X.A) (y : S ⟶ Sp κ),
      x ≫ u₁.X.f = y ≫ spm (TrivSqZeroExt.fstHom κ κ κ).toRingHom → x ≫ Hom.m θ ≫ g₀ = x ≫ g₁
def OrdinaryInvariantVanishing : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (t : ℕ)
  (R κ : Type) [CommRing R] [IsArtinianRing R] [IsLocalRing R] [Field κ] [IsAlgClosed κ] (ρ : R →+* κ)
  (s : 𝓞 k →+* R) (I : Ideal R) (u u' : PObj D t R) (u₀ u₀' : PObj D t (R ⧸ I)) (v : PObj D t κ)
  (gA : u₀.X.A ⟶ u.X.A) (gA' : u₀'.X.A ⟶ u'.X.A) (gv : v.X.A ⟶ u.X.A) (θ₀ : Hom u₀.X u₀'.X),
  Function.Surjective ρ → l.LiesOverPlace₃ s → I ≠ ⊤ → maximalIdeal R * I = ⊥ → KottwitzCondition₂ D s u.X u.i → KottwitzCondition₂ D s u'.X u'.i →
  u.IsPolarisedObjectBaseChange (Ideal.Quotient.mk I) u₀ gA → u'.IsPolarisedObjectBaseChange (Ideal.Quotient.mk I) u₀' gA' → u.IsPolarisedObjectBaseChange ρ v gv →
  PObj.IsIsoBy u₀ u₀' θ₀ → Nat.card {x : v.X.P κ // Loc.Tor l v.i 1 x} = qw w ^ (D.N * (D.N - 1)) →
  (∀ xb : v.X.P κ, Loc.Tor l v.i 1 xb → ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (_ : Module.Flat R T)
    (h : T →+* κ) (x : u.X.P T) (x' : u'.X.P T) (x₀ : Sp (T ⧸ I.map (algebraMap R T)) ⟶ u₀.X.A),
    h.comp (algebraMap R T) = ρ ∧ spm h ≫ x.1 = xb.1 ≫ gv ∧ Loc.Tor l u.i 1 x ∧
    x₀ ≫ gA = spm (Ideal.Quotient.mk _) ≫ x.1 ∧ x₀ ≫ Hom.m θ₀ ≫ gA' = spm (Ideal.Quotient.mk _) ≫ x'.1 ∧
    orderActionOnPoints u'.i (l.b : D.O) x' = 0) → DrinfeldInvariantVanishes l I u u' u₀ u₀' gA gA' θ₀
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
open AbS
structure Ctx : Type 1 where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  D : Dat k
  [nz : NeZero D.N]
  w : FinitePlace₂ k
  l : Loc D w
  Ω : Type
  [fΩ : Field Ω]
  [ac : IsAlgClosed Ω]
  [cz : CharZero Ω]
  alg : ∀ x : Ω, IsAlgebraic ℚ x
  𝒪 : ValuationSubring Ω
  s : 𝓞 k →+* 𝒪
  ov : l.LiesOverPlace₃ s
  t : ℕ
  ht : ¬ l.p ∣ t
attribute [instance] Ctx.fk Ctx.nk Ctx.nz Ctx.fΩ Ctx.ac Ctx.cz
namespace Ctx
variable (c : Ctx)
abbrev P : Type 1 := InfiniteLevelPoint₂ c.D (c.𝒪.subtype.comp c.s)
abbrev B : Type := DiscreteValuationSubring c.𝒪 c.s
abbrev κ : Type := ResidueField c.𝒪
abbrev M (B : c.B) (p : c.P) : Type 1 := IntegralPointModel B c.t p
def Split (p : c.P) : Prop := ∃ γ, Rel γ p p ∧ c.l.Diag γ ∧ c.l.Slope γ
end Ctx
def ModelUniquenessDescent : Prop := ∀ c : Ctx,
  (∀ (B B' : c.B) (F : Finset c.Ω), ∃ B'' : c.B, B''.IsStrictlyHenselianSubring ∧ B.O ≤ B''.O ∧ B'.O ≤ B''.O ∧
    ∀ x ∈ F, ∃ a ∈ B''.O, ∃ b ∈ B''.O, b ≠ 0 ∧ x * b = a) ∧
  (∀ (B B' : c.B) (p : c.P) (M : c.M B p), B.O ≤ B'.O →
    ∃ (M' : c.M B' p) (θ : _), M.Match M' (fun _ => True) θ) ∧
  (∀ (B B' : c.B) (p : c.P) (M : c.M B p) (M' : c.M B' p), ∃ θ, M.Match M' (fun _ => True) θ) ∧
  ∀ (B : c.B) (g g' : ℕ) (X : AbS B.O g) (Y : AbS B.O g') (X' : AbS c.Ω g) (Y' : AbS c.Ω g') (gX : X'.A ⟶ X.A)
    (gY : Y'.A ⟶ Y.A) (φ : Hom X' Y'), B.IsStrictlyHenselianSubring → IsBC B.O.subtype X X' gX → IsBC B.O.subtype Y Y' gY →
    ∃ φ₀ : Hom X Y, Hom.m φ ≫ gY = gX ≫ Hom.m φ₀
def SpecialisationMapProperties : Prop := ∀ (c : Ctx) (B : c.B) (p : c.P) (M : c.M B p),
  (∀ (b : c.D.O) y, M.sp (b • y) = orderActionOnPoints M.v.i b (M.sp y)) ∧ (∀ y ∈ c.D.Λ, M.sp y = 0) ∧
  (∀ x : M.v.X.P c.κ, (∃ n : ℕ, 0 < n ∧ n • x = 0) → Loc.HasTrivialConjComponent c.l M.v.i x → ∃ y, c.l.HasTrivialConjugateComponent y ∧ M.sp y = x) ∧
  (∀ y Y, c.l.Et y → (M.sp (y + c.l.ι Y) = 0 ↔ y ∈ c.D.Λ ∧
    ∀ j, ∃ a ∈ M.W c.l, ∃ z, IntV z ∧ (fun i => Y i j) = a + z)) ∧
  M.W c.l ≠ ⊥ ∧
  Nat.card {x : M.v.X.P c.κ // Loc.Tor c.l M.v.i 1 x} =
    qw c.w ^ (c.D.N * (c.D.N - Module.finrank (Kw c.w) (M.W c.l)))
def IsogenyReduction : Prop := ∀ (c : Ctx) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (δ : c.D.G) (m : ℕ),
  Rel δ p p' → 0 < m → (∀ y ∈ c.D.Λ, m • δ⁻¹ • y ∈ c.D.Λ) →
  ∃ φ : Hom M.v.X M'.v.X, IsOrderLinearHom M.v.i M'.v.i φ ∧ HasQuasiInverse φ ∧
    (∀ y, Hom.app φ _ (M.sp (δ • y)) = M'.sp (m • y)) ∧
    (∀ (e : ℚ) (c₁ c₂ : ℕ), c.D.Sim δ e → 0 < e → 0 < c₂ → (c₁ : ℚ) * e = m ^ 2 * c₂ →
      SameCl M.v.X (tp (pb (Hom.m φ) M'.v.L) c₂) (tp M.v.L c₁)) ∧
    ∃ j₁, ∀ j ≥ j₁, ∀ d : ℤ, Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-d) →
      Ord M.v.X (KernelPrimaryTorsion c.l M.v.i φ j) (qw c.w ^ (d.toNat * c.D.N))
def IgusaCalculus : Prop := ∀ c : Ctx,
  (∀ (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (δ : c.D.G), Rel δ p p' →
    M'.W c.l = (M.W c.l).comap (c.l.cw δ).mulVecLin) ∧
  (∀ (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (δ : c.D.G) (a : ℕ) (σ : c.κ →+* c.κ),
    Rel δ p p' → c.l.FrT δ a → (∀ x, σ x = x ^ qw c.w ^ a) →
    (∀ y, IntV y → ∃ y', IntV y' ∧ c.l.cw δ *ᵥ y - y' ∈ M.W c.l) → M.FrMatch M' σ c.l.Et) ∧
  (∀ (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (δ : c.D.G), Rel δ p p' → M.Std c.l →
    c.l.InMirabolicUnitSubgroup δ → M.IsSameIgusaPoint c.l M') ∧
  ∀ (B₁ B₂ B₃ B₄ : c.B) (p p' q q' : c.P) (M : c.M B₁ p) (M' : c.M B₂ p') (N : c.M B₃ q) (N' : c.M B₄ q')
    (δ : c.D.G), Rel δ p q → Rel δ p' q' → M.Std c.l → M'.Std c.l → c.l.InP δ → M.IsSameIgusaPoint c.l M' → N.IsSameIgusaPoint c.l N'
def IgusaOfEqualReduction : Prop := ∀ (c : Ctx) (i : Lev c.D), c.l.Good i →
  (∀ (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (θ : _), M.Std c.l → M'.Std c.l →
    M.Match M' i.Pts θ → ∃ a ∈ i.K, c.l.InP a ∧
      ∀ (B'' : c.B) (q : c.P) (N : c.M B'' q), Rel a p q → N.IsSameIgusaPoint c.l M') ∧
  ∀ (B B' : c.B) (p q : c.P) (M : c.M B p) (N : c.M B' q) (a : c.D.G), a ∈ i.K → Rel a p q → M.Std c.l →
    N.Std c.l → M.IsSameIgusaPoint c.l N → c.l.InP a ∧ (∀ y, c.l.Et y → a • y - y ∈ c.D.Λ) ∧
      ∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw a i j = if i = j then 1 else 0
def LieScal {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (p : InfiniteLevelPoint₂ D s)
    (φ : Hom p.X p.X) (μ : Ω) : Prop :=
  ∃ (d : p.X.Lie) (Da Dφ : Module.End Ω d.V), Lie.IsDifferentialOf d d (End.h (p.i D.a)) Da ∧ Lie.IsDifferentialOf d d φ Dφ ∧
    ∀ v, Da v = s (D.τ D.a) • v → Dφ v = μ • v
def LieConditionConnectedLine : Prop := ∀ (c : Ctx) (B : c.B) (p : c.P) (M : c.M B p) (δ : c.D.G) (m : ℕ) (φ : Hom p.X p.X)
  (μ : c.Ω), 0 < m → IsOrderLinearHom p.i p.i φ → (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y)) → LieScal p φ μ →
  c.l.Slope δ → (M.Std c.l ↔ ∀ a b : 𝓞 c.k, b ≠ 0 →
    Valued.v (integersToCompletion c.w a) = Valued.v (integersToCompletion c.w b * c.l.cw δ 0 0) →
      c.𝒪.valuation (μ * c.s a) = c.𝒪.valuation (m * c.s b))
def Contract : Prop := ∀ (c : Ctx) (B : c.B) (p p' q q' : c.P) (M : c.M B p) (M' : c.M B p') (N : c.M B q)
  (N' : c.M B q') (d : c.D.G) (a j : ℕ) (θ : Hom M.v.X M'.v.X), B.IsStrictlyHenselianSubring → Rel d p q → Rel d p' q' →
  M.Std c.l → M'.Std c.l → c.l.FrT d a → c.l.InP d →
  (∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw d i j = if i = j then 1 else 0) → 0 < a → 0 < j →
  M.Cong M' j θ → PObj.IsIsoBy M.v M'.v θ →
  ∃ θ', PObj.IsIsoBy N.v N'.v θ' ∧ N.Cong N' (j + 1) θ' ∧
    ∀ y y', c.l.Et y → c.l.Et y' → Hom.app θ _ (M.sp y) = M'.sp y' → Hom.app θ' _ (N.sp y) = N'.sp y'
def LiftUniq : Prop := ∀ (c : Ctx) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p'),
  c.Split p → c.Split p' → M.Std c.l → M'.Std c.l → M.IsSameIgusaPoint c.l M' →
  ∃ a, Rel a p p' ∧ (∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ) ∧ c.l.InP a ∧ (∀ y, c.l.Et y → a • y - y ∈ c.D.Λ) ∧
    ∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw a i j = if i = j then 1 else 0
structure ProjectiveModelSetting (c : Ctx) : Type 1 where
  i : Lev c.D
  ht : i.t = c.t
  good : c.l.Good i
  R : Type
  [cr : CommRing R]
  [dom : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  s₀ : 𝓞 c.k →+* R
  r : R →+* c.𝒪
  [loc : IsLocalHom r]
  inj : Function.Injective r
  inj₀ : Function.Injective s₀
  alg : ∀ x : c.Ω, IsAlgebraic (c.𝒪.subtype.comp r).range x
  hs : r.comp s₀ = c.s
  res : ∀ x : R, ∃ a, x - s₀ a ∈ maximalIdeal R
  S : Sh i s₀
  proper : IsProper S.f
attribute [instance] ProjectiveModelSetting.cr ProjectiveModelSetting.dom ProjectiveModelSetting.dvr ProjectiveModelSetting.loc
namespace ProjectiveModelSetting
variable {c : Ctx} (h : ProjectiveModelSetting c)
def Red (p : c.P) (z : Sp c.κ ⟶ h.S.X) : Prop := ∃ (u : NaiveModuliObject₂ h.i c.Ω) (y : Sp c.𝒪 ⟶ h.S.X),
  IsImageAtLevel₂ h.i p u ∧ y ≫ h.S.f = spm h.r ∧ spm c.𝒪.subtype ≫ y ≫ h.S.c = h.S.pt (c.𝒪.subtype.comp h.r) u ∧
  spm (residue c.𝒪) ≫ y = z
def Over (B : c.B) (p : c.P) (y : Sp B.O ⟶ h.S.X) : Prop := ∃ (u : NaiveModuliObject₂ h.i c.Ω) (r₀ : h.R →+* B.O),
  IsImageAtLevel₂ h.i p u ∧ B.inc.comp r₀ = h.r ∧ y ≫ h.S.f = spm r₀ ∧
  spm B.O.subtype ≫ y ≫ h.S.c = h.S.pt (c.𝒪.subtype.comp h.r) u
end ProjectiveModelSetting
def RedCalc : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c),
  (∀ p, ∃! z, h.Red p z) ∧ (∀ z : Sp c.κ ⟶ h.S.X, z ≫ h.S.f = spm ((residue _).comp h.r) → ∃ p, h.Red p z) ∧
  (∀ p, ∃ (B : c.B) (y : _), B.IsStrictlyHenselianSubring ∧ h.Over B p y) ∧
  (∀ B p y, h.Over B p y → Nonempty (c.M B p) ∧ h.Red p (spm ((residue _).comp B.inc) ≫ y)) ∧
  (∀ (B B' : c.B) p p' (M : c.M B p) (M' : c.M B' p') z z' (σ : c.κ →+* c.κ), h.Red p z → h.Red p' z' →
    σ.comp ((residue _).comp h.r) = (residue _).comp h.r → (z' = spm σ ≫ z ↔ M.FrMatch M' σ h.i.Pts)) ∧
  (∀ (B B' : c.B) p p' (M : c.M B p) (M' : c.M B' p') z z', h.Red p z → h.Red p' z' →
    (z = z' ↔ ∃ θ, M.Match M' h.i.Pts θ)) ∧
  ∀ (B : c.B) p p' (M : c.M B p) (M' : c.M B p') y y' (j : ℕ), B.IsStrictlyHenselianSubring → h.Over B p y → h.Over B p' y' → 0 < j →
    (spm (Ideal.Quotient.mk (maximalIdeal B.O ^ j)) ≫ y = spm (Ideal.Quotient.mk (maximalIdeal B.O ^ j)) ≫ y' ↔
      ∃ θ, M.Match M' h.i.Pts θ ∧ M.Cong M' j θ)
def CanRat : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (B : c.B) (p q : c.P) (M : c.M B p) (y : Sp B.O ⟶ h.S.X)
  (d : c.D.G) (a : ℕ), B.IsStrictlyHenselianSubring → h.Over B p y → M.Std c.l → Rel d p q → c.l.FrT d a → c.l.InP d →
  (∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw d i j = if i = j then 1 else 0) → (∀ j, j ≠ 0 → c.l.cw d 0 j = 0) →
  ∃ y', h.Over B q y'
def FinRed : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (δ : c.D.G) (z : Sp c.κ ⟶ h.S.X),
  {z' | ∃ p p', Rel δ p p' ∧ h.Red p z ∧ h.Red p' z'}.Finite
def HeckeCorrespondenceExists₂ : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (K : Type) [Field K] [Algebra h.R K] [IsFractionRing h.R K]
  (j : Lev c.D) (T : Sh j ((algebraMap h.R K).comp h.s₀)) (S' : Sh h.i ((algebraMap h.R K).comp h.s₀))
  (e : S'.X ⟶ h.S.X) (δ δ₂ : c.D.G) (a₁ a₂ : T.X ⟶ S'.X), IsPullback e S'.f h.S.f (spm (algebraMap h.R K)) →
  (∀ (A : Type) [CommRing A] (s : K →+* A) (u : NaiveModuliObject₂ h.i A) (x : Sp A ⟶ S'.X), x ≫ S'.c = S'.pt s u →
    x ≫ e ≫ h.S.c = h.S.pt (s.comp (algebraMap h.R K)) u) →
  IsHeckeMap₂ T S' δ a₁ → IsHeckeMap₂ T S' δ₂ a₂ → IsFinite a₂ → Etale a₂ → Smooth h.S.f →
  ∃ (C : SmallScheme₄) (g : C ⟶ Sp h.R) (c₁ c₂ : C ⟶ h.S.X) (j' : T.X ⟶ C), c₁ ≫ h.S.f = g ∧ c₂ ≫ h.S.f = g ∧
    IsFinite c₂ ∧ Flat g ∧ IsPullback j' T.f g (spm (algebraMap h.R K)) ∧ j' ≫ c₂ = a₂ ≫ e ∧ j' ≫ c₁ = a₁ ≫ e
def LiftEx : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (B : c.B) (p : c.P) (M : c.M B p), Finite (ResidueField h.R) → Smooth h.S.f →
  (∀ (K : Type) [Field K] [Algebra h.R K] [IsFractionRing h.R K] (j : Lev c.D)
    (T : Sh j ((algebraMap h.R K).comp h.s₀)), IsProper T.f) →
  M.Std c.l → ∃ (p' : c.P) (B' : c.B) (M' : c.M B' p'), c.Split p' ∧ M'.Std c.l ∧ M.IsSameIgusaPoint c.l M'
def ShSmooth : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (K : Type) [Field K] [Algebra h.R K] [IsFractionRing h.R K]
  (S' : SmallScheme₄) (f' : S' ⟶ Sp K) (e : S' ⟶ h.S.X), Finite (ResidueField h.R) →
  IsPullback e f' h.S.f (spm (algebraMap h.R K)) →
  (∀ Z ∈ irreducibleComponents S', ((c.D.N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z) →
  SmoothOfRelativeDimension (c.D.N - 1) h.S.f
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels
namespace LocalAnnihilatorLattice
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

def Ann (D : Dat k) (y : D.V) : Ideal D.Z where
  carrier := {z | (z : D.O) • y ∈ D.Λ}
  add_mem' := fun {a b} ha hb => by
    have : ((a + b : D.Z) : D.O) • y = (a : D.O) • y + (b : D.O) • y := by
      rw [Subring.coe_add, add_smul]
    show ((a + b : D.Z) : D.O) • y ∈ D.Λ
    rw [this]; exact D.Λ.add_mem ha hb
  zero_mem' := by
    show ((0 : D.Z) : D.O) • y ∈ D.Λ
    simp
  smul_mem' := fun c x hx => by
    have : ((c * x : D.Z) : D.O) • y = (c : D.O) • (x : D.O) • y := by
      rw [Subring.coe_mul, mul_smul]
    show ((c • x : D.Z) : D.O) • y ∈ D.Λ
    rw [smul_eq_mul, this]; exact D.Λ.smul_mem _ hx

theorem mem_Ann {y : D.V} {z : D.Z} : z ∈ Ann D y ↔ (z : D.O) • y ∈ D.Λ := Iff.rfl

theorem top_of_one {y : D.V} (h : Ann D y = ⊤) : y ∈ D.Λ := by
  have : (1 : D.Z) ∈ Ann D y := by rw [h]; trivial
  simpa [mem_Ann] using this

theorem mem_of_rad {y : D.V} (h : (1 : D.Z) ∈ (Ann D y).radical) : y ∈ D.Λ := by
  apply top_of_one
  have := (Ideal.radical_eq_top (I := Ann D y)).1 ((Ideal.eq_top_iff_one _).2 h)
  exact this

theorem ann_nat {y : D.V} {n : ℕ} : ((n : D.Z) ∈ Ann D y) ↔ n • y ∈ D.Λ := by
  rw [mem_Ann]
  have : (((n : D.Z)) : D.O) • y = n • y := by
    rw [show ((n : D.Z) : D.O) = (n : D.O) by simp, Nat.cast_smul_eq_nsmul]
  rw [this]

theorem ann_smul {y : D.V} {x z : D.Z} : x ∈ Ann D ((z : D.O) • y) ↔ x * z ∈ Ann D y := by
  rw [mem_Ann, mem_Ann, Subring.coe_mul, mul_smul]

theorem ann_add {y y' : D.V} {x : D.Z} (h : x ∈ Ann D y) (h' : x ∈ Ann D y') : x ∈ Ann D (y + y') := by
  rw [mem_Ann, smul_add]; exact D.Λ.add_mem h h'

theorem ann_neg {y : D.V} {x : D.Z} (h : x ∈ Ann D y) : x ∈ Ann D (-y) := by
  rw [mem_Ann, smul_neg]; exact D.Λ.neg_mem h

theorem ann_of_mem {y : D.V} (x : D.Z) (h : y ∈ D.Λ) : x ∈ Ann D y := D.Λ.smul_mem _ h

theorem rad_add {y y' : D.V} {x : D.Z} (h : x ∈ (Ann D y).radical) (h' : x ∈ (Ann D y').radical) :
    x ∈ (Ann D (y + y')).radical := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a + b, ann_add ?_ ?_⟩
  · rw [pow_add, mul_comm]; exact Ideal.mul_mem_left _ _ ha
  · rw [pow_add]; exact Ideal.mul_mem_left _ _ hb

theorem rad_pow {I : Ideal D.Z} {x x' : D.Z} (h : x ∈ I.radical) (h' : x' ∈ I.radical) :
    ∃ n : ℕ, x ^ n ∈ I ∧ x' ^ n ∈ I := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a + b, ?_, ?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_right _ _ ha
  · rw [pow_add]; exact Ideal.mul_mem_left _ _ hb

section arith
variable (l : Loc D w)

theorem coe_a' : ((D.a' : D.Z) : D.O) = star (D.a : D.O) := by
  have h := D.a_tr
  have : ((D.a' : D.Z) : D.O) = (D.t₀ : D.O) - (D.a : D.O) := by simp [Dat.a']
  rw [this, ← h]; abel

theorem star_pi : star ((l.π : D.Z) : D.O) = (l.π' : D.Z) := by
  simp [Loc.π, Loc.π', coe_a']

theorem star_pi' : star ((l.π' : D.Z) : D.O) = (l.π : D.Z) := by
  rw [← star_pi, star_star]

theorem pi_add : (l.π + l.π' : D.Z) = ((D.t₀ - 2 * l.r : ℤ) : D.Z) := by
  simp only [Loc.π, Loc.π', Dat.a']; push_cast; ring

theorem pi_mul : (l.π * l.π' : D.Z) = ((D.m₀ - l.r * D.t₀ + l.r ^ 2 : ℤ) : D.Z) := by
  have h : (D.a * D.a' : D.Z) = (D.m₀ : D.Z) := by
    apply Subtype.ext
    rw [Subring.coe_mul, coe_a', D.a_mul_star]; simp
  have h2 : D.a + D.a' = (D.t₀ : D.Z) := by simp [Dat.a']
  simp only [Loc.π, Loc.π']
  push_cast
  linear_combination h - (l.r : D.Z) * h2

theorem tau_int (n : ℤ) : D.τ (n : D.Z) = (n : 𝓞 k) := map_intCast _ _

theorem int_mem_w {n : ℤ} (h : (n : 𝓞 k) ∈ w.asIdeal) : (l.p : ℤ) ∣ n := by
  by_contra hn
  have hc : IsCoprime (l.p : ℤ) n :=
    ((Nat.prime_iff_prime_int.1 l.prime).irreducible.coprime_iff_not_dvd).2 hn
  obtain ⟨u, v, huv⟩ := hc
  have h1 : ((u * l.p + v * n : ℤ) : 𝓞 k) ∈ w.asIdeal := by
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (by simpa using l.p_mem)) (Ideal.mul_mem_left _ _ h)
  rw [huv] at h1
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))

theorem tau_pi : D.τ l.π ∈ w.asIdeal := by
  have := l.r_mem
  simpa [Loc.π] using this

theorem tau_pi'_not : D.τ l.π' ∉ w.asIdeal := by
  intro h
  apply l.dis_notMem
  have : D.dis = D.τ l.π - D.τ l.π' := by simp [Dat.dis, Loc.π, Loc.π']
  rw [this]; exact Ideal.sub_mem _ (tau_pi l) h

theorem dvd_n : (l.p : ℤ) ∣ D.m₀ - l.r * D.t₀ + l.r ^ 2 := by
  apply int_mem_w l
  rw [← tau_int, ← pi_mul, map_mul]
  exact Ideal.mul_mem_right _ _ (tau_pi l)

theorem not_dvd_m : ¬ (l.p : ℤ) ∣ D.t₀ - 2 * l.r := by
  intro h
  obtain ⟨c, hc⟩ := h
  apply tau_pi'_not l
  have h1 : D.τ l.π' = ((l.p * c : ℤ) : 𝓞 k) - D.τ l.π := by
    rw [← hc, ← tau_int, ← pi_add, map_add]; ring
  rw [h1]
  refine Ideal.sub_mem _ ?_ (tau_pi l)
  push_cast
  exact Ideal.mul_mem_right _ _ (by simpa using l.p_mem)

theorem n_ne : D.m₀ - l.r * D.t₀ + l.r ^ 2 ≠ 0 := by
  intro h0
  have h1 : (l.π * l.π' : D.Z) = 0 := by rw [pi_mul, h0]; simp
  have hs : ∀ z z' : D.Z, star (z : D.O) = z' → z = 0 → z' = 0 := fun z z' h hz => by
    apply Subtype.ext
    rw [← h, hz]; simp
  have h2 : l.π = 0 ∧ l.π' = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact ⟨h, hs _ _ (star_pi l) h⟩
    · exact ⟨hs _ _ (star_pi' l) h, h⟩
  apply not_dvd_m l
  apply int_mem_w l
  rw [← tau_int, ← pi_add, h2.1, h2.2]; simp

theorem pi_mul_dvd : ∃ s : D.Z, l.π * l.π' = (l.p : D.Z) * s := by
  obtain ⟨c, hc⟩ := dvd_n l
  exact ⟨c, by rw [pi_mul, hc]; push_cast; ring⟩

theorem pi_cop : ∃ u v : D.Z, (l.π + l.π') * u + (l.p : D.Z) * v = 1 := by
  have hc : IsCoprime (l.p : ℤ) (D.t₀ - 2 * l.r) :=
    ((Nat.prime_iff_prime_int.1 l.prime).irreducible.coprime_iff_not_dvd).2 (not_dvd_m l)
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨v, u, ?_⟩
  rw [pi_add]
  have := congrArg (Int.cast : ℤ → D.Z) huv
  push_cast at this ⊢
  linear_combination this

theorem nat_cop {m : ℕ} (j : ℕ) (h : ¬ l.p ∣ m) : ∃ u v : D.Z, (m : D.Z) * u + (l.p : D.Z) ^ j * v = 1 := by
  have hc : IsCoprime (l.p : ℤ) (m : ℤ) :=
    ((Nat.prime_iff_prime_int.1 l.prime).irreducible.coprime_iff_not_dvd).2 (by exact_mod_cast h)
  obtain ⟨u, v, huv⟩ := hc.pow_left (m := j)
  refine ⟨v, u, ?_⟩
  have := congrArg (Int.cast : ℤ → D.Z) huv
  push_cast at this ⊢
  linear_combination this

theorem unit_mod_w {c : D.Z} (h : D.τ c ∉ w.asIdeal) :
    ∃ z z₁ z₂ : D.Z, c * z = 1 + l.b₀ * z₁ + (l.p : D.Z) * z₂ := by
  obtain ⟨x, i, hi, hx⟩ := w.isMaximal.exists_inv h
  obtain ⟨z, hz⟩ := l.τ_surj 1 x
  rw [pow_one] at hz
  have h1 : D.τ (c * z - 1) ∈ w.asIdeal ^ 1 := by
    rw [pow_one]
    have : D.τ (c * z - 1) = D.τ c * (D.τ z - x) - i := by
      rw [map_sub, map_mul, map_one]; linear_combination hx
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hz) hi
  obtain ⟨z₁, z₂, h2⟩ := (l.τ_pow 1 _).1 h1
  refine ⟨z, z₁, z₂, ?_⟩
  rw [pow_one, pow_one] at h2
  linear_combination h2

theorem pi_in_p : ∃ z₁ z₂ : D.Z, l.π = l.b₀ * z₁ + (l.p : D.Z) * z₂ := by
  have h1 : D.τ l.π ∈ w.asIdeal ^ 1 := by rw [pow_one]; exact tau_pi l
  obtain ⟨z₁, z₂, h2⟩ := (l.τ_pow 1 _).1 h1
  exact ⟨z₁, z₂, by simpa using h2⟩

theorem tau_b0 : D.τ l.b₀ ∈ w.asIdeal := by
  have : D.τ l.b₀ ∈ w.asIdeal ^ 1 := (l.τ_pow 1 _).2 ⟨1, 0, by simp⟩
  simpa using this

theorem etaleCentral_mul {c c' : D.Z} (h : l.EtC c) (h' : l.EtC c') : l.EtC (c * c') := by
  obtain ⟨h1, d, b₁, b₂, h2⟩ := h
  obtain ⟨h1', d', b₁', b₂', h2'⟩ := h'
  refine ⟨?_, d * d', b₁ + b₁' + l.π' * b₁ * b₁' + (l.p : D.Z) * b₂ * b₁',
    b₂ + b₂' + (l.p : D.Z) * b₂ * b₂' + l.π' * b₁ * b₂', ?_⟩
  · rw [map_mul]
    intro h
    rcases w.isPrime.mem_or_mem h with h | h
    · exact h1 h
    · exact h1' h
  · linear_combination (c' * d') * h2 + (1 + l.π' * b₁ + (l.p : D.Z) * b₂) * h2'

theorem etaleCentral_natCast {m : ℕ} (h : ¬ l.p ∣ m) : l.EtC (m : D.Z) := by
  refine ⟨?_, ?_⟩
  · intro h1
    have : ((m : ℤ) : 𝓞 k) ∈ w.asIdeal := by
      have h2 : D.τ (m : D.Z) = ((m : ℤ) : 𝓞 k) := by simp
      rwa [h2] at h1
    exact h (by exact_mod_cast int_mem_w l this)
  · obtain ⟨u, v, huv⟩ := nat_cop l 1 h
    exact ⟨u, 0, -v, by linear_combination huv⟩

theorem one_rad {I : Ideal D.Z} {c : D.Z} (hc : l.EtC c) (h : c ∈ I.radical) (hb : l.b ∈ I.radical)
    (hp : (l.p : D.Z) ∈ I.radical) : (1 : D.Z) ∈ I.radical := by
  obtain ⟨h1, c', b₁, b₂, h2⟩ := hc
  obtain ⟨z, z₁, z₂, h3⟩ := unit_mod_w l h1
  have e1 : 1 + l.π' * b₁ ∈ I.radical := by
    have : 1 + l.π' * b₁ = c * c' - (l.p : D.Z) * b₂ := by linear_combination -h2
    rw [this]; exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_right _ _ hp)
  have e2 : 1 + l.b₀ * z₁ ∈ I.radical := by
    have : 1 + l.b₀ * z₁ = c * z - (l.p : D.Z) * z₂ := by linear_combination -h3
    rw [this]; exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_right _ _ hp)
  have e3 : l.b * (b₁ * z₁) ∈ I.radical := Ideal.mul_mem_right _ _ hb
  have : (1 : D.Z) = l.b * (b₁ * z₁) - (1 + l.π' * b₁) * (l.b₀ * z₁) + (1 + l.b₀ * z₁) := by
    simp only [Loc.b]; ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.sub_mem _ e3 (Ideal.mul_mem_right _ _ e1)) e2

end arith

theorem idem_pow {R : Type} [Monoid R] [Finite R] (x : R) : ∃ k : ℕ, 1 ≤ k ∧ x ^ (2 * k) = x ^ k := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x ^ i)
  have key : ∀ i j : ℕ, i < j → x ^ i = x ^ j → ∃ k : ℕ, 1 ≤ k ∧ x ^ (2 * k) = x ^ k := by
    intro i j hij h
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have step : ∀ t q : ℕ, x ^ (i + t + q * (d + 1)) = x ^ (i + t) := by
      intro t q
      induction q with
      | zero => simp
      | succ q ih =>
        have h1 : x ^ (i + (d + 1) + t) = x ^ (i + t) := by rw [pow_add, ← h, ← pow_add]
        calc x ^ (i + t + (q + 1) * (d + 1)) = x ^ (i + (d + 1) + t + q * (d + 1)) := by congr 1; ring
          _ = x ^ (i + (d + 1) + t) * x ^ (q * (d + 1)) := by rw [pow_add]
          _ = x ^ (i + t) * x ^ (q * (d + 1)) := by rw [h1]
          _ = x ^ (i + t + q * (d + 1)) := by rw [← pow_add]
          _ = x ^ (i + t) := ih
    refine ⟨(i + 1) * (d + 1), by nlinarith, ?_⟩
    have hk : (i + 1) * (d + 1) = i + (i * d + d + 1 - 0) - 0 := by
      simp only [Nat.sub_zero]; ring
    have := step (i * d + d + 1) (i + 1)
    have e1 : i + (i * d + d + 1) + (i + 1) * (d + 1) = 2 * ((i + 1) * (d + 1)) := by ring
    have e2 : i + (i * d + d + 1) = (i + 1) * (d + 1) := by ring
    rwa [e1, e2] at this
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key i j h1 h
  · exact key j i h1 h.symm

theorem fin_idem (x : D.Z) {N : ℕ} (hN : N ≠ 0) : ∃ k : ℕ, 1 ≤ k ∧ ∃ s : D.Z, x ^ (2 * k) - x ^ k = (N : D.Z) * s := by
  haveI : CharZero D.Z := D.τ.charZero
  haveI : IsNoetherian ℤ D.O := isNoetherian_of_isNoetherianRing_of_finite ℤ D.O
  haveI : Module.Finite ℤ D.Z :=
    Module.Finite.of_injective ((Subring.subtype _ : D.Z →+* D.O).toAddMonoidHom.toIntLinearMap)
      Subtype.val_injective
  haveI : Finite (D.Z ⧸ Ideal.span {(N : D.Z)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using hN)
  obtain ⟨k, hk, h⟩ := idem_pow (Ideal.Quotient.mk (Ideal.span {(N : D.Z)}) x)
  refine ⟨k, hk, ?_⟩
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [← hs]; ring⟩

end LocalAnnihilatorLattice
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels
namespace LocalAnnihilatorLattice
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem coe_pow' (x : D.Z) (n : ℕ) : ((x ^ n : D.Z) : D.O) = (x : D.O) ^ n := by norm_cast

theorem pow_mem_Ann {x : D.Z} {n : ℕ} {y : D.V} : x ^ n ∈ Ann D y ↔ (x : D.O) ^ n • y ∈ D.Λ := by
  rw [mem_Ann, coe_pow']

theorem prime_pow_mem_annihilator_iff {n : ℕ} {y : D.V} : (l.p : D.Z) ^ n ∈ Ann D y ↔ l.p ^ n • y ∈ D.Λ := by
  rw [← ann_nat]; push_cast; rfl

theorem exists_pow_smul_mem_of_mem_radical {y : D.V} (h : l.π' ∈ (Ann D y).radical) (h' : (l.p : D.Z) ∈ (Ann D y).radical) :
    ∃ n : ℕ, (l.π' : D.O) ^ n • y ∈ D.Λ ∧ l.p ^ n • y ∈ D.Λ := by
  obtain ⟨n, h1, h2⟩ := rad_pow h h'
  exact ⟨n, pow_mem_Ann.1 h1, (prime_pow_mem_annihilator_iff l).1 h2⟩

theorem wt_of_rad {y : D.V} (h : l.b₀ ∈ (Ann D y).radical) (h' : (l.p : D.Z) ∈ (Ann D y).radical) :
    ∃ n : ℕ, (l.b₀ : D.O) ^ n • y ∈ D.Λ ∧ l.p ^ n • y ∈ D.Λ := by
  obtain ⟨n, h1, h2⟩ := rad_pow h h'
  exact ⟨n, pow_mem_Ann.1 h1, (prime_pow_mem_annihilator_iff l).1 h2⟩

theorem visible_mem {m n : ℕ} {y : D.V} : (l.π : D.O) ^ n • m • y ∈ D.Λ ↔ (m : D.Z) * l.π ^ n ∈ Ann D y := by
  rw [mem_Ann, mul_comm, Subring.coe_mul, mul_smul, coe_pow',
    show ((m : D.Z) : D.O) = (m : D.O) by simp, Nat.cast_smul_eq_nsmul]

theorem visible_iff_mem_radical {y : D.V} : l.HasTrivialConjugateComponent y ↔ ∃ m : ℕ, ¬ l.p ∣ m ∧ (m : D.Z) * l.π ∈ (Ann D y).radical := by
  constructor
  · rintro ⟨m, n, hm, h⟩
    refine ⟨m, hm, n + 1, ?_⟩
    have : ((m : D.Z) * l.π) ^ (n + 1) = (m : D.Z) ^ n * l.π * ((m : D.Z) * l.π ^ n) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ ((visible_mem l).1 h)
  · rintro ⟨m, hm, a, ha⟩
    refine ⟨m ^ a, a, fun h => hm (l.prime.dvd_of_dvd_pow h), (visible_mem l).2 ?_⟩
    rw [mul_pow] at ha
    simpa using ha

theorem visible_of_mem_lattice {y : D.V} (h : y ∈ D.Λ) : l.HasTrivialConjugateComponent y :=
  ⟨1, 0, fun h => l.prime.one_lt.ne' (Nat.dvd_one.1 h), by simpa using h⟩

theorem visible_add {y y' : D.V} (h : l.HasTrivialConjugateComponent y) (h' : l.HasTrivialConjugateComponent y') : l.HasTrivialConjugateComponent (y + y') := by
  obtain ⟨m, hm, h1⟩ := (visible_iff_mem_radical l).1 h
  obtain ⟨m', hm', h2⟩ := (visible_iff_mem_radical l).1 h'
  refine (visible_iff_mem_radical l).2 ⟨m * m', fun h => ?_, rad_add ?_ ?_⟩
  · rcases (Nat.Prime.dvd_mul l.prime).1 h with h | h
    · exact hm h
    · exact hm' h
  · have : ((m * m' : ℕ) : D.Z) * l.π = (m' : D.Z) * ((m : D.Z) * l.π) := by push_cast; ring
    rw [this]; exact Ideal.mul_mem_left _ _ h1
  · have : ((m * m' : ℕ) : D.Z) * l.π = (m : D.Z) * ((m' : D.Z) * l.π) := by push_cast; ring
    rw [this]; exact Ideal.mul_mem_left _ _ h2

theorem visible_neg {y : D.V} (h : l.HasTrivialConjugateComponent y) : l.HasTrivialConjugateComponent (-y) := by
  obtain ⟨m, n, hm, h⟩ := h
  refine ⟨m, n, hm, ?_⟩
  rw [smul_neg, smul_neg]; exact D.Λ.neg_mem h

theorem visible_of_etale {y : D.V} (h : l.Et y) : l.HasTrivialConjugateComponent y := by
  obtain ⟨c, ⟨-, c', b₁, b₂, hc⟩, hy⟩ := h
  obtain ⟨N, hN0, hN⟩ := D.tors y
  obtain ⟨j, M, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0.ne' l.p l.prime.ne_one
  have hNa : (l.p : D.Z) ^ j * (M : D.Z) ∈ Ann D y := by
    have := ann_nat.2 hN
    push_cast at this
    exact this
  have hMp : (M : D.Z) * (l.p : D.Z) ∈ (Ann D y).radical := by
    refine ⟨j + 1, ?_⟩
    have : ((M : D.Z) * (l.p : D.Z)) ^ (j + 1) = (M : D.Z) ^ j * (l.p : D.Z) * ((l.p : D.Z) ^ j * (M : D.Z)) := by ring
    rw [this]; exact Ideal.mul_mem_left _ _ hNa
  obtain ⟨s, hs⟩ := pi_mul_dvd l
  refine (visible_iff_mem_radical l).2 ⟨M, hM, ?_⟩
  have e : (M : D.Z) * l.π = (M : D.Z) * l.π * c' * c - (s * b₁) * ((M : D.Z) * (l.p : D.Z))
      - (l.π * b₂) * ((M : D.Z) * (l.p : D.Z)) := by
    linear_combination (-(M : D.Z) * l.π) * hc - ((M : D.Z) * b₁) * hs
  rw [e]
  refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.le_radical hy))
    (Ideal.mul_mem_left _ _ hMp)) (Ideal.mul_mem_left _ _ hMp)

theorem vis_of_pow_smul_mem {y : D.V} (h : ∃ n : ℕ, (l.b₀ : D.O) ^ n • y ∈ D.Λ ∧ l.p ^ n • y ∈ D.Λ) : l.HasTrivialConjugateComponent y := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨z₁, z₂, hz⟩ := pi_in_p l
  refine (visible_iff_mem_radical l).2 ⟨1, fun h => l.prime.one_lt.ne' (Nat.dvd_one.1 h), ?_⟩
  rw [Nat.cast_one, one_mul, hz]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ⟨n, pow_mem_Ann.2 h1⟩)
    (Ideal.mul_mem_right _ _ ⟨n, (prime_pow_mem_annihilator_iff l).2 h2⟩)

theorem mem_lattice_of_vis_of_pow_smul_mem {y : D.V} {n : ℕ} (h : l.HasTrivialConjugateComponent y) (h1 : (l.π' : D.O) ^ n • y ∈ D.Λ) (h2 : l.p ^ n • y ∈ D.Λ) :
    y ∈ D.Λ := by
  obtain ⟨m, hm, h3⟩ := (visible_iff_mem_radical l).1 h
  have r1 : l.π' ∈ (Ann D y).radical := ⟨n, pow_mem_Ann.2 h1⟩
  have r2 : (l.p : D.Z) ∈ (Ann D y).radical := ⟨n, (prime_pow_mem_annihilator_iff l).2 h2⟩
  obtain ⟨u, v, huv⟩ := nat_cop l 1 hm
  obtain ⟨u', v', huv'⟩ := pi_cop l
  have r3 : l.π ∈ (Ann D y).radical := by
    have : l.π = u * ((m : D.Z) * l.π) + (l.π * v) * (l.p : D.Z) := by linear_combination (-l.π) * huv
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3) (Ideal.mul_mem_left _ _ r2)
  apply mem_of_rad
  have : (1 : D.Z) = u' * l.π + u' * l.π' + v' * (l.p : D.Z) := by linear_combination -huv'
  rw [this]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ r3) (Ideal.mul_mem_left _ _ r1))
    (Ideal.mul_mem_left _ _ r2)

theorem pi_pow_unit (k : ℕ) : ∃ u b₁ b₂ : D.Z, l.π ^ k * u = 1 + l.π' * b₁ + (l.p : D.Z) * b₂ := by
  obtain ⟨u, v, huv⟩ := pi_cop l
  induction k with
  | zero => exact ⟨1, 0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨x, b₁, b₂, h⟩ := ih
    refine ⟨x * u, b₁ - u * (1 + l.π' * b₁ + (l.p : D.Z) * b₂), b₂ - v * (1 + l.π' * b₁ + (l.p : D.Z) * b₂), ?_⟩
    linear_combination (l.π * u) * h + (1 + l.π' * b₁ + (l.p : D.Z) * b₂) * huv

theorem etaleCentral_pow_add_one_sub_mul {e f : D.Z} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') (he : e = l.π ^ k) (hf : f = l.b₀ ^ k') :
    l.EtC (e + (1 - f) * l.π') := by
  subst he hf
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : D.τ (l.π ^ k) ∈ w.asIdeal := by
      rw [map_pow]; exact Ideal.pow_mem_of_mem _ (tau_pi l) _ (by omega)
    have h2 : D.τ (l.b₀ ^ k') ∈ w.asIdeal := by
      rw [map_pow]; exact Ideal.pow_mem_of_mem _ (tau_b0 l) _ (by omega)
    rw [map_add, map_mul] at h
    have h3 := (Ideal.add_mem_iff_right _ h1).1 h
    rcases w.isPrime.mem_or_mem h3 with h4 | h4
    · rw [map_sub, map_one] at h4
      have := Ideal.add_mem _ h4 h2
      rw [sub_add_cancel] at this
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
    · exact tau_pi'_not l h4
  · obtain ⟨u, b₁, b₂, h⟩ := pi_pow_unit l k
    exact ⟨u, b₁ + (1 - l.b₀ ^ k') * u, b₂, by linear_combination h⟩

theorem tri (y : D.V) : ∃ E U W : D.V, y = E + U + W ∧ l.Et E ∧
    (∃ n : ℕ, (l.π' : D.O) ^ n • U ∈ D.Λ ∧ l.p ^ n • U ∈ D.Λ) ∧
    (∃ n : ℕ, (l.b₀ : D.O) ^ n • W ∈ D.Λ ∧ l.p ^ n • W ∈ D.Λ) := by
  obtain ⟨N, hN0, hN⟩ := D.tors y
  obtain ⟨j, M, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0.ne' l.p l.prime.ne_one
  have hNa : (l.p : D.Z) ^ j * (M : D.Z) ∈ Ann D y := by
    have := ann_nat.2 hN
    push_cast at this
    exact this
  have hp0 : l.p ^ j ≠ 0 := pow_ne_zero _ l.prime.ne_zero
  obtain ⟨A, B, hAB⟩ := nat_cop l j hM
  obtain ⟨k₁, hk, s, hs⟩ := fin_idem l.π hp0
  obtain ⟨k₂, hk', s', hs'⟩ := fin_idem l.b₀ hp0
  obtain ⟨e, he⟩ : ∃ e, e = l.π ^ k₁ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = l.b₀ ^ k₂ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (l.p : D.Z) ^ j := ⟨_, rfl⟩
  have hee : e * e - e = P * s := by
    rw [he, hP, ← pow_add, ← two_mul, hs]; push_cast; rfl
  have hff : f * f - f = P * s' := by
    rw [hf, hP, ← pow_add, ← two_mul, hs']; push_cast; rfl
  rw [← hP] at hNa hAB
  have mem : ∀ t x : D.Z, x = t * (P * (M : D.Z)) → x ∈ Ann D y := fun t x h => by
    rw [h]; exact Ideal.mul_mem_left _ _ hNa
  obtain ⟨z0, hz0⟩ : ∃ z, z = P * B := ⟨_, rfl⟩
  obtain ⟨zU, hzU⟩ : ∃ z, z = (M : D.Z) * A * e := ⟨_, rfl⟩
  obtain ⟨zW, hzW⟩ : ∃ z, z = (M : D.Z) * A * (1 - e) * (1 - f) := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z, z = (M : D.Z) * A * (1 - e) * f := ⟨_, rfl⟩
  have hsum : z0 + z2 + zU + zW = 1 := by
    rw [hz0, hz2, hzU, hzW]; linear_combination hAB
  have rP : ∀ z : D.Z, P * z ∈ Ann D y → (l.p : D.Z) ∈ (Ann D ((z : D.O) • y)).radical := fun z h =>
    ⟨j, ann_smul.2 (by rw [← hP]; exact h)⟩
  refine ⟨(z0 : D.O) • y + (z2 : D.O) • y, (zU : D.O) • y, (zW : D.O) • y, ?_, ?_, ?_, ?_⟩
  · have h1 : ((z0 + z2 + zU + zW : D.Z) : D.O) • y = y := by rw [hsum]; simp
    simp only [Subring.coe_add, add_smul] at h1
    exact h1.symm
  · refine ⟨(M : D.Z) * (e + (1 - f) * l.π'), etaleCentral_mul l (etaleCentral_natCast l hM) (etaleCentral_pow_add_one_sub_mul l hk hk' he hf), ?_⟩
    apply ann_add
    · refine ann_smul.2 (mem ((e + (1 - f) * l.π') * B) _ ?_)
      rw [hz0]; ring
    · refine ann_smul.2 (mem ((M : D.Z) * A * (-(s * f) - s' * (1 - e) * l.π')) _ ?_)
      rw [hz2]; linear_combination ((M : D.Z) ^ 2 * A * f) * (-hee) + ((M : D.Z) ^ 2 * A * (1 - e) * l.π') * (-hff)
  · apply exists_pow_smul_mem_of_mem_radical l _ (rP _ (mem (A * e) _ (by rw [hzU]; ring)))
    have r1 : (1 - e) ∈ Ann D ((zU : D.O) • y) :=
      ann_smul.2 (mem (-A * s) _ (by rw [hzU]; linear_combination ((M : D.Z) * A) * (-hee)))
    have r2 : (l.p : D.Z) ∈ (Ann D ((zU : D.O) • y)).radical := rP _ (mem (A * e) _ (by rw [hzU]; ring))
    obtain ⟨k₀, rfl⟩ : ∃ k₀, k₁ = k₀ + 1 := ⟨k₁ - 1, by omega⟩
    obtain ⟨t, ht⟩ := pi_mul_dvd l
    have : l.π' = l.π' * (1 - e) + (l.π ^ k₀ * t) * (l.p : D.Z) := by
      rw [he]; linear_combination (l.π ^ k₀) * ht
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.le_radical r1)) (Ideal.mul_mem_left _ _ r2)
  · apply wt_of_rad l _ (rP _ (mem (A * (1 - e) * (1 - f)) _ (by rw [hzW]; ring)))
    refine ⟨k₂, ?_⟩
    rw [← hf]
    exact ann_smul.2 (mem (-A * (1 - e) * s') _ (by rw [hzW]; linear_combination ((M : D.Z) * A * (1 - e)) * (-hff)))

end LocalAnnihilatorLattice
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels
namespace LocalAnnihilatorLattice
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem val_pow_le {G : Type*} [LinearOrderedCommGroupWithZero G] [MulArchimedean G] {g : G} (h : G)
    (hg : g < 1) : ∃ n : ℕ, h * g ^ n ≤ 1 := by
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨0, by simp⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt₀ hg (Units.mk0 h h0)⁻¹
    refine ⟨n, ?_⟩
    have : h * g ^ n ≤ h * h⁻¹ := mul_le_mul' le_rfl (by simpa using hn.le)
    rwa [mul_inv_cancel₀ h0] at this

theorem val_lt {x : 𝓞 k} (h : x ∈ w.asIdeal) : Valued.v (integersToCompletion w x) < 1 := by
  show Valued.v (algebraMap k (Kw w) (algebraMap (𝓞 k) k x)) < 1
  have := (w.valuation_lt_one_iff_mem (K := k) x).2 h
  rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this

theorem rad_iota {x : D.Z} (hx : D.τ x ∈ w.asIdeal) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) :
    x ∈ (Ann D (l.ι Y)).radical := by
  have hg := val_lt hx
  have : ∀ ij : Fin D.N × Fin D.N, ∃ n : ℕ,
      Valued.v (Y ij.1 ij.2) * Valued.v (integersToCompletion w (D.τ x)) ^ n ≤ 1 := fun ij => val_pow_le _ hg
  choose nn hnn using this
  refine ⟨Finset.univ.sup nn, ?_⟩
  rw [mem_Ann, ← l.ι_lin, l.ι_mem, l.ρ_cen]
  intro i j
  have e : (Y * Matrix.scalar (Fin D.N) (integersToCompletion w (D.τ (x ^ Finset.univ.sup nn)))) i j =
      Y i j * integersToCompletion w (D.τ x) ^ Finset.univ.sup nn := by
    simp [Matrix.scalar_apply, Matrix.mul_diagonal]
  rw [e, map_mul, map_pow]
  refine le_trans (mul_le_mul' le_rfl ?_) (hnn (i, j))
  have hle := Finset.le_sup (f := nn) (Finset.mem_univ (i, j))
  exact pow_le_pow_right_of_le_one' hg.le hle

theorem wt_iota (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) :
    ∃ n : ℕ, (l.b₀ : D.O) ^ n • l.ι Y ∈ D.Λ ∧ l.p ^ n • l.ι Y ∈ D.Λ :=
  wt_of_rad l (rad_iota l (tau_b0 l) Y) (rad_iota l (by simpa using l.p_mem) Y)

theorem ann_congr {y y' : D.V} {x : D.Z} (h : y - y' ∈ D.Λ) (hx : x ∈ Ann D y') : x ∈ Ann D y := by
  have : y = (y - y') + y' := by abel
  rw [this]
  exact ann_add (ann_of_mem _ h) hx

theorem rad_congr {y y' : D.V} {x : D.Z} (h : y - y' ∈ D.Λ) (hx : x ∈ (Ann D y').radical) :
    x ∈ (Ann D y).radical := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, ann_congr h hn⟩

theorem et_iota {y : D.V} {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : l.Et y) (h2 : y + l.ι Y ∈ D.Λ) :
    y ∈ D.Λ := by
  obtain ⟨c, hc, hy⟩ := h
  have hn : ∀ x : D.Z, x ∈ (Ann D (l.ι Y)).radical → x ∈ (Ann D y).radical := fun x hx => by
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    have : y = (y + l.ι Y) + -l.ι Y := by abel
    rw [this]
    exact ann_add (ann_of_mem _ h2) (ann_neg hn)
  apply mem_of_rad
  refine one_rad l hc (Ideal.le_radical hy) ?_ (hn _ (rad_iota l (by simpa using l.p_mem) Y))
  exact Ideal.mul_mem_right _ _ (hn _ (rad_iota l (tau_b0 l) Y))

def NilpotentOnDifferences (D : Dat k) (δ : D.G) (x : D.Z) : Prop := ∀ y : D.V, x ∈ (Ann D (δ • y - y)).radical

theorem tr_of_triv {δ : D.G} (h : l.Triv δ) : NilpotentOnDifferences D δ l.b ∧ NilpotentOnDifferences D δ (l.p : D.Z) := by
  constructor
  all_goals
    intro y
    obtain ⟨n, h1, h2⟩ := h y
  · exact ⟨n, pow_mem_Ann.2 h1⟩
  · exact ⟨n, (prime_pow_mem_annihilator_iff l).2 h2⟩

theorem triv_of_tr {δ : D.G} (h : NilpotentOnDifferences D δ l.b) (h' : NilpotentOnDifferences D δ (l.p : D.Z)) : l.Triv δ := fun y => by
  obtain ⟨n, h1, h2⟩ := rad_pow (h y) (h' y)
  exact ⟨n, pow_mem_Ann.1 h1, (prime_pow_mem_annihilator_iff l).1 h2⟩

theorem rad_neg {y : D.V} {x : D.Z} (h : x ∈ (Ann D y).radical) : x ∈ (Ann D (-y)).radical := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, ann_neg hn⟩

theorem tr_mul {δ δ' : D.G} {x : D.Z} (h : NilpotentOnDifferences D δ x) (h' : NilpotentOnDifferences D δ' x) : NilpotentOnDifferences D (δ * δ') x := fun y => by
  have : (δ * δ') • y - y = (δ • δ' • y - δ' • y) + (δ' • y - y) := by rw [mul_smul]; abel
  rw [this]
  exact rad_add (h _) (h' _)

theorem tr_inv {δ : D.G} {x : D.Z} (h : NilpotentOnDifferences D δ x) : NilpotentOnDifferences D δ⁻¹ x := fun y => by
  have : δ⁻¹ • y - y = -(δ • δ⁻¹ • y - δ⁻¹ • y) := by rw [smul_inv_smul]; abel
  rw [this]
  exact rad_neg (h _)

theorem G_z (δ : D.G) (x : D.Z) (y : D.V) : δ • (x : D.O) • y = (x : D.O) • δ • y := D.G_lin _ _ _

theorem tr_act {δ : D.G} {x : D.Z} (h : NilpotentOnDifferences D δ x) {u : D.V} (hu : x ∈ (Ann D u).radical) :
    x ∈ (Ann D (δ • u)).radical := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ := h (((x ^ n : D.Z) : D.O) • u)
  refine ⟨m + n, ?_⟩
  rw [pow_add, mem_Ann, Subring.coe_mul, mul_smul, ← G_z]
  have h2 := D.Λ.add_mem hm (D.Λ.smul_mem ((x ^ m : D.Z) : D.O) hn)
  rwa [smul_sub, sub_add_cancel] at h2

theorem conj {δ a : D.G} (hT : l.Triv δ) (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) {y : D.V} (hE : l.Et y)
    (h : a • y - y ∈ D.Λ) (hg : ∀ z, (δ⁻¹ * a * δ) • z ∈ D.Λ ↔ z ∈ D.Λ) : (δ⁻¹ * a * δ) • y - y ∈ D.Λ := by
  obtain ⟨c, hc, hy⟩ := hE
  obtain ⟨tb, tp⟩ := tr_of_triv l hT
  have key : ∀ x, NilpotentOnDifferences D δ x → x ∈ (Ann D ((δ⁻¹ * a * δ) • y - y)).radical := fun x hx => by
    have e : (δ⁻¹ * a * δ) • y - y = δ⁻¹ • (a • δ • y - δ • y) := by simp [mul_smul, smul_sub]
    rw [e]
    apply tr_act (tr_inv hx)
    obtain ⟨n, hn⟩ := hx y
    refine ⟨n, ?_⟩
    have e2 : a • δ • y - δ • y = (a • (δ • y - y) - (δ • y - y)) + (a • y - y) := by rw [smul_sub]; abel
    rw [e2]
    refine ann_add ?_ (ann_of_mem _ h)
    rw [mem_Ann, smul_sub, ← G_z]
    exact D.Λ.sub_mem ((ha _).2 hn) hn
  apply mem_of_rad
  refine one_rad l hc ?_ (key _ tb) (key _ tp)
  apply Ideal.le_radical
  rw [mem_Ann, smul_sub, ← G_z]
  exact D.Λ.sub_mem ((hg _).2 hy) hy

theorem clause8 {δ : D.G} {m : ℕ} (hT : l.Triv δ) (hm : ∀ y ∈ D.Λ, m • δ • y ∈ D.Λ) {y : D.V} (hE : l.Et y) :
    m • δ • y - m • y ∈ D.Λ := by
  obtain ⟨c, hc, hy⟩ := hE
  obtain ⟨tb, tp⟩ := tr_of_triv l hT
  have key : ∀ x, NilpotentOnDifferences D δ x → x ∈ (Ann D (m • δ • y - m • y)).radical := fun x hx => by
    obtain ⟨n, hn⟩ := hx y
    refine ⟨n, ?_⟩
    rw [← smul_sub, mem_Ann, smul_comm]
    exact D.Λ.toAddSubgroup.nsmul_mem hn m
  apply mem_of_rad
  refine one_rad l hc ?_ (key _ tb) (key _ tp)
  apply Ideal.le_radical
  rw [mem_Ann, smul_sub, smul_comm (c : D.O) m, smul_comm (c : D.O) m, ← G_z]
  exact D.Λ.sub_mem (hm _ hy) (D.Λ.toAddSubgroup.nsmul_mem hy m)

end LocalAnnihilatorLattice
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels
namespace LocalAnnihilatorLattice
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem isIntegralMatrix_mul_square {A B : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hA : IsIntegralMatrix₅ A) (hB : IsIntegralMatrix₅ B) : IsIntegralMatrix₅ (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [map_mul]
  exact mul_le_one' (hA i t) (hB t j)

theorem mem_radical_annihilator_smul {δ : D.G} (hT : l.Triv δ) (hI : IsIntegralMatrix₅ (l.cw δ)) {y : D.V} (hy : y ∈ D.Λ) :
    l.π' ∈ (Ann D (δ • y)).radical ∧ (l.p : D.Z) ∈ (Ann D (δ • y)).radical := by
  obtain ⟨tb, tp⟩ := tr_of_triv l hT
  obtain ⟨n₀, hn₀, hG⟩ := D.G_commensurable δ
  obtain ⟨j, M₀, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₀.ne' l.p l.prime.ne_one
  have rz : ∀ {u : D.V} (x : D.Z), u ∈ D.Λ → NilpotentOnDifferences D δ x → x ∈ (Ann D (δ • u)).radical := fun {u} x hu hx =>
    rad_congr (y' := δ • u - u) (by simpa using hu) (hx u)
  have rb := rz _ hy tb
  have rp := rz _ hy tp
  have hp0 : l.p ^ j ≠ 0 := pow_ne_zero _ l.prime.ne_zero
  obtain ⟨k₁, hk, s, hs⟩ := fin_idem l.π hp0
  obtain ⟨k₂, hk', s', hs'⟩ := fin_idem l.b₀ hp0
  obtain ⟨e, he⟩ : ∃ e, e = l.π ^ k₁ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = l.b₀ ^ k₂ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (l.p : D.Z) ^ j := ⟨_, rfl⟩
  have hee : e * e - e = P * s := by
    rw [he, hP, ← pow_add, ← two_mul, hs]; push_cast; rfl
  have hff : f * f - f = P * s' := by
    rw [hf, hP, ← pow_add, ← two_mul, hs']; push_cast; rfl
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - e) * (1 - f) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : D.V, l.p ^ j • v = y := by
    refine ⟨((l.p ^ j : ℕ) : ℚ)⁻¹ • y, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast hp0)]
  have hvP : P ∈ Ann D v := by rw [hP]; exact (prime_pow_mem_annihilator_iff l).2 (hv ▸ hy)
  have r1 : l.b₀ ∈ (Ann D ((E : D.O) • v)).radical := by
    refine ⟨k₂, ann_smul.2 ?_⟩
    have : l.b₀ ^ k₂ * E = (-s' * (1 - e)) * P := by
      rw [← hf, hE]; linear_combination (-(1 - e)) * hff
    rw [this]; exact Ideal.mul_mem_left _ _ hvP
  have r2 : (l.p : D.Z) ∈ (Ann D ((E : D.O) • v)).radical := by
    refine ⟨j, ann_smul.2 ?_⟩
    rw [← hP]; exact Ideal.mul_mem_right _ _ hvP
  obtain ⟨Y₁, hY⟩ := l.ι_range _ (wt_of_rad l r1 r2)
  have hEy : (E : D.O) • y = l.p ^ j • (E : D.O) • v := by rw [← hv, smul_comm]
  have hpY : l.ι (l.p ^ j • Y₁) ∈ D.Λ := by
    have h1 : l.ι (l.p ^ j • Y₁) = (E : D.O) • y - l.p ^ j • ((E : D.O) • v - l.ι Y₁) := by
      rw [map_nsmul, hEy, smul_sub]; abel
    rw [h1]
    exact D.Λ.sub_mem (D.Λ.smul_mem _ hy) (D.Λ.toAddSubgroup.nsmul_mem hY _)
  have h3 : δ • l.ι (l.p ^ j • Y₁) ∈ D.Λ := by
    rw [l.smul_embedding_eq_localMatrix_mul, l.ι_mem]
    exact isIntegralMatrix_mul_square hI ((l.ι_mem _).1 hpY)
  have h4 : l.p ^ j • δ • ((E : D.O) • v - l.ι Y₁) ∈ D.Λ := by
    obtain ⟨lam, hlam⟩ : ∃ u, u = (E : D.O) • v - l.ι Y₁ := ⟨_, rfl⟩
    rw [← hlam]
    rw [← hlam] at hY
    obtain ⟨m, hm⟩ := rz _ hY tp
    obtain ⟨u, t, hut⟩ := nat_cop l m hM
    have h5 : (l.p : D.Z) ^ j * (M₀ : D.Z) ∈ Ann D (δ • lam) := by
      have := ann_nat.2 (hG lam hY)
      push_cast at this
      exact this
    refine (prime_pow_mem_annihilator_iff l).1 ?_
    have e1 : (l.p : D.Z) ^ j = u * ((l.p : D.Z) ^ j * (M₀ : D.Z)) + ((l.p : D.Z) ^ j * t) * (l.p : D.Z) ^ m := by
      linear_combination (-(l.p : D.Z) ^ j) * hut
    rw [e1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h5) (Ideal.mul_mem_left _ _ hm)
  have h5 : E ∈ Ann D (δ • y) := by
    rw [mem_Ann, ← G_z, hEy]
    have e1 : δ • l.p ^ j • (E : D.O) • v = δ • l.ι (l.p ^ j • Y₁) + l.p ^ j • δ • ((E : D.O) • v - l.ι Y₁) := by
      simp only [map_nsmul, smul_sub, smul_comm δ (l.p ^ j)]
      abel
    rw [e1]
    exact D.Λ.add_mem h3 h4
  refine ⟨?_, rp⟩
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k₁ = k₀ + 1 := ⟨k₁ - 1, by omega⟩
  obtain ⟨k₀', rfl⟩ : ∃ k₀, k₂ = k₀ + 1 := ⟨k₂ - 1, by omega⟩
  obtain ⟨t, ht⟩ := pi_mul_dvd l
  have e1 : l.π' = l.π' * E + (l.b₀ ^ k₀' * (1 - e)) * l.b + (l.π ^ k₀ * t) * (l.p : D.Z) := by
    rw [hE, hf, he]; simp only [Loc.b]
    linear_combination (l.π ^ k₀) * ht
  rw [e1]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.le_radical h5))
    (Ideal.mul_mem_left _ _ rb)) (Ideal.mul_mem_left _ _ rp)

theorem exists_bezout_three_pow (n : ℕ) : ∃ a c d : D.Z, a * l.π' ^ n + l.π ^ n * c + d * (l.p : D.Z) ^ n = 1 := by
  obtain ⟨I, hI⟩ : ∃ I, I = Ideal.span {l.π' ^ n, l.π ^ n, (l.p : D.Z) ^ n} := ⟨_, rfl⟩
  have m1 : l.π' ∈ I.radical := ⟨n, by rw [hI]; exact Ideal.subset_span (by simp)⟩
  have m2 : l.π ∈ I.radical := ⟨n, by rw [hI]; exact Ideal.subset_span (by simp)⟩
  have m3 : (l.p : D.Z) ∈ I.radical := ⟨n, by rw [hI]; exact Ideal.subset_span (by simp)⟩
  obtain ⟨u, v, huv⟩ := pi_cop l
  have h1 : (1 : D.Z) ∈ I.radical := by
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.add_mem _ m2 m1)) (Ideal.mul_mem_right _ _ m3)
  have h2 : (1 : D.Z) ∈ I := by
    have := (Ideal.radical_eq_top (I := I)).1 ((Ideal.eq_top_iff_one _).2 h1)
    rw [this]; trivial
  rw [hI, Ideal.mem_span_insert] at h2
  obtain ⟨a, z, hz, h3⟩ := h2
  obtain ⟨c, d, h4⟩ := Ideal.mem_span_pair.1 hz
  exact ⟨a, c, d, by rw [h3, ← h4]; ring⟩

theorem half {δ : D.G} (hS : D.Sim δ 1) (hT : l.Triv δ) (hI : IsIntegralMatrix₅ (l.cw δ)) (hI' : IsIntegralMatrix₅ (l.cw δ⁻¹))
    {y : D.V} (hy : y ∈ D.Λ) : δ • y ∈ D.Λ := by
  obtain ⟨u, hu⟩ := hS
  rw [D.perf]
  intro y' hy'
  have hT' : l.Triv δ⁻¹ := by
    obtain ⟨a, b⟩ := tr_of_triv l hT
    exact triv_of_tr l (tr_inv a) (tr_inv b)
  obtain ⟨a1, a2⟩ := mem_radical_annihilator_smul l hT hI hy
  obtain ⟨b1, b2⟩ := mem_radical_annihilator_smul l hT' hI' hy'
  have c1 : l.π' ∈ (Ann D (δ • y) ⊓ Ann D (δ⁻¹ • y')).radical := by
    rw [Ideal.radical_inf]; exact ⟨a1, b1⟩
  have c2 : (l.p : D.Z) ∈ (Ann D (δ • y) ⊓ Ann D (δ⁻¹ • y')).radical := by
    rw [Ideal.radical_inf]; exact ⟨a2, b2⟩
  obtain ⟨n, h1, h2⟩ := rad_pow c1 c2
  obtain ⟨a, c, d, hacd⟩ := exists_bezout_three_pow l n
  obtain ⟨β, hβ⟩ : ∃ β, β = l.π ^ n * c := ⟨_, rfl⟩
  have hα : 1 - β ∈ Ann D (δ • y) := by
    have : 1 - β = a * l.π' ^ n + d * (l.p : D.Z) ^ n := by rw [hβ]; linear_combination -hacd
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1.1) (Ideal.mul_mem_left _ _ h2.1)
  have hs : star (β : D.O) • δ⁻¹ • y' ∈ D.Λ := by
    have e : star (β : D.O) = star (c : D.O) * ((l.π' ^ n : D.Z) : D.O) := by
      rw [hβ, Subring.coe_mul, star_mul, coe_pow', star_pow, star_pi, coe_pow']
    rw [e, mul_smul]
    exact D.Λ.smul_mem _ h1.2
  have s1 : δ • y = ((1 - β : D.Z) : D.O) • δ • y + (β : D.O) • δ • y := by
    rw [← add_smul]; simp
  have z1 : D.ψ (((1 - β : D.Z) : D.O) • δ • y) y' = 0 := (D.perf _).1 hα y' hy'
  have y'eq : star (β : D.O) • y' = δ • star (β : D.O) • δ⁻¹ • y' := by
    rw [D.G_lin, smul_inv_smul]
  have z2 : D.ψ ((β : D.O) • δ • y) y' = 0 := by
    rw [D.ψ_adj, y'eq, hu, one_smul, (D.perf y).1 hy _ hs, map_zero]
  rw [s1, map_add, AddMonoidHom.add_apply, z1, z2, add_zero]

theorem clause5 {δ : D.G} (hS : D.Sim δ 1) (hT : l.Triv δ) (hI : IsIntegralMatrix₅ (l.cw δ)) (hI' : IsIntegralMatrix₅ (l.cw δ⁻¹))
    (y : D.V) : δ • y ∈ D.Λ ↔ y ∈ D.Λ := by
  refine ⟨fun h => ?_, half l hS hT hI hI'⟩
  have hT' : l.Triv δ⁻¹ := by
    obtain ⟨a, b⟩ := tr_of_triv l hT
    exact triv_of_tr l (tr_inv a) (tr_inv b)
  have hS' : D.Sim δ⁻¹ 1 := by
    obtain ⟨u, hu⟩ := hS
    refine ⟨u.symm, fun s t => ?_⟩
    have := hu (δ⁻¹ • s) (δ⁻¹ • t)
    rw [smul_inv_smul, smul_inv_smul, one_smul] at this
    rw [one_smul, this, AddEquiv.symm_apply_apply]
  have := half l hS' hT' hI' (by rwa [inv_inv]) h
  rwa [inv_smul_smul] at this

end LocalAnnihilatorLattice

open LocalAnnihilatorLattice in
theorem locAlg_holds : LocAlg := by
  intro k _ _ D w l
  refine ⟨fun y => ⟨fun h => ?_, ?_⟩, fun y Y h1 h2 => et_iota l h1 h2, fun y => ?_,
    fun y n h1 h2 h3 => mem_lattice_of_vis_of_pow_smul_mem l h1 h2 h3, fun δ hS hT hI hI' y => clause5 l hS hT hI hI' y,
    fun δ δ' h h' => ?_, fun δ a hT ha y hE h hg => conj l hT ha hE h hg,
    fun δ m hT hm y hE => clause8 l hT hm hE,
    _, _, pi_mul l, pi_add l, n_ne l, dvd_n l, not_dvd_m l, star_pi l⟩
  · obtain ⟨E, U, W, hy, hE, ⟨n, u1, u2⟩, hW⟩ := tri l y
    have hU : l.HasTrivialConjugateComponent U := by
      have : U = y + -E + -W := by rw [hy]; abel
      rw [this]
      exact visible_add l (visible_add l h (visible_neg l (visible_of_etale l hE))) (visible_neg l (vis_of_pow_smul_mem l hW))
    have hU' := mem_lattice_of_vis_of_pow_smul_mem l hU u1 u2
    obtain ⟨Y, hY⟩ := l.ι_range W hW
    refine ⟨E, Y, hE, ?_⟩
    have : y - E - l.ι Y = U + (W - l.ι Y) := by rw [hy]; abel
    rw [this]
    exact D.Λ.add_mem hU' hY
  · rintro ⟨y', Y, hE, h⟩
    have : y = (y - y' - l.ι Y) + y' + l.ι Y := by abel
    rw [this]
    exact visible_add l (visible_add l (visible_of_mem_lattice l h) (visible_of_etale l hE)) (vis_of_pow_smul_mem l (wt_iota l Y))
  · obtain ⟨E, U, W, hy, hE, hU, hW⟩ := tri l y
    refine ⟨E + W, U, visible_add l (visible_of_etale l hE) (vis_of_pow_smul_mem l hW), hU, ?_⟩
    rw [hy]; abel
  · obtain ⟨a, b⟩ := tr_of_triv l h
    obtain ⟨a', b'⟩ := tr_of_triv l h'
    exact ⟨triv_of_tr l (tr_mul a a') (tr_mul b b'), triv_of_tr l (tr_inv a) (tr_inv b)⟩

end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels
namespace FiniteSubgroupOrder

theorem prime_dvd_of_killed {G : Type*} [AddCommGroup G] [Finite G] (u ℓ : ℕ) (hℓ : ℓ.Prime)
    (hk : ∀ x : G, u • x = 0) (hd : ℓ ∣ Nat.card G) : ℓ ∣ u := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ hd
  rw [← hx]
  exact addOrderOf_dvd_of_nsmul_eq_zero (hk x)

theorem padic_quot {G F : Type*} [AddCommGroup G] [Finite G] [AddCommGroup F] (p : ℕ) (hp : p.Prime)
    (f : G →+ F) (hs : Function.Surjective f) (hker : ∀ x, f x = 0 → ∃ y, x = p • y)
    (hpf : ∀ y, f (p • y) = 0) (hpp : ∀ y : G, ∃ y', p • y = (p * p) • y') :
    padicValNat p (Nat.card G) = padicValNat p (Nat.card F) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite F := Finite.of_surjective f hs
  have hcard : Nat.card f.ker * Nat.card F = Nat.card G := by
    have h1 := f.ker.card_mul_index
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs] at h1
    rwa [Nat.card_congr AddSubgroup.topEquiv.toEquiv] at h1
  have hmul : Function.Injective (fun x : f.ker => p • x) := by
    apply Finite.injective_iff_surjective.2
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hker x hx
    obtain ⟨y', hy'⟩ := hpp y
    refine ⟨⟨p • y', hpf y'⟩, Subtype.ext ?_⟩
    show p • p • y' = p • y
    rw [hy', mul_smul]
  have hnd : ¬ p ∣ Nat.card f.ker := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
    have h0 : p • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have hx0 : x = 0 := hmul (by simpa using h0)
    rw [hx0, addOrderOf_zero] at hx
    exact hp.one_lt.ne hx
  have hGpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hK : Nat.card f.ker ≠ 0 := Nat.card_pos.ne'
  have hF : Nat.card F ≠ 0 := Nat.card_pos.ne'
  rw [← hcard, padicValNat.mul hK hF, padicValNat.eq_zero_of_not_dvd hnd, zero_add]

theorem card_quot_span {S : Type} [CommRing S] [IsDomain S] [Module.Free ℤ S] [Module.Finite ℤ S] (z : S)
    (hz : z ≠ 0) : Nat.card (S ⧸ Ideal.span {z}) = (Algebra.norm ℤ z).natAbs := by
  let N : Submodule ℤ S := (Ideal.span {z}).restrictScalars ℤ
  have hmem : ∀ x, z * x ∈ N := fun x => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)
  let e : S ≃+ N := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun x => (⟨z * x, hmem x⟩ : N)) fun a b => Subtype.ext (mul_add z a b))
    ⟨fun a b h => mul_left_cancel₀ hz (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      exact ⟨c, Subtype.ext (mul_comm z c)⟩⟩
  have h := Submodule.natAbs_det_equiv N e
  have h2 : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : S →+ N) = Algebra.lmul ℤ S z := by
    ext x; rfl
  rw [h2] at h
  rw [Algebra.norm_apply]
  exact h.symm

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

instance cfin : Module.Finite ℤ D.Z :=
  Module.Finite.of_injective ((Subring.center D.O).subtype.toAddMonoidHom.toIntLinearMap) Subtype.val_injective

instance cfree : Module.Free ℤ D.Z := by
  haveI : Module.IsTorsionFree ℤ D.Z :=
    Function.Injective.moduleIsTorsionFree (fun z : D.Z => (z : D.O)) Subtype.val_injective (fun r x => by simp)
  exact Module.free_of_finite_type_torsion_free'

theorem b₀_mem : D.τ l.b₀ ∈ w.asIdeal := by
  have := (l.τ_pow 1 l.b₀).2 ⟨1, 0, by simp⟩
  simpa using this

theorem b₀_not : D.τ l.b₀ ∉ w.asIdeal ^ 2 := by
  intro h
  have h1 := l.b₀_val
  have h2 : Valued.v (integersToCompletion w (D.τ l.b₀)) = w.intValuation (D.τ l.b₀) := by
    have e := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := k) w (algebraMap (𝓞 k) k (D.τ l.b₀))
    rw [HeightOneSpectrum.valuation_of_algebraMap] at e
    exact e
  have h3 := (w.intValuation_le_pow_iff_mem _ 2).2 h
  rw [← h2, h1] at h3
  have := WithZero.exp_le_exp.1 h3
  norm_num at this

theorem key : ∃ y y' : D.Z, (l.p : D.Z) = l.b₀ * y + (l.p : D.Z) ^ 2 * y' := by
  have hp : D.τ (l.p : D.Z) ∈ w.asIdeal := by rw [map_natCast]; exact l.p_mem
  obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ w.ne_bot (i := 1) (D.τ l.b₀) (D.τ (l.p : D.Z))
    (by simpa using b₀_mem l) (by simpa using b₀_not l) (by simpa using hp)
  obtain ⟨y, hy⟩ := l.τ_surj 1 d
  have h2 : D.τ ((l.p : D.Z) - l.b₀ * y) ∈ w.asIdeal ^ 2 := by
    have e1 : D.τ ((l.p : D.Z) - l.b₀ * y) = e - D.τ l.b₀ * (D.τ y - d) := by
      rw [map_sub, map_mul, ← hde]; ring
    rw [e1]
    refine Ideal.sub_mem _ he ?_
    rw [sq]
    exact Ideal.mul_mem_mul (b₀_mem l) (by simpa using hy)
  obtain ⟨z₁, z₂, hz⟩ := (l.τ_pow 2 _).1 h2
  refine ⟨y + l.b₀ * z₁, z₂, ?_⟩
  linear_combination hz

theorem pow_aux (j : ℕ) : ∃ Y Y' : D.Z, (l.p : D.Z) ^ j = l.b₀ ^ j * Y + (l.p : D.Z) ^ (j + 1) * Y' := by
  obtain ⟨y, y', hy⟩ := key l
  have h1 : (l.p : D.Z) * (1 - l.p * y') = l.b₀ * y := by linear_combination hy
  have h2 : ∀ j : ℕ, ∃ s : D.Z, (1 - (l.p : D.Z) * y') ^ j = 1 - l.p * s := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s + y' - l.p * s * y', by rw [pow_succ, hs]; ring⟩
  obtain ⟨s, hs⟩ := h2 j
  refine ⟨y ^ j, s, ?_⟩
  have h3 : (l.p : D.Z) ^ j * (1 - l.p * y') ^ j = l.b₀ ^ j * y ^ j := by
    rw [← mul_pow, ← mul_pow, h1]
  rw [hs] at h3
  linear_combination h3

theorem pow_le (j r : ℕ) (h : j ≤ r) :
    ∃ Y Y' : D.Z, (l.p : D.Z) ^ j = l.b₀ ^ j * Y + (l.p : D.Z) ^ r * Y' := by
  induction r, h using Nat.le_induction with
  | base => exact ⟨0, 1, by simp⟩
  | succ r hr ih =>
    obtain ⟨Y, Y', e⟩ := ih
    obtain ⟨Y₂, Y₂', e₂⟩ := pow_aux l r
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
    refine ⟨Y + l.b₀ ^ t * Y₂ * Y', Y₂' * Y', ?_⟩
    rw [e]
    nth_rewrite 1 [e₂]
    ring

instance instFiniteQuotientRingOfIntegersIdealAsIdeal : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot

theorem residueCard_pos₅ : 0 < qw w := Nat.card_pos

theorem exists_residueCard_eq_prime_pow₃ : ∃ f, qw w = l.p ^ f := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (residueCard_pos₅ (w := w)).ne' fun {ℓ} hℓ hd => ?_⟩
  have := prime_dvd_of_killed (G := 𝓞 k ⧸ w.asIdeal) l.p ℓ hℓ (fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ l.p_mem) hd
  exact (Nat.prime_dvd_prime_iff_eq hℓ l.prime).1 this

theorem b₀_ne : l.b₀ ≠ 0 := by
  intro h
  have := b₀_not l
  rw [h, map_zero] at this
  exact this (Ideal.zero_mem _)

theorem norm_b₀ : padicValNat l.p (Algebra.norm ℤ l.b₀).natAbs = padicValNat l.p (qw w) := by
  have hc := card_quot_span l.b₀ (b₀_ne l)
  have hne : (Algebra.norm ℤ l.b₀).natAbs ≠ 0 := by
    intro h0
    exact (Algebra.norm_ne_zero_iff.2 (b₀_ne l)) (Int.natAbs_eq_zero.1 h0)
  haveI : Finite (D.Z ⧸ Ideal.span {l.b₀}) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hne)
  obtain ⟨y, y', hy⟩ := key l
  have hker : Ideal.span {l.b₀} ≤ RingHom.ker ((Ideal.Quotient.mk w.asIdeal).comp D.τ) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (b₀_mem l)
  let f : (D.Z ⧸ Ideal.span {l.b₀}) →+* (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.lift _ _ fun a ha => hker ha
  have hf : ∀ z, f (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (D.τ z) := fun z => rfl
  rw [← hc]
  refine padic_quot l.p l.prime f.toAddMonoidHom ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, hz⟩ := l.τ_surj 1 a
    refine ⟨Ideal.Quotient.mk _ z, ?_⟩
    show f (Ideal.Quotient.mk _ z) = _
    rw [hf, Ideal.Quotient.eq]
    simpa using hz
  · intro x hx
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : D.τ z ∈ w.asIdeal ^ 1 := by
      rw [pow_one]; exact Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨z₁, z₂, hz⟩ := (l.τ_pow 1 z).1 h1
    refine ⟨Ideal.Quotient.mk _ z₂, ?_⟩
    have hb : Ideal.Quotient.mk (Ideal.span {l.b₀}) l.b₀ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [hz, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, map_add, map_mul, pow_one, hb,
      zero_mul, zero_add, pow_one, map_mul]
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    show f (l.p • Ideal.Quotient.mk _ z) = 0
    rw [map_nsmul, hf, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ l.p_mem
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Ideal.Quotient.mk _ (y' * z), ?_⟩
    have hb : Ideal.Quotient.mk (Ideal.span {l.b₀}) l.b₀ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have e1 : Ideal.Quotient.mk (Ideal.span {l.b₀}) (l.p : D.Z) =
        Ideal.Quotient.mk _ ((l.p : D.Z) ^ 2 * y') := by
      conv_lhs => rw [hy]
      rw [map_add, map_mul, hb, zero_mul, zero_add]
    rw [nsmul_eq_mul, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_natCast (Ideal.Quotient.mk _),
      ← map_mul, ← map_mul, map_mul, e1, ← map_mul]
    congr 1
    push_cast
    ring

end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IgusaPoints
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem act_nsmul (δ : D.G) (m : ℕ) (y : D.V) : δ • m • y = m • δ • y := smul_comm _ _ _
theorem order_smul_group_smul_comm (δ : D.G) (b : D.O) (y : D.V) : b • δ • y = δ • b • y := (D.G_lin δ b y).symm

theorem visible_mem {y : D.V} (h : y ∈ D.Λ) : l.HasTrivialConjugateComponent y :=
  ⟨1, 0, fun h' => l.prime.one_lt.ne' (Nat.dvd_one.1 h'), by simpa using h⟩

theorem visible_add {y y' : D.V} (h : l.HasTrivialConjugateComponent y) (h' : l.HasTrivialConjugateComponent y') : l.HasTrivialConjugateComponent (y + y') := by
  obtain ⟨m, n, hm, e⟩ := h
  obtain ⟨m', n', hm', e'⟩ := h'
  refine ⟨m * m', n + n', fun hd => (l.prime.dvd_mul.1 hd).elim hm hm', ?_⟩
  have a1 : ((l.π : D.O) ^ (n + n')) • (m * m') • y = ((l.π : D.O) ^ n' * 1) • m' • (l.π : D.O) ^ n • m • y := by
    rw [mul_one, add_comm n n', pow_add, mul_smul, mul_comm m m', mul_smul m' m y, smul_comm ((l.π : D.O) ^ n) m']
  have a2 : ((l.π : D.O) ^ (n + n')) • (m * m') • y' = ((l.π : D.O) ^ n * 1) • m • (l.π : D.O) ^ n' • m' • y' := by
    rw [mul_one, pow_add, mul_smul, mul_smul m m' y', smul_comm ((l.π : D.O) ^ n') m]
  rw [smul_add, smul_add, a1, a2]
  exact D.Λ.add_mem (D.Λ.smul_mem _ (nsmul_mem e _)) (D.Λ.smul_mem _ (nsmul_mem e' _))

theorem visible_neg {y : D.V} (h : l.HasTrivialConjugateComponent y) : l.HasTrivialConjugateComponent (-y) := by
  obtain ⟨m, n, hm, e⟩ := h
  exact ⟨m, n, hm, by rw [smul_neg, smul_neg]; exact D.Λ.neg_mem e⟩

theorem visible_nsmul_smul (δ : D.G) (m : ℕ) (hm : ∀ y ∈ D.Λ, m • δ • y ∈ D.Λ) {y : D.V} (h : l.HasTrivialConjugateComponent y) :
    l.HasTrivialConjugateComponent (m • δ • y) := by
  obtain ⟨m₀, n, h₀, e⟩ := h
  refine ⟨m₀, n, h₀, ?_⟩
  have : ((l.π : D.O) ^ n) • m₀ • m • δ • y = m • δ • ((l.π : D.O) ^ n) • m₀ • y := by
    rw [← order_smul_group_smul_comm, smul_comm m₀ m, smul_comm ((l.π : D.O) ^ n) m, act_nsmul]
  rw [this]; exact hm _ e

theorem et_zero : l.Et 0 := ⟨1, ⟨by
    rw [map_one]; exact fun h => (w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)), 1, 0, 0, by simp⟩, by simp⟩

theorem et_nsmul (m : ℕ) {y : D.V} (h : l.Et y) : l.Et (m • y) := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c, hc, by rw [smul_comm]; exact nsmul_mem e _⟩

theorem exists_visible_sub_nsmul_inv_smul_mem (la : LocAlg) (δ : D.G) (m : ℕ) (h0 : 0 < m) (hm : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ)
    {z : D.V} (hz : l.HasTrivialConjugateComponent z) : ∃ y, l.HasTrivialConjugateComponent y ∧ z - m • δ⁻¹ • y ∈ D.Λ := by
  obtain ⟨-, -, c3, c4, -⟩ := la k D w l
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
  obtain ⟨y, t, hy, ⟨n, t1, t2⟩, e⟩ := c3 ((m : ℚ)⁻¹ • δ • z)
  have e1 : m • δ⁻¹ • ((m : ℚ)⁻¹ • δ • z) = z := by
    rw [← act_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hq, one_smul, inv_smul_smul]
  have e2 : z - m • δ⁻¹ • y = m • δ⁻¹ • t := by
    conv_lhs => rw [← e1, e, smul_add, smul_add]
    abel
  refine ⟨y, hy, ?_⟩
  rw [e2]
  refine c4 _ n ?_ ?_ ?_
  · rw [← e2, sub_eq_add_neg]; exact visible_add l hz (visible_neg l (visible_nsmul_smul l _ m hm hy))
  · have : ((l.π' : D.O) ^ n) • m • δ⁻¹ • t = m • δ⁻¹ • ((l.π' : D.O) ^ n) • t := by
      rw [← order_smul_group_smul_comm, smul_comm ((l.π' : D.O) ^ n) m]
    rw [this]; exact hm _ t1
  · rw [smul_comm (l.p ^ n) m, ← act_nsmul]; exact hm _ t2

variable [NeZero D.N]

theorem col_add (y y' : Fin D.N → Kw w) : l.col (y + y') = l.col y + l.col y' := by
  rw [Loc.col, Loc.col, Loc.col, ← map_add]; congr 1; ext i j; by_cases h : j = 0 <;> simp [h]

def columnAddMonoidHom : (Fin D.N → Kw w) →+ D.V := AddMonoidHom.mk' l.col (col_add l)

theorem col_nsmul (m : ℕ) (y : Fin D.N → Kw w) : l.col ((m : Kw w) • y) = m • l.col y := by
  have := map_nsmul (columnAddMonoidHom l) m y
  rw [← Nat.cast_smul_eq_nsmul (Kw w)] at this
  exact this

theorem col_act (δ : D.G) (y : Fin D.N → Kw w) : δ • l.col y = l.col (l.cw δ *ᵥ y) := by
  rw [Loc.col, Loc.col, l.smul_embedding_eq_localMatrix_mul]; congr 1; ext i j
  by_cases h : j = 0 <;> simp [h, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem cast_ne (m : ℕ) (h : 0 < m) : (m : Kw w) ≠ 0 := by
  have : algebraMap k (Kw w) (m : k) = (m : Kw w) := map_natCast _ _
  rw [← this]
  exact (map_ne_zero _).2 (by exact_mod_cast h.ne')

omit [NeZero D.N] in
theorem localComponent_mul_inv₃ (δ : D.G) : l.cw δ * l.cw δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
omit [NeZero D.N] in
theorem localComponent_inv_mul₃ (δ : D.G) : l.cw δ⁻¹ * l.cw δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem W_iff {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (sp : D.V →+ A) (sp' : D.V →+ A') (φ : A →+ A')
    (ψ : A' →+ A) (δ : D.G) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hφ : ∀ y, φ (sp (δ • y)) = sp' (m • y))
    (hψ : ∀ a, ψ (φ a) = n • a) (y : Fin D.N → Kw w) :
    (∀ c : Kw w, sp' (l.col (c • y)) = 0) ↔ ∀ c : Kw w, sp (l.col (c • l.cw δ *ᵥ y)) = 0 := by
  have hA : ∀ c : Kw w, l.col (c • l.cw δ *ᵥ y) = δ • l.col (c • y) := fun c => by
    rw [col_act, Matrix.mulVec_smul]
  have hdiv : ∀ (r : ℕ), 0 < r → ∀ c : Kw w, l.col (c • y) = r • l.col (((r : Kw w)⁻¹ * c) • y) := fun r hr c => by
    rw [← col_nsmul, smul_smul, ← mul_assoc, mul_inv_cancel₀ (cast_ne r hr), one_mul]
  constructor
  · intro h c
    rw [hA, hdiv n hn c, act_nsmul, map_nsmul, ← hψ, hφ, ← col_nsmul, smul_smul, h, map_zero]
  · intro h c
    rw [hdiv m hm c, ← hφ, ← hA, h, map_zero]

theorem mem_span_iff (y : Fin D.N → Kw w) :
    y ∈ Submodule.span (Kw w) {(Pi.single 0 1 : Fin D.N → Kw w)} ↔ ∀ i, i ≠ 0 → y i = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ i hi; simp [hi]
  · intro h; refine ⟨y 0, ?_⟩; ext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, h i hi]

def Tri (A : Matrix (Fin D.N) (Fin D.N) (Kw w)) : Prop := ∀ i, i ≠ 0 → ∀ j, A i j = if i = j then 1 else 0

theorem tri_vec {A : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : Tri A) (y : Fin D.N → Kw w) {i : Fin D.N} (hi : i ≠ 0) :
    (A *ᵥ y) i = y i := by
  simp [Matrix.mulVec, dotProduct, h i hi]

theorem tri_inv {A B : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : Tri A) (e : A * B = 1) (y : Fin D.N → Kw w)
    {i : Fin D.N} (hi : i ≠ 0) : (B *ᵥ y) i = y i := by
  rw [← tri_vec h (B *ᵥ y) hi, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem tri_det {A : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : Tri A) (h0 : ∀ i, i ≠ 0 → A i 0 = 0) : A.det = A 0 0 := by
  have : A.transpose = (1 : Matrix (Fin D.N) (Fin D.N) (Kw w)).updateCol 0 (A 0) := by
    ext i j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, h j hj, Matrix.one_apply, eq_comm]
  rw [← Matrix.det_transpose, this, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl

theorem triangular_of_inN {δ : D.G} (h : l.InMirabolicUnitSubgroup δ) : Tri (l.cw δ) := fun i hi j => by
  by_cases hj : j = 0
  · subst hj; rw [h.1 i hi, if_neg hi]
  · exact h.2.2.1 i j hi hj
end UnitaryShimuraModels.IgusaPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS
def uni (c : Ctx) : Kw c.w := integersToCompletion c.w (c.D.τ c.l.b₀)
def dg (c : Ctx) (r : ℕ) : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w) :=
  Matrix.diagonal (Function.update (fun _ => 1) 0 ((uni c) ^ r)⁻¹)
def ExistsCanonicalQuotientElement : Prop := ∀ (c : Ctx) (r : ℕ), 0 < r → ∃ d : c.D.G, c.l.FrT d r ∧ c.l.cw d = dg c r
def FixedByFrobeniusPower : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (z : Sp c.κ ⟶ h.S.X), Finite (ResidueField h.R) →
  z ≫ h.S.f = spm ((residue c.𝒪).comp h.r) →
  ∃ (r : ℕ) (σ : c.κ →+* c.κ), 0 < r ∧ (∀ x, σ x = x ^ qw c.w ^ r) ∧
    σ.comp ((residue c.𝒪).comp h.r) = (residue c.𝒪).comp h.r ∧ spm σ ≫ z = z
def SplitLiftOfFixedPoint : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p')
  (z : Sp c.κ ⟶ h.S.X) (r : ℕ) (d a : c.D.G), 0 < r → M.Std c.l → c.l.cw d = dg c r → h.Red p z → h.Red p' z →
  a ∈ h.i.K → Rel (d * a) p' p' → M'.sp (c.l.col (Pi.single 0 ((uni c) ^ (r + 1))⁻¹)) = 0 →
  ∃ (p'' : c.P) (B'' : c.B) (M'' : c.M B'' p''), c.Split p'' ∧ M''.Std c.l ∧ M.IsSameIgusaPoint c.l M''
end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS
def CongruentPointChain : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c) (B₀ : c.B) (p : c.P) (M₀ : c.M B₀ p) (z : Sp c.κ ⟶ h.S.X) (r : ℕ)
  (d : c.D.G) (σ : c.κ →+* c.κ), 0 < r → M₀.Std c.l → c.l.FrT d r → c.l.cw d = dg c r → (∀ x, σ x = x ^ qw c.w ^ r) →
  σ.comp ((residue c.𝒪).comp h.r) = (residue c.𝒪).comp h.r → spm σ ≫ z = z → h.Red p z →
  ∃ (B₁ : c.B) (ps : ℕ → c.P) (ys : ℕ → (Sp B₁.O ⟶ h.S.X)) (Ns : ∀ j, c.M B₁ (ps j)), B₁.IsStrictlyHenselianSubring ∧ ps 0 = p ∧
    (∀ j, Rel d (ps j) (ps (j + 1))) ∧ (∀ j, h.Over B₁ (ps j) (ys j)) ∧ (∀ j, (Ns j).Std c.l) ∧
    (∀ j, h.Red (ps j) z) ∧ ∀ j, spm (Ideal.Quotient.mk (maximalIdeal B₁.O ^ (j + 1))) ≫ ys j =
      spm (Ideal.Quotient.mk (maximalIdeal B₁.O ^ (j + 1))) ≫ ys (j + 1)
def LevelInvertibleOnBase : Prop := ∀ (c : Ctx) (h : ProjectiveModelSetting c), h.i.Ok h.s₀
def CxY : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {Z X T : SmallScheme₄} (fZ : Z ⟶ Sp R) (fX : X ⟶ Sp R) (fT : T ⟶ Sp K) (jZ : T ⟶ Z) (b₁ b₂ : T ⟶ X),
  QuasiCompact fZ → LocallyOfFiniteType fZ → IsSeparated fZ → IsProper fX →
  IsPullback jZ fT fZ (spm (algebraMap R K)) → b₁ ≫ fX = fT ≫ spm (algebraMap R K) →
  b₂ ≫ fX = fT ≫ spm (algebraMap R K) →
  ∃ (Y : SmallScheme₄) (g : Y ⟶ Sp R) (pZ : Y ⟶ Z) (c₁ c₂ : Y ⟶ X) (j : T ⟶ Y),
    LocallyOfFiniteType g ∧ Flat g ∧ IsPullback j fT g (spm (algebraMap R K)) ∧ pZ ≫ fZ = g ∧ c₁ ≫ fX = g ∧ c₂ ≫ fX = g ∧
    j ≫ pZ = jZ ∧ j ≫ c₁ = b₁ ∧ j ≫ c₂ = b₂ ∧
    (∀ (W : SmallScheme₄) (x y : W ⟶ Y), x ≫ pZ = y ≫ pZ → x ≫ c₁ = y ≫ c₁ → x ≫ c₂ = y ≫ c₂ → x = y) ∧
    ∀ (Ω : Type) [Field Ω] (𝒪 : ValuationSubring Ω) (P : Sp 𝒪 ⟶ Z) (u v : Sp 𝒪 ⟶ X) (t : Sp Ω ⟶ T),
      P ≫ fZ = u ≫ fX → P ≫ fZ = v ≫ fX → t ≫ jZ = spm 𝒪.subtype ≫ P → t ≫ b₁ = spm 𝒪.subtype ≫ u →
      t ≫ b₂ = spm 𝒪.subtype ≫ v → ∃ y : Sp 𝒪 ⟶ Y, y ≫ pZ = P ∧ y ≫ c₁ = u ∧ y ≫ c₂ = v
def ClosedSubschemeOfGenericPoint : Prop := ∀ (Ω : Type) [Field Ω] (𝒪 : ValuationSubring Ω) {X M : SmallScheme₄} (c : X ⟶ M), IsClosedImmersion c →
  ∀ (m : Sp 𝒪 ⟶ M) (t : Sp Ω ⟶ X), t ≫ c = spm 𝒪.subtype ≫ m → ∃ y : Sp 𝒪 ⟶ X, y ≫ c = m
def QuasiProjectiveStructure : Prop := ∀ {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R), IsFiniteOverQuasiProjective f →
  QuasiCompact f ∧ LocallyOfFiniteType f ∧ IsSeparated f
def TorsionPointsFinite : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (g : ℕ) (X : AbS κ g) (N : ℕ), 0 < N →
  {x : X.Pt (𝟙 _) | N • x = 0}.Finite
end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
