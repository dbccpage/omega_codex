import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain
open scoped TensorProduct MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels
open AbS
abbrev RatModInt : Type := AddCircle (1 : ℚ)
structure Dat (k : Type) [Field k] [NumberField k] : Type 1 where
  g : ℕ
  N : ℕ
  O : Type
  [ring : Ring O]
  [str : StarRing O]
  [dom : IsDomain O]
  [free : Module.Free ℤ O]
  [fin : Module.Finite ℤ O]
  g_pos : 0 < g
  rk : Module.finrank ℤ O = 2 * g
  rkZ : N ^ 2 * Module.finrank ℤ (Subring.center O) = 2 * g
  a : Subring.center O
  t₀ : ℤ
  m₀ : ℤ
  odd : Odd t₀
  a_tr : (a : O) + star (a : O) = t₀
  a_mul_star : (a : O) * star (a : O) = m₀
  τ : Subring.center O →+* 𝓞 k
  τ_inj : Function.Injective τ
  a_ne : τ a ≠ τ (t₀ - a)
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [modQ : Module ℚ V]
  [modO : Module O V]
  Λ : Submodule O V
  tors : ∀ y : V, ∃ n : ℕ, 0 < n ∧ n • y ∈ Λ
  e : Fin (2 * g) → V
  e_mem : ∀ j, e j ∈ Λ
  e_span : ∀ (n : ℕ) (y : V), 0 < n → y ∈ Λ → ∃ (c : Fin (2 * g) → ℤ) (z : V), z ∈ Λ ∧ y = ∑ j, c j • e j + n • z
  e_ind : ∀ (n : ℕ) (c : Fin (2 * g) → ℤ) (z : V), z ∈ Λ → ∑ j, c j • e j = n • z → ∀ j, (n : ℤ) ∣ c j
  ψ : V →+ V →+ RatModInt
  perf : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, ψ y y' = 0
  ψ_skew : ∀ y y', ψ y y' = -ψ y' y
  ψ_adj : ∀ (b : O) y y', ψ (b • y) y' = ψ y (star b • y')
  G : Type
  [grp : Group G]
  [act : DistribMulAction G V]
  G_lin : ∀ (δ : G) (b : O) (y : V), δ • b • y = b • δ • y
  G_commensurable : ∀ δ : G, ∃ n : ℕ, 0 < n ∧ ∀ y ∈ Λ, n • δ • y ∈ Λ
  G_sim : ∀ δ : G, ∃ (c : ℚ) (u : RatModInt ≃+ RatModInt), 0 < c ∧ ∀ y y', ψ (δ • y) (δ • y') = u (ψ (c • y) y')
  G_full : ∀ (α : (V ⧸ Λ) ≃ₗ[O] (V ⧸ Λ)) (u : RatModInt ≃+ RatModInt),
    (∀ (m : ℕ) (y y' z z' : V), 0 < m → m • y ∈ Λ → m • y' ∈ Λ → α (Λ.mkQ y) = Λ.mkQ z → α (Λ.mkQ y') = Λ.mkQ z' →
      ψ (m • z) z' = u (ψ (m • y) y')) →
    ∃ δ : G, (∀ y, δ • y ∈ Λ ↔ y ∈ Λ) ∧ ∀ y, Λ.mkQ (δ • y) = α (Λ.mkQ y)
  G_faith : ∀ δ : G, (∀ y, δ • y - y ∈ Λ) → δ = 1
attribute [instance] Dat.ring Dat.str Dat.dom Dat.free Dat.fin Dat.addCommGroup₂ Dat.modQ Dat.modO Dat.grp Dat.act
variable {k : Type} [Field k] [NumberField k]
namespace Dat
variable (D : Dat k)
abbrev Z : Type := Subring.center D.O
def a' : D.Z := D.t₀ - D.a
def dis : 𝓞 k := D.τ D.a - D.τ D.a'
def Sim (δ : D.G) (c : ℚ) : Prop := ∃ u : RatModInt ≃+ RatModInt, ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')
end Dat
variable {D : Dat k}
section
variable {T : Type} [CommRing T] {g g' : ℕ}
abbrev orderActionOnPoints {O : Type} [Ring O] {X : AbS T g} (i : O →+* End X) (b : O) {S : SmallScheme₄} {t : S ⟶ Sp T} (x : X.Pt t) :
    X.Pt t := Hom.app (End.h (i b)) t x
def IsOrderLinearHom {O : Type} [Ring O] {X : AbS T g} {Y : AbS T g'} (i : O →+* End X) (i' : O →+* End Y) (φ : Hom X Y) :
    Prop := ∀ b, Hom.comp φ (End.h (i b)) = Hom.comp (End.h (i' b)) φ
def HasQuasiInverse {X Y : AbS T g} (φ : Hom X Y) : Prop :=
  ∃ (ψ : Hom Y X) (n : ℕ), 0 < n ∧ Hom.comp ψ φ = n • Hom.id X
end
variable (D) in
def KottwitzCondition₂ {T : Type} [CommRing T] (s : 𝓞 k →+* T) (X : AbS T D.g) (i : D.O →+* End X) : Prop :=
  ∃ (d : X.Lie) (Dv : D.O →+* Module.End T d.V), (∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b)) ∧
    (∀ (z : D.Z) (v : d.V), Dv D.a v = s (D.τ D.a) • v → Dv z v = s (D.τ z) • v) ∧
    ∀ 𝔭 : PrimeSpectrum T, Module.rankAtStalk
      (LinearMap.ker (Dv D.a - s (D.τ D.a) • (1 : Module.End T d.V))) 𝔭 = D.N
variable (D) in
structure PObj (t : ℕ) (T : Type) [CommRing T] : Type 1 where
  X : AbS T D.g
  i : D.O →+* End X
  L : X.A.Modules
  inv : Inv L
  ker : KEq X L t
  nrm : Nrm X i (D.a : D.O) L
  ros : Ros X i L
def PObj.IsIsoBy {t : ℕ} {T : Type} [CommRing T] (u u' : PObj D t T) (θ : Hom u.X u'.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom u.i u'.i θ ∧ LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.L) u.L
def PObj.IsPolarisedObjectBaseChange {t : ℕ} {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') (u : PObj D t T) (u' : PObj D t T')
    (gA : u'.X.A ⟶ u.X.A) : Prop :=
  IsBC φ u.X u'.X gA ∧ (∀ b, Hom.m (End.h (u'.i b)) ≫ gA = gA ≫ Hom.m (End.h (u.i b))) ∧
    LocallyIsomorphicOnBase u'.X (pb gA u.L) u'.L
variable (D) in
structure Mark {Ω : Type} [Field Ω] (X : AbS Ω D.g) (i : D.O →+* End X) (L : X.A.Modules) (t : ℕ) where
  η : D.V →+ X.P Ω
  lin : ∀ (b : D.O) y, η (b • y) = orderActionOnPoints i b (η y)
  ker : ∀ y, η y = 0 ↔ y ∈ D.Λ
  surj : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, η y = x
  weil : ∃ ζ : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ ∧ ∀ (m : ℕ) (y y' : D.V), 0 < m →
    m • y ∈ D.Λ → m • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X.f X.L L m (η y) (η y')
      (ζ (Multiplicative.ofAdd (D.ψ ((t * m) • y) y')) : Ωˣ)
variable (D) in
structure InfiniteLevelPoint₂ {Ω : Type} [Field Ω] (s : 𝓞 k →+* Ω) : Type 1 extends PObj D 1 Ω where
  pos : Pos X L
  kott : KottwitzCondition₂ D s X i
  μ : Mark D X i L 1
def Rel {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (δ : D.G) (p p' : InfiniteLevelPoint₂ D s) : Prop :=
  ∃ (m c c' : ℕ) (φ : Hom p.X p'.X), 0 < m ∧ 0 < c ∧ 0 < c' ∧ IsOrderLinearHom p.i p'.i φ ∧
    SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c) ∧ ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)
variable (D) in
structure Lev where
  n : ℕ
  t : ℕ
  r : ℕ
  m : ℕ
  x : Fin r → D.V
  hn : 3 ≤ n
  ht : 4 ≤ t
  hm : 0 < m
  hx : ∀ s, m • x s ∈ D.Λ
namespace Lev
variable (i : Lev D)
instance : NeZero i.t := ⟨by have := i.ht; omega⟩
def K : Subgroup D.G where
  carrier := {δ | (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ (∀ j, δ • ((i.n : ℚ)⁻¹ • D.e j) - (i.n : ℚ)⁻¹ • D.e j ∈ D.Λ) ∧
    ∀ s, δ • i.x s - i.x s ∈ D.Λ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have h : ∀ y : D.V, a • y - y ∈ D.Λ → b • y - y ∈ D.Λ → (a * b) • y - y ∈ D.Λ := fun y h1 h2 => by
      have := D.Λ.add_mem ((ha.1 _).2 h2) h1
      rwa [smul_sub, sub_add_sub_cancel, ← mul_smul] at this
    exact ⟨fun y => by rw [mul_smul, ha.1, hb.1], fun j => h _ (ha.2.1 j) (hb.2.1 j),
      fun s => h _ (ha.2.2 s) (hb.2.2 s)⟩
  inv_mem' := fun {a} ha => by
    have h : ∀ y : D.V, a • y - y ∈ D.Λ → a⁻¹ • y - y ∈ D.Λ := fun y h1 => by
      rw [← ha.1, smul_sub, smul_inv_smul, ← neg_sub]; exact D.Λ.neg_mem h1
    exact ⟨fun y => by rw [← ha.1, smul_inv_smul], fun j => h _ (ha.2.1 j), fun s => h _ (ha.2.2 s)⟩
def Ok {R : Type} [CommRing R] (s : 𝓞 k →+* R) : Prop :=
  IsUnit (i.n : R) ∧ IsUnit (i.t : R) ∧ IsUnit (s D.dis)
end Lev
def ofPolarisedAbelianScheme {g d n : ℕ} {T : Type} [CommRing T] (u : PolarisedAbelianScheme g d n T) : AbS T g :=
  ⟨u.A, u.f, u.L, u.comm, u.bundle, u.dim_fibre⟩
structure NaiveModuliObject₂ (i : Lev D) (T : Type) [CommRing T] : Type 1 where
  u : PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n T
  theta : PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin D.g => i.t) T u
  ι : D.O →+* End (ofPolarisedAbelianScheme u)
  nrm : Nrm (ofPolarisedAbelianScheme u) ι (D.a : D.O) u.pol
  ros : Ros (ofPolarisedAbelianScheme u) ι u.pol
  Q : Fin i.r → (ofPolarisedAbelianScheme u).Pt (𝟙 _)
  Q_tors : ∀ s, i.m • Q s = 0
namespace NaiveModuliObject₂
variable {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
abbrev X (u : NaiveModuliObject₂ i T) : AbS T D.g := ofPolarisedAbelianScheme u.u
def Iso (u u' : NaiveModuliObject₂ i T) : Prop := ∃ θ : Hom u.X u'.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom u.ι u'.ι θ ∧
  LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.u.pol) u.u.pol ∧ (∀ j, (u.u.P j).1 ≫ Hom.m θ = (u'.u.P j).1) ∧
  ∀ s, (u.Q s).1 ≫ Hom.m θ = (u'.Q s).1
def IsNaiveObjectBaseChange₂ (φ : T →+* T') (u : NaiveModuliObject₂ i T) (u' : NaiveModuliObject₂ i T') (gA : u'.X.A ⟶ u.X.A) : Prop :=
  IsBC φ u.X u'.X gA ∧ (∀ b, Hom.m (End.h (u'.ι b)) ≫ gA = gA ≫ Hom.m (End.h (u.ι b))) ∧
    Nonempty (pb gA u.u.pol ≅ u'.u.pol) ∧ (∀ j, (u'.u.P j).1 ≫ gA = spm φ ≫ (u.u.P j).1) ∧
    ∀ s, (u'.Q s).1 ≫ gA = spm φ ≫ (u.Q s).1
def toP (u : NaiveModuliObject₂ i T) (h : KEq u.X u.u.pol i.t) : PObj D i.t T :=
  ⟨u.X, u.ι, u.u.pol, u.u.pol_isInvertible, h, u.nrm, u.ros⟩
def Adm {Ω : Type} [Field Ω] (s : 𝓞 k →+* Ω) (u : NaiveModuliObject₂ i Ω) : Prop :=
  KottwitzCondition₂ D s u.X u.ι ∧ ∃ μ : Mark D u.X u.ι u.u.pol i.t,
    (∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1
end NaiveModuliObject₂
def IsImageAtLevel₂ {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (i : Lev D) (p : InfiniteLevelPoint₂ D s) (u : NaiveModuliObject₂ i Ω) : Prop :=
  ∃ θ : Hom p.X u.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
    (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1
structure Mod (i : Lev D) (R : Type) [CommRing R] : Type 1 where
  M : SmallScheme₄
  π : M ⟶ Sp R
  qp : IsFiniteOverQuasiProjective π
  pt : ∀ {T : Type} [CommRing T], (R →+* T) → NaiveModuliObject₂ i T → (Sp T ⟶ M)
  pt_over : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T), pt s u ≫ π = spm s
  pt_surj : ∀ {T : Type} [CommRing T] (s : R →+* T) (x : Sp T ⟶ M), x ≫ π = spm s → ∃ u, pt s u = x
  pt_iff : ∀ {T : Type} [CommRing T] (s : R →+* T) (u u' : NaiveModuliObject₂ i T), pt s u = pt s u' ↔ u.Iso u'
  pt_bc : ∀ {T T' : Type} [CommRing T] [CommRing T'] (s : R →+* T) (φ : T →+* T') (u : NaiveModuliObject₂ i T)
    (u' : NaiveModuliObject₂ i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₂ φ u' gA → pt (φ.comp s) u' = spm φ ≫ pt s u
structure Sh (i : Lev D) {R : Type} [CommRing R] (s₀ : 𝓞 k →+* R) : Type 1 extends Mod i R where
  X : SmallScheme₄
  c : X ⟶ M
  cl : IsClosedImmersion c
  flat : Flat (c ≫ π)
  red : IsReduced X
  adm : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (u : NaiveModuliObject₂ i Ω), Function.Injective s →
    ((∃ x : Sp Ω ⟶ X, x ≫ c = pt s u) ↔ u.Adm (s.comp s₀))
  opn : ∃ U : M.Opens, ∀ x : M, (π.base x).asIdeal = ⊥ → (x ∈ U ↔ x ∈ Set.range c.base)
abbrev Sh.f {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : S.X ⟶ Sp R := S.c ≫ S.π
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
open AbS
variable {k : Type} [Field k] [NumberField k]
def ModEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R],
  IsUnit (i.n : R) → IsUnit (i.t : R) → Nonempty (Mod i R)
def ModuliObjectBaseChange : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (T T' : Type) [CommRing T] [CommRing T']
  (φ : T →+* T'),
  (∀ (i : Lev D) (u : NaiveModuliObject₂ i T), ∃ (u' : NaiveModuliObject₂ i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₂ φ u' gA) ∧
  (∀ (t : ℕ) (u : PObj D t T), ∃ (u' : PObj D t T') (gA : u'.X.A ⟶ u.X.A), u.IsPolarisedObjectBaseChange φ u' gA) ∧
  ∀ (X : AbS T D.g) (X' : AbS T' D.g) (gA : X'.A ⟶ X.A) (ι : D.O →+* End X) (ι' : D.O →+* End X'),
    IsBC φ X X' gA → (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) →
    (∀ s : 𝓞 k →+* T, IsUnit (s D.dis) → KottwitzCondition₂ D s X ι → KottwitzCondition₂ D (φ.comp s) X' ι') ∧
    ∀ (L : X.A.Modules) (L' : X'.A.Modules) (t : ℕ), Inv L → Inv L' → LocallyIsomorphicOnBase X' (pb gA L) L' → KEq X L t → KEq X' L' t
def DescInj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] (s : 𝓞 k →+* T) (u : NaiveModuliObject₂ i T), i.Ok s →
  (∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject₂ i Ω)
    (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange₂ φ u' gA ∧ KottwitzCondition₂ D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) →
  KottwitzCondition₂ D s u.X u.ι ∧ KEq u.X u.u.pol i.t
def RelCalc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω),
  (∀ p : InfiniteLevelPoint₂ D s, Rel 1 p p) ∧
  (∀ δ δ' (p p' p'' : InfiniteLevelPoint₂ D s), Rel δ p p' → Rel δ' p' p'' → Rel (δ * δ') p p'') ∧
  (∀ δ (p p' : InfiniteLevelPoint₂ D s), Rel δ p p' → Rel δ⁻¹ p' p) ∧
  (∀ p p' : InfiniteLevelPoint₂ D s, Rel 1 p p' → ∃ θ, PObj.IsIsoBy p.toPObj p'.toPObj θ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y) ∧
  (∀ (δ : D.G) (p p' : InfiniteLevelPoint₂ D s) (m : ℕ), Rel δ p p' → 0 < m → (∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) →
    ∃ φ : Hom p.X p'.X, IsOrderLinearHom p.i p'.i φ ∧ HasQuasiInverse φ ∧ (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) ∧
      ∀ (c : ℚ) (c₁ c₂ : ℕ), D.Sim δ c → 0 < c → 0 < c₂ → (c₁ : ℚ) * c = m ^ 2 * c₂ →
        SameCl p.X (tp (pb (Hom.m φ) p'.L) c₂) (tp p.L c₁)) ∧
  ∀ (i : Lev D) (a : D.G) (p : InfiniteLevelPoint₂ D s), a ∈ i.K → Rel a p p → a = 1
def Act : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₂ D s) (δ : D.G), IsUnit (s D.dis) → ∃ p', Rel δ p p'
def Entry : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (i : Lev D) (p : InfiniteLevelPoint₂ D s), ∃ u, IsImageAtLevel₂ i p u
def LevelStructureCalculus : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (i : Lev D), IsUnit (s D.dis) →
  (∀ u : NaiveModuliObject₂ i Ω, u.Adm s ↔ ∃ p : InfiniteLevelPoint₂ D s, IsImageAtLevel₂ i p u) ∧
  (∀ u : NaiveModuliObject₂ i Ω, u.Adm s → KEq u.X u.u.pol i.t) ∧
  ∀ (p p' : InfiniteLevelPoint₂ D s) (u u' : NaiveModuliObject₂ i Ω), IsImageAtLevel₂ i p u → IsImageAtLevel₂ i p' u' → (u.Iso u' ↔ ∃ a ∈ i.K, Rel a p p')
def AdmClopen : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] [Algebra ℚ T] (s : 𝓞 k →+* T) (u : NaiveModuliObject₂ i T), IsUnit (s D.dis) →
  ∃ C : Set (PrimeSpectrum T), IsClopen C ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : T →+* Ω)
    (u' : NaiveModuliObject₂ i Ω) (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₂ φ u' gA →
    (u'.Adm (φ.comp s) ↔ PrimeSpectrum.comap φ (closedPoint Ω) ∈ C)
def ShEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R), Function.Injective s₀ → i.Ok s₀ →
  Nonempty (Sh i s₀) ∧ ∀ S : Sh i s₀,
    (∀ (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (M₀ : Submonoid R) [IsLocalization M₀ R'],
      ∃ (S' : Sh i ((algebraMap R R').comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X),
        IsPullback j S'.f S.f (spm (algebraMap R R')) ∧ j ≫ S.c = S'.c ≫ jM ∧
        ∀ (T : Type) [CommRing T] (s : R' →+* T) (u : NaiveModuliObject₂ i T),
          S'.pt s u ≫ jM = S.pt (s.comp (algebraMap R R')) u) ∧
    ∀ (T : Type) [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T) (x : Sp T ⟶ S.X) (U : S.X.Opens),
      IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S.c = S.pt s u →
      KottwitzCondition₂ D (s.comp s₀) u.X u.ι ∧ KEq u.X u.u.pol i.t
def Lev.full {D : Dat k} (i : Lev D) (M : ℕ) (hM : 0 < M) : Lev D where
  n := i.n
  t := i.t
  r := i.r + 2 * D.g
  m := i.m * M
  x := Fin.append i.x fun j => (M : ℚ)⁻¹ • D.e j
  hn := i.hn
  ht := i.ht
  hm := Nat.mul_pos i.hm hM
  hx := fun s => by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) s
    · rw [Fin.append_left, mul_comm, mul_smul]; exact nsmul_mem (i.hx a) _
    · rw [Fin.append_right, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ M, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
      exact nsmul_mem (D.e_mem j) _
def IsHeckeMap₂ {D : Dat k} {i j : Lev D} {K : Type} [Field K] {s₀ : 𝓞 k →+* K} (S : Sh i s₀) (S' : Sh j s₀)
    (δ : D.G) (a : S.X ⟶ S'.X) : Prop :=
  a ≫ S'.f = S.f ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p p' : InfiniteLevelPoint₂ D (s.comp s₀))
    (u : NaiveModuliObject₂ i Ω) (u' : NaiveModuliObject₂ j Ω) (x : Sp Ω ⟶ S.X), Rel δ p p' → IsImageAtLevel₂ i p u → IsImageAtLevel₂ j p' u' →
    x ≫ S.c = S.pt s u → x ≫ a ≫ S'.c = S'.pt s u'
def EtFor : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ) (hM : 0 < M)
  (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∃ a, IsHeckeMap₂ S S' 1 a ∧ IsFinite a ∧ Etale a ∧ Surjective a
def HeckeFull : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i j : Lev D) (δ : D.G),
  ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K)
    (S : Sh (i.full M hM) s₀) (S' : Sh j s₀), Function.Injective s₀ → IsProper S'.f → ∃ a, IsHeckeMap₂ S S' δ a
def HeckeMap : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (K : Type) [Field K] [CharZero K]
  (s₀ : 𝓞 k →+* K), Function.Injective s₀ → (∀ (i : Lev D) (S : Sh i s₀), IsProper S.f) →
  ∀ (i j : Lev D) (δ : D.G) (S : Sh i s₀) (S' : Sh j s₀), (∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) →
  ∃ a, IsHeckeMap₂ S S' δ a ∧ IsFinite a ∧ Etale a ∧ Surjective a ∧ ∀ a', IsHeckeMap₂ S S' δ a' → a' = a

def T1 (D : Dat k) (l : ℕ) (c : D.Z) : Submodule D.O (D.V ⧸ D.Λ) where
  carrier := {x | ∃ n : ℕ, l ^ n • x = 0 ∧ (c : D.O) ^ n • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, h1, h2⟩ ⟨m, h3, h4⟩
    refine ⟨n + m, ?_, ?_⟩
    · have e1 : l ^ (n + m) • x = 0 := by rw [add_comm, pow_add, mul_smul, h1, smul_zero]
      have e2 : l ^ (n + m) • y = 0 := by rw [pow_add, mul_smul, h3, smul_zero]
      rw [smul_add, e1, e2, add_zero]
    · have e1 : (c : D.O) ^ (n + m) • x = 0 := by rw [add_comm, pow_add, mul_smul, h2, smul_zero]
      have e2 : (c : D.O) ^ (n + m) • y = 0 := by rw [pow_add, mul_smul, h4, smul_zero]
      rw [smul_add, e1, e2, add_zero]
  smul_mem' := by
    rintro b x ⟨n, h1, h2⟩
    refine ⟨n, by rw [smul_comm, h1, smul_zero], ?_⟩
    have : (c : D.O) ^ n * b = b * (c : D.O) ^ n :=
      (Subring.mem_center_iff.1 (pow_mem c.2 n) b).symm
    rw [smul_smul, this, mul_smul, h2, smul_zero]
structure Div (D : Dat k) where
  l : ℕ
  prime : l.Prime
  c : D.Z
  c_ne : c ≠ 0
  ne : T1 D l c ≠ ⊥
  nonil : ∀ u : Module.End D.O (T1 D l c), IsNilpotent u → u = 0
def DegCen : Prop := ∀ (Z : Type) [CommRing Z] [IsDomain Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] (κ : Type)
  [Field κ] [IsAlgClosed κ] (g : ℕ) (X : AbS κ g) (ι : Z →+* End X) (z : Z),
  (X.L.endDegree (End.h (ι z)).1) ^ Module.finrank ℤ Z = (Algebra.norm ℤ z).natAbs ^ (2 * g)
def SpecialProper : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (dv : Div D) (κ : Type) [Field κ]
  [IsAlgClosed κ] (G : SmallScheme₄) (f : G ⟶ Sp κ) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
  [SmoothOfRelativeDimension D.g f] (L : RelativeGroupLaw κ f) (act : D.O → SchemeHomOver f f)
  (ρ : T1 D dv.l dv.c → SchemeHomOver (𝟙 (Sp κ)) f), L.IsCommutative → (dv.l : κ) ≠ 0 →
  Nat.card {x : T1 D dv.l dv.c // (dv.c : D.O) • x = 0} ^ Module.finrank ℤ D.Z =
    (dv.l ^ padicValNat dv.l (Algebra.norm ℤ dv.c).natAbs) ^ (2 * D.g) →
  (∀ (b : D.O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t f),
    (L.mul t x y).1 ≫ (act b).1 = (L.mul t (NeronModelInfra.schemeHomOverComp x (act b))
      (NeronModelInfra.schemeHomOverComp y (act b))).1) →
  (act 1).1 = 𝟙 G → (∀ b b', (act (b * b')).1 = (act b').1 ≫ (act b).1) →
  (∀ b b', act (b + b') = L.mul f (act b) (act b')) →
  Function.Injective ρ → (∀ x y, ρ (x + y) = L.mul _ (ρ x) (ρ y)) →
  (∀ (b : D.O) x, (ρ (b • x)).1 = (ρ x).1 ≫ (act b).1) → IsProper f
def GoodRed : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (dv : Div D) (O : Type) [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Finite (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] (K Ω : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Field Ω]
  [Algebra K Ω] [IsAlgClosure K Ω] (X : AbS K D.g) (ι : D.O →+* End X) (η : D.V →+ X.P Ω),
  IsUnit (dv.l : O) → (∀ (b : D.O) y, η (b • y) = orderActionOnPoints ι b (η y)) → (∀ y, η y = 0 ↔ y ∈ D.Λ) →
  (∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, η y = x) →
  ∃ (K' : IntermediateField K Ω) (_ : FiniteDimensional K K') (O' : Subring K')
    (_ : IsDiscreteValuationRing O') (_ : IsFractionRing O' K') (φ : O →+* O') (_ : IsLocalHom φ)
    (Y : AbS O' D.g) (X' : AbS K' D.g) (gX : X'.A ⟶ X.A) (gY : X'.A ⟶ Y.A),
    O'.subtype.comp φ = (algebraMap K K').comp (algebraMap O K) ∧ IsBC (algebraMap K K') X X' gX ∧
    IsBC O'.subtype Y X' gY
def ExtObj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (O : Type) [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
  (u : NaiveModuliObject₂ i K) (Y : AbS O D.g) (gY : u.X.A ⟶ Y.A), IsUnit (i.n : O) → IsUnit (i.t : O) →
  IsBC (algebraMap O K) Y u.X gY → KEq u.X u.u.pol i.t →
  ∃ (O' K' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Field K')
    (_ : Algebra O' K') (_ : IsFractionRing O' K') (φ : O →+* O') (_ : IsLocalHom φ) (χ : K →+* K')
    (v : NaiveModuliObject₂ i O') (u' : NaiveModuliObject₂ i K') (g₁ : u'.X.A ⟶ u.X.A) (g₂ : u'.X.A ⟶ v.X.A),
    χ.comp (algebraMap O K) = (algebraMap O' K').comp φ ∧ u.IsNaiveObjectBaseChange₂ χ u' g₁ ∧ v.IsNaiveObjectBaseChange₂ (algebraMap O' K') u' g₂
def ShProj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (dv : Div D) (i : Lev D) (O : Type)
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Finite (ResidueField O)]
  (s₀ : 𝓞 k →+* O) (S : Sh i s₀), Function.Injective s₀ → i.Ok s₀ → IsUnit (dv.l : O) → IsProj S.f
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Obj
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
theorem isDifferential_id₃ (d : X.Lie) : Lie.IsDifferentialOf d d (Hom.id X) LinearMap.id := fun _ _ _ _ _ _ _ =>
  Subtype.ext (Category.comp_id _)
theorem isDifferential_comp_end {d d' d'' : X.Lie} {f f' : Hom X X} {F : d.V →ₗ[R] d'.V} {F' : d'.V →ₗ[R] d''.V}
    (h1 : Lie.IsDifferentialOf d d' f F) (h2 : Lie.IsDifferentialOf d' d'' f' F') : Lie.IsDifferentialOf d d'' (Hom.comp f' f) (F' ∘ₗ F) :=
  fun T _ _ I h a v => by rw [Hom.comp_app, h1, h2]; rfl
theorem isDifferential_add₂ {d d' : X.Lie} {f f' : Hom X X} {F F' : d.V →ₗ[R] d'.V}
    (h1 : Lie.IsDifferentialOf d d' f F) (h2 : Lie.IsDifferentialOf d d' f' F') : Lie.IsDifferentialOf d d' (f + f') (F + F') :=
  fun T _ _ I h a v => by rw [Hom.add_app, h1, h2, LinearMap.add_apply, TensorProduct.tmul_add, map_add]
variable {O : Type} [Ring O]
theorem diffHom (ld : ExistsUniqueLieDifferential) (d : X.Lie) (ι : O →+* End X) :
    ∃ Dv : O →+* Module.End R d.V, ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b) := by
  choose F hF using fun b => (ld R g g X X d d (End.h (ι b))).exists
  have u : ∀ b {y₁ y₂ : d.V →ₗ[R] d.V}, Lie.IsDifferentialOf d d (End.h (ι b)) y₁ → Lie.IsDifferentialOf d d (End.h (ι b)) y₂ → y₁ = y₂ :=
    fun b => (ld R g g X X d d (End.h (ι b))).unique
  refine ⟨RingHom.mk' ⟨⟨F, ?_⟩, ?_⟩ ?_, hF⟩
  · exact u 1 (hF 1) (by rw [map_one]; exact isDifferential_id₃ d)
  · intro b b'
    exact u (b * b') (hF _) (by rw [map_mul]; exact isDifferential_comp_end (hF b') (hF b))
  · intro b b'
    exact u (b + b') (hF _) (by rw [map_add]; exact isDifferential_add₂ (hF b) (hF b'))

variable {k : Type} [Field k] [NumberField k]
theorem kottwitz_condition_any_base (ld : ExistsUniqueLieDifferential) (D : Dat k) (s : NumberField.RingOfIntegers k →+* R) {X : AbS R D.g}
    {ι : D.O →+* End X} (hK : KottwitzCondition₂ D s X ι) (d : X.Lie) (Dv : D.O →+* Module.End R d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) :
    (∀ (z : D.Z) (v : d.V), Dv D.a v = s (D.τ D.a) • v → Dv z v = s (D.τ z) • v) ∧
    ∀ p : PrimeSpectrum R, Module.rankAtStalk
      (LinearMap.ker (Dv D.a - s (D.τ D.a) • (1 : Module.End R d.V))) p = D.N := by
  obtain ⟨d0, Dv0, hD0, hC0, hR0⟩ := hK
  obtain ⟨E, hE, -⟩ := ld R D.g D.g X X d0 d (Hom.id X)
  obtain ⟨E', hE', -⟩ := ld R D.g D.g X X d d0 (Hom.id X)
  have hcc : Hom.comp (Hom.id X) (Hom.id X) = Hom.id X := Hom.ext' (Category.comp_id _)
  have ee1 : E' ∘ₗ E = LinearMap.id := (ld R D.g D.g X X d0 d0 (Hom.id X)).unique
    (by have := isDifferential_comp_end hE hE'; rwa [hcc] at this) (isDifferential_id₃ d0)
  have ee2 : E ∘ₗ E' = LinearMap.id := (ld R D.g D.g X X d d (Hom.id X)).unique
    (by have := isDifferential_comp_end hE' hE; rwa [hcc] at this) (isDifferential_id₃ d)
  have e1 : ∀ w, E' (E w) = w := fun w => LinearMap.congr_fun ee1 w
  have e2 : ∀ v, E (E' v) = v := fun v => LinearMap.congr_fun ee2 v
  have hc : ∀ b w, E (Dv0 b w) = Dv b (E w) := fun b w => LinearMap.congr_fun
    ((ld R D.g D.g X X d0 d (End.h (ι b))).unique
      (by have := isDifferential_comp_end (hD0 b) hE; rwa [show Hom.comp (Hom.id X) (End.h (ι b)) = End.h (ι b) from
        Hom.ext' (Category.comp_id _)] at this)
      (by have := isDifferential_comp_end hE (hD b); rwa [show Hom.comp (End.h (ι b)) (Hom.id X) = End.h (ι b) from
        Hom.ext' (Category.id_comp _)] at this)) w
  have hc' : ∀ b v, E' (Dv b v) = Dv0 b (E' v) := fun b v => by rw [← e2 v, ← hc, e1, e1]
  have hker : ∀ v, v ∈ LinearMap.ker (Dv D.a - s (D.τ D.a) • (1 : Module.End R d.V)) ↔
      E' v ∈ LinearMap.ker (Dv0 D.a - s (D.τ D.a) • (1 : Module.End R d0.V)) := fun v => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    rw [← hc', ← map_smul]
    exact ⟨fun h => by rw [h], fun h => by rw [← e2 (Dv _ v), h, e2]⟩
  refine ⟨fun z v hv => ?_, fun p => ?_⟩
  · have h1 : Dv0 D.a (E' v) = s (D.τ D.a) • E' v := by rw [← hc', hv, map_smul]
    rw [← e2 v, ← hc, hC0 z _ h1, map_smul]
  · refine Eq.trans ?_ (hR0 p)
    refine congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofLinear
      (E'.restrict fun v hv => (hker v).1 hv) (E.restrict fun w hw => (hker (E w)).2 (by rwa [e1]))
      ?_ ?_)) p
    · ext w; simp [LinearMap.restrict_apply, e1]
    · ext v; simp [LinearMap.restrict_apply, e2]
end Obj
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

def Quot : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X : AbS Ω g) (O : Type)
  [Ring O] (i : O →+* End X) (H : AddSubgroup (X.P Ω)), (∃ N : ℕ, 0 < N ∧ ∀ x ∈ H, N • x = 0) →
  (∀ (b : O) (x : X.P Ω), x ∈ H → orderActionOnPoints i b x ∈ H) →
  ∃ (X' : AbS Ω g) (i' : O →+* End X') (φ : Hom X X') (ψ : Hom X' X) (n : ℕ), 0 < n ∧ IsOrderLinearHom i i' φ ∧
    Hom.comp ψ φ = n • Hom.id X ∧ Hom.comp φ ψ = n • Hom.id X' ∧
    Function.Surjective (Hom.app φ (spm (algebraMap Ω Ω))) ∧
    ∀ x : X.P Ω, Hom.app φ (spm (algebraMap Ω Ω)) x = 0 ↔ x ∈ H

def KottwitzIsogenyInvariant : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (X X' : AbS Ω D.g) (i : D.O →+* End X) (i' : D.O →+* End X') (φ : Hom X X')
  (ψ : Hom X' X) (n : ℕ), 0 < n → IsOrderLinearHom i i' φ → Hom.comp ψ φ = n • Hom.id X →
  Hom.comp φ ψ = n • Hom.id X' → KottwitzCondition₂ D s X i → KottwitzCondition₂ D s X' i'

def Pol : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₂ D s) (δ : D.G) (m : ℕ) (X' : AbS Ω D.g) (i' : D.O →+* End X')
  (φ : Hom p.X X') (ψ : Hom X' p.X) (n : ℕ) (η' : D.V →+ X'.P Ω), 0 < m → 0 < n → IsOrderLinearHom p.i i' φ →
  Hom.comp ψ φ = n • Hom.id p.X → Hom.comp φ ψ = n • Hom.id X' →
  (∀ (b : D.O) y, η' (b • y) = orderActionOnPoints i' b (η' y)) → (∀ y, η' y = 0 ↔ y ∈ D.Λ) →
  (∀ (x : X'.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η' y = x) →
  (∀ y, Hom.app φ (spm (algebraMap Ω Ω)) (p.μ.η (δ • y)) = η' (m • y)) →
  ∃ (L' : X'.A.Modules) (c c' : ℕ), Inv L' ∧ KEq X' L' 1 ∧ Nrm X' i' (D.a : D.O) L' ∧ Ros X' i' L' ∧
    Pos X' L' ∧ 0 < c ∧ 0 < c' ∧ SameCl p.X (tp (pb (Hom.m φ) L') c') (tp p.L c) ∧
    ∃ ζ : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ ∧ ∀ (r : ℕ) (y y' : D.V), 0 < r →
      r • y ∈ D.Λ → r • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X'.f X'.L L' r (η' y) (η' y')
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ)

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
variable {k : Type} [Field k] [NumberField k]

def tw (D : Dat k) (δ : D.G) (m : ℕ) : D.V →+ D.V :=
  (DistribSMul.toAddMonoidHom D.V ((m : ℚ)⁻¹)).comp (DistribSMul.toAddMonoidHom D.V δ)

theorem tw_apply (D : Dat k) (δ : D.G) (m : ℕ) (y : D.V) : tw D δ m y = (m : ℚ)⁻¹ • δ • y := rfl

theorem g_nsmul (D : Dat k) (δ : D.G) (m : ℕ) (y : D.V) : δ • (m • y) = m • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) m y

theorem inv_nsmul (D : Dat k) (m : ℕ) (hm : 0 < m) (y : D.V) : (m : ℚ)⁻¹ • (m • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem nsmul_inv (D : Dat k) (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem tw_nsmul (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : tw D δ m (m • y) = δ • y := by
  rw [tw_apply, g_nsmul, inv_nsmul _ _ hm]

theorem back_tw (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : m • δ⁻¹ • tw D δ m y = y := by
  rw [tw_apply, ← g_nsmul, nsmul_inv _ _ hm, inv_smul_smul]

theorem tw_back (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : tw D δ m (m • δ⁻¹ • y) = y := by
  rw [tw_nsmul _ _ _ hm, smul_inv_smul]

theorem nsmul_tw (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : m • tw D δ m y = δ • y := by
  rw [tw_apply, nsmul_inv _ _ hm]

theorem tw_O (D : Dat k) (δ : D.G) (m : ℕ) (b : D.O) (y : D.V) : tw D δ m (b • y) = b • tw D δ m y := by
  rw [tw_apply, tw_apply, D.G_lin]
  exact (map_rat_smul (DistribSMul.toAddMonoidHom D.V b) _ _).symm

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem act_aux (hQ : Quot) (hK : KottwitzIsogenyInvariant) (hP : Pol) {k : Type} [Field k] [NumberField k] (D : Dat k)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₂ D s) (δ : D.G) :
    ∃ p', Rel δ p p' := by
  obtain ⟨m, hm, hmΛ⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, hn₀Λ⟩ := D.G_commensurable δ
  set t := spm (algebraMap Ω Ω) with ht
  let H : AddSubgroup (p.X.P Ω) := AddSubgroup.map (p.μ.η.comp (tw D δ m)) D.Λ.toAddSubgroup
  have memH : ∀ x, x ∈ H ↔ ∃ z ∈ D.Λ, p.μ.η (tw D δ m z) = x := fun x => Iff.rfl
  have hHt : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ H, N • x = 0 := by
    refine ⟨n₀ * m, Nat.mul_pos hn₀ hm, fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (memH x).1 hx
    rw [← map_nsmul, (p.μ.ker _), ← smul_smul, nsmul_tw _ _ _ hm]
    exact hn₀Λ z hz
  have hHO : ∀ (b : D.O) (x : p.X.P Ω), x ∈ H → orderActionOnPoints p.i b x ∈ H := by
    intro b x hx
    obtain ⟨z, hz, rfl⟩ := (memH _).1 hx
    exact (memH _).2 ⟨b • z, D.Λ.smul_mem b hz, by rw [tw_O, p.μ.lin]⟩
  obtain ⟨X', i', φ, ψ, n, hn, hOL, hψφ, hφψ, hsurj, hker⟩ := hQ Ω D.g p.X D.O p.i H hHt hHO
  let η' : D.V →+ X'.P Ω := (Hom.app φ t).comp (p.μ.η.comp (tw D δ m))
  have η'_apply : ∀ y, η' y = Hom.app φ t (p.μ.η (tw D δ m y)) := fun y => rfl
  have hrel : ∀ y, Hom.app φ t (p.μ.η (δ • y)) = η' (m • y) := fun y => by
    rw [η'_apply, tw_nsmul _ _ _ hm]
  have hlin : ∀ (b : D.O) y, η' (b • y) = orderActionOnPoints i' b (η' y) := fun b y => by
    rw [η'_apply, η'_apply, tw_O, p.μ.lin]
    show _ = Hom.app (End.h (i' b)) t _
    rw [← Hom.comp_app, hOL b, Hom.comp_app]
  have hkerη : ∀ y, η' y = 0 ↔ y ∈ D.Λ := fun y => by
    rw [η'_apply, hker, memH]
    constructor
    · rintro ⟨z, hz, he⟩
      have h1 : p.μ.η (tw D δ m (z - y)) = 0 := by rw [map_sub, map_sub, he, sub_self]
      rw [p.μ.ker] at h1
      have h2 := hmΛ _ h1
      rw [back_tw _ _ _ hm] at h2
      have := D.Λ.sub_mem hz h2
      rwa [sub_sub_cancel] at this
    · intro hy; exact ⟨y, hy, rfl⟩
  have hsur : ∀ (x : X'.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η' y = x := by
    intro x' N hN hx'
    obtain ⟨x, rfl⟩ := hsurj x'
    rw [← map_nsmul, hker] at hx'
    obtain ⟨N', hN', hN'H⟩ := hHt
    have h0 : (N' * N) • x = 0 := by rw [← smul_smul]; exact hN'H _ hx'
    obtain ⟨y, rfl⟩ := p.μ.surj x (N' * N) (Nat.mul_pos hN' hN) h0
    exact ⟨m • δ⁻¹ • y, by rw [η'_apply, tw_back _ _ _ hm]⟩
  obtain ⟨L', c, c', hinv, hK1, hnrm, hros, hpos, hc, hc', hsame, hweil⟩ :=
    hP k D Ω s p δ m X' i' φ ψ n η' hm hn hOL hψφ hφψ hlin hkerη hsur hrel
  have hkott : KottwitzCondition₂ D s X' i' := hK k D Ω s p.X X' p.i i' φ ψ n hn hOL hψφ hφψ p.kott
  let p' : InfiniteLevelPoint₂ D s :=
    { X := X', i := i', L := L', inv := hinv, ker := hK1, nrm := hnrm, ros := hros, pos := hpos,
      kott := hkott, μ := { η := η', lin := hlin, ker := hkerη, surj := hsur, weil := hweil } }
  exact ⟨p', m, c, c', φ, hm, hc, hc', hOL, hsame, hrel⟩

end LevelGroupActionPolarization

theorem levelGroupAction_of_quot_kottwitz_pol₂ (hQ : LevelGroupActionPolarization.Quot) (hK : LevelGroupActionPolarization.KottwitzIsogenyInvariant) (hP : LevelGroupActionPolarization.Pol) : UnitaryShimuraModels.Act :=
  fun k _ _ D Ω _ _ _ s p δ _ => LevelGroupActionPolarization.act_aux hQ hK hP D Ω s p δ

end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

theorem isDifferential_comp_hom (d : X.Lie) (d' : Y.Lie) (d'' : Z.Lie) (φ : Hom X Y) (ψ : Hom Y Z) (A : d.V →ₗ[R] d'.V)
    (B : d'.V →ₗ[R] d''.V) (hA : Lie.IsDifferentialOf d d' φ A) (hB : Lie.IsDifferentialOf d' d'' ψ B) :
    Lie.IsDifferentialOf d d'' (Hom.comp ψ φ) (B ∘ₗ A) := by
  intro T _ _ I h a v
  rw [Hom.comp_app, hA, hB]; rfl

theorem app_id {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem app_nsmul (φ : Hom X Y) (n : ℕ) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • φ) t x = n • Hom.app φ t x := by
  induction n with
  | zero => exact map_zero (Pt.res Y x.1 x.2)
  | succ n ih => rw [succ_nsmul, Hom.add_app, ih, succ_nsmul]

theorem isDifferential_nsmul_id (d : X.Lie) (n : ℕ) : Lie.IsDifferentialOf d d (n • Hom.id X) (n • LinearMap.id) := by
  intro T _ _ I h a v
  rw [app_nsmul, app_id, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.tmul_smul, map_nsmul]

theorem dcomp_eq (hD : ExistsUniqueLieDifferential) (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) (ψ : Hom Y X) (n : ℕ)
    (A : d.V →ₗ[R] d'.V) (B : d'.V →ₗ[R] d.V) (hA : Lie.IsDifferentialOf d d' φ A) (hB : Lie.IsDifferentialOf d' d ψ B)
    (h : Hom.comp ψ φ = n • Hom.id X) : B ∘ₗ A = n • LinearMap.id := by
  obtain ⟨E, -, hE⟩ := hD R g g X X d d (Hom.comp ψ φ)
  have h1 := hE _ (isDifferential_comp_hom d d' d φ ψ A B hA hB)
  have h2 := hE (n • LinearMap.id) (by rw [h]; exact isDifferential_nsmul_id d n)
  rw [h1, h2]

def cj {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) : Module.End K M →+* Module.End K N where
  toFun f := e.conj f
  map_one' := by ext; simp [LinearEquiv.conj_apply]
  map_mul' f f' := by ext; simp [LinearEquiv.conj_apply]
  map_zero' := by ext; simp [LinearEquiv.conj_apply]
  map_add' f f' := by ext; simp [LinearEquiv.conj_apply]

theorem conj_apply_linearEquiv {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) (f : Module.End K M) (v : M) : cj e f (e v) = e (f v) := by
  simp [cj, LinearEquiv.conj_apply]

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem kottwitzIsogenyInvariant_of (hE : LieEx) (hD : ExistsUniqueLieDifferential) : KottwitzIsogenyInvariant := by
  intro k _ _ D Ω _ _ s X X' i i' φ ψ n hn hOL hψφ hφψ hK
  obtain ⟨d, Dv, hDv, descentField1, hrk⟩ := hK
  obtain ⟨d'⟩ := (hE Ω D.g X').1
  obtain ⟨A, hA, -⟩ := hD Ω D.g D.g X X' d d' φ
  obtain ⟨B, hB, -⟩ := hD Ω D.g D.g X' X d' d ψ
  have hBA := dcomp_eq hD d d' φ ψ n A B hA hB hψφ
  have hAB := dcomp_eq hD d' d ψ φ n B A hB hA hφψ
  have hn' : (n : Ω) ≠ 0 := by exact_mod_cast hn.ne'
  let e : d.V ≃ₗ[Ω] d'.V := LinearEquiv.ofLinear A ((n : Ω)⁻¹ • B)
    (by
      ext v; have h := LinearMap.congr_fun hAB v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h ⊢
      rw [map_smul, h, ← Nat.cast_smul_eq_nsmul Ω, smul_smul, inv_mul_cancel₀ hn', one_smul])
    (by
      ext v; have h := LinearMap.congr_fun hBA v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h ⊢
      rw [h, ← Nat.cast_smul_eq_nsmul Ω, smul_smul, inv_mul_cancel₀ hn', one_smul])
  have he : ∀ v, e v = A v := fun v => rfl
  refine ⟨d', (cj e).comp Dv, ?_, ?_, ?_⟩
  · intro b T _ _ I h a v'
    obtain ⟨v, rfl⟩ := e.surjective v'
    rw [RingHom.comp_apply, conj_apply_linearEquiv, he, he, ← hA, ← hA, ← Hom.comp_app, ← hOL b, Hom.comp_app, hDv b]
  · intro z v' hv'
    obtain ⟨v, rfl⟩ := e.surjective v'
    rw [RingHom.comp_apply, conj_apply_linearEquiv, ← map_smul] at hv'
    rw [RingHom.comp_apply, conj_apply_linearEquiv, descentField1 z v (e.injective hv'), map_smul]
  · intro 𝔭
    set c := s (D.τ D.a)
    have hmap : (LinearMap.ker (Dv D.a - c • (1 : Module.End Ω d.V))).map (e : d.V →ₗ[Ω] d'.V) =
        LinearMap.ker (((cj e).comp Dv) D.a - c • (1 : Module.End Ω d'.V)) := by
      ext x
      obtain ⟨v, rfl⟩ := e.surjective x
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, e.symm_apply_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, RingHom.comp_apply, conj_apply_linearEquiv]
      rw [← map_smul, ← map_sub, LinearEquiv.map_eq_zero_iff]
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofSubmodules e _ _ hmap)) 𝔭]
    exact hrk 𝔭

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem Act_of_quot_pol (hQ : LevelGroupActionPolarization.Quot) (hP : LevelGroupActionPolarization.Pol) : UnitaryShimuraModels.Act :=
  levelGroupAction_of_quot_kottwitz_pol₂ hQ (LevelGroupActionPolarization.kottwitzIsogenyInvariant_of lieEx_holds lieD_holds) hP

end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

def PolPull : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X X' : AbS Ω g) (O : Type)
  [Ring O] [StarRing O] (i : O →+* End X) (i' : O →+* End X') (φ : Hom X X') (ψ : Hom X' X) (n : ℕ)
  (L : X.A.Modules), 0 < n → IsOrderLinearHom i i' φ → Hom.comp ψ φ = n • Hom.id X → Hom.comp φ ψ = n • Hom.id X' →
  Inv L → Ros X i L → Pos X L →
  Ros X' i' (pb (Hom.m ψ) L) ∧ Pos X' (pb (Hom.m ψ) L) ∧
    SameCl X (pb (Hom.m φ) (pb (Hom.m ψ) L)) (tp L (n ^ 2)) ∧
    ∀ (r : ℕ) (x x' : X'.P Ω) (c : Ω), 0 < r → r • x = 0 → r • x' = 0 →
      RiemannForm.IsLevelPairingValue X.f X.L L r (Hom.app ψ (spm (algebraMap Ω Ω)) x)
        (Hom.app ψ (spm (algebraMap Ω Ω)) x') c →
      RiemannForm.IsLevelPairingValue X'.f X'.L (pb (Hom.m ψ) L) r x x' c

def PolRoot : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (X : AbS Ω D.g) (i : D.O →+* End X) (N : X.A.Modules) (η : D.V →+ X.P Ω) (s : ℕ)
  (ζ : Multiplicative RatModInt →* Ωˣ), 0 < s → Inv N → Ros X i N → Pos X N →
  (∀ (b : D.O) y, η (b • y) = orderActionOnPoints i b (η y)) → (∀ y, η y = 0 ↔ y ∈ D.Λ) →
  (∀ (x : X.P Ω) (M : ℕ), 0 < M → M • x = 0 → ∃ y, η y = x) → Function.Injective ζ →
  (∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
    RiemannForm.IsLevelPairingValue X.f X.L N r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((s * r) • y) y')) : Ωˣ)) →
  ∃ L' : X.A.Modules, Inv L' ∧ KEq X L' 1 ∧ Nrm X i (D.a : D.O) L' ∧ Ros X i L' ∧ Pos X L' ∧
    (∀ (g' : ℕ) (Y : AbS Ω g') (φ : Hom Y X), SameCl Y (tp (pb (Hom.m φ) L') s) (pb (Hom.m φ) N)) ∧
    ∃ ζ' : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ' ∧ ∀ (r : ℕ) (y y' : D.V), 0 < r →
      r • y ∈ D.Λ → r • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X.f X.L L' r (η y) (η y')
        (ζ' (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ)

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
