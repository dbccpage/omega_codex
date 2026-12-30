import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
noncomputable section
open scoped Classical
open Matrix Module
namespace ArtinAllFields.Cx
open Ch
variable {p N N₁ N₂ : ℕ} [Fact p.Prime] {K R W M J : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup M] (X : Side p K) (S : Set (Pl K))

variable (K N₁ N₂) in
abbrev Kx : Type := Vx (GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (CoordSubspace K N₁ × CoordSubspace K N₂)

variable (K N₁ N₂) in
abbrev Pt : Type := GA K N₁ × Mat K N₁ N₂

variable (K N₁ N₂ R) in
abbrev Ker : Type := List (Kx N₁ N₂ K) → Set (Mat K N₁ N₂) → R

def pairUp (v : FibreVertex₂ K N₁ × SubspaceFlagVertex K N₂) : Kx N₁ N₂ K where
  g := (v.1.g, v.2.g)
  fl := {x | (x.1, finrank K x.2) ∈ v.1.fl ∧ (x.2 = ⊥ ∨ x.2 = ⊤ ∨ x.2 ∈ v.2.fl)}
  chain x hx y hy _ := by
    have c := ((v.2.chain.insert (a := ⊤) (by simp)).insert (a := ⊥) (by simp)).total (x := x.2) (y := y.2) hx.2 hy.2
    exact (v.1.chain.total hx.1 hy.1).imp (fun h => ⟨h.1, c.elim id fun l => (Submodule.eq_of_le_of_finrank_le l h.2).ge⟩)
      fun h => ⟨h.1, c.symm.elim id fun l => (Submodule.eq_of_le_of_finrank_le l h.2).ge⟩

def forget (v : FibreVertex₂ K N₁ × J) : SubspaceFlagVertex K N₁ := v.1.map id .fst

def Side.Stable (F : CoordSubspace K N₁ × CoordSubspace K N₂) (y : Mat K N₁ N₂) : Prop := ∀ v ∈ S, ∀ x ∈ X.loc F.1 v, y.map (ev v) *ᵥ x ∈ X.loc F.2 v

def Side.mvMat (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (y : Mat K N₁ N₂) : Mat K N₁ N₂ := (X.emb γ.2).val * y * (X.emb γ.1)⁻¹.val

def Side.mv (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (z : Pt N₁ N₂ K) : Pt N₁ N₂ K := (X.emb γ.1 * z.1, X.mvMat γ z.2)

variable (R) in
def Side.orientationGenerator (a₁ : GA K N₁) (a₂ : GA K N₂) : R := eps p X.P R (X.cls a₂ ^ N₁ / X.cls a₁ ^ N₂)

variable (N₁ N₂ R) in
def Side.site : Kron.Site (Kx N₁ N₂ K) (Mat K N₁ N₂) R where
  allowed _ := True
  dom := .univ
  supp s := {y | ∀ F, Shares s F → X.Stable .univ F y}
  sym := Set.range fun γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂ =>
    (Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2)), X.mvMat γ, X.orientationGenerator R (X.emb γ.1) (X.emb γ.2))

abbrev Side.IsKernel (c : Ker N₁ N₂ K R) : Prop := (X.site N₁ N₂ R).IsCocycle (deg K * N₁ * N₂) c

def schwartzTensor {Y : Type} (Q : Type) [TopologicalSpace Q] (𝒮 : Submodule R (Y → W)) : Submodule R (Y × Q → W) :=
  .span R {h | ∃ f ∈ 𝒮, ∃ U, Kron.IsTest .univ U ∧ h = fun z => if z.2 ∈ U then f z.1 else 0}

variable (N₂) in
@[simps] def Side.corr (𝒮 : Submodule R (GA K N₁ → W)) (A : Set (Pos K)) : Sys R (GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (FibreVertex₂ K N₁ × SubspaceFlagVertex K N₂) (Pt N₁ N₂ K → W) where
  act γ := Prod.map (γ.1 • ·) (γ.2 • ·)
  ρ γ h z := X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) • h (X.mv γ⁻¹ z)
  sub _ := schwartzTensor _ 𝒮
  null r := vanish R W (X.alive A (r.map forget) ×ˢ (X.site N₁ N₂ R).supp (r.map pairUp))

def push (c : Ker N₁ N₂ K R) (r : List (FibreVertex₂ K N₁ × SubspaceFlagVertex K N₂)) (h : Pt N₁ N₂ K → W) (a : GA K N₁) : W := integ (c (r.map pairUp)) fun y => h (a, y)

def Side.transfer (g : ℕ) (c : Ker N₁ N₂ K R) (π : J → SubspaceFlagVertex K N₂) (ℓ : J → Pt N₁ N₂ K → Set (GA K N₁)) (η : List (SubspaceFlagVertex K N₁) → (GA K N₁ → W) → M) :
    List J → (Pt N₁ N₂ K → W) → M :=
  (fib K N₁ N₂).pull (dimX K N₁) (X.fund N₁ N₂) ℓ fun r => cup g (fun r => η (r.map forget)) (push c) (r.map (Prod.map id π))

variable (U U₁ U₂ : Subgroup (GA K N)) (Φ : Mat K N N → R) (c : Ker N N K R) (la : (Af K)ˣ → R)

def Side.zetaKernel (f : GA K N → W) (z : Pt N N K) : W := ∑ᶠ x : GA K N ⧸ U₂.map (part Sᶜ),
  if idem S • x.out.val = idem S • (z.2 * z.1.val) then
    (la (X.cls z.1 / X.cls x.out) * X.orientationGenerator R z.1 x.out * Φ (idem Sᶜ • (x.out⁻¹.val * z.2 * z.1.val))) • f x.out else 0

def Side.zetaLattice (j : SubspaceFlagVertex K N) (z : Pt N N K) : Set (GA K N) :=
  {x | ∃ u ∈ U₁, idem S • (z.2 * x.val) = idem S • (X.emb j.g * u).val ∧ part Sᶜ x = part Sᶜ (z.1 * u)}

variable (N K R W) in
abbrev OrdinaryCoefficientSystem : Type := Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W)

def Side.zetaCo (η : List (SubspaceFlagVertex K N) → (GA K N → W) → M) (s : List (SubspaceFlagVertex K N)) (f : GA K N → W) : M :=
  X.transfer (dimX K N) c id (X.zetaLattice S U₁) η s (X.zetaKernel S U₂ Φ la f)

def Side.zetaGen (Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W) : Ψ₂.Ch →ₗ[R] Ψ₁.Ch := Ψ₂.desc (X.zetaCo S U₁ U₂ Φ c la Ψ₁.of)

def stdTest (y : Mat K N₁ N₂) : R := if ∀ i j, y i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K then 1 else 0

def Side.zeta (Ψ : OrdinaryCoefficientSystem N K R W) : Module.End R Ψ.Ch := X.zetaGen S (cong p K N) (cong p K N) stdTest c la Ψ Ψ

def hecke (v : Pl K) (i : ℕ) (Ψ : OrdinaryCoefficientSystem N K R W) : Module.End R Ψ.Ch := Ψ.map Ψ id (heckeP v i)

structure IsClassFn {Y : Type} (la : (Af K)ˣ → Y) : Prop where
  smooth : IsLocallyConstant la
  princ : ∀ x u, la (x * princ u) = la x
  unram : ∀ x u, IsSUnit S u → la (x * part Sᶜ u) = la x

structure Side.IsZetaDatum : Prop where
  lev : IsLev p S
  nil : IsNilpotent (p : R)
  lv₁ : IsLevelSubgroup p U₁
  lv₂ : IsLevelSubgroup p U₂
  smooth : IsLocallyConstant Φ
  compact : HasCompactSupport Φ
  inv : ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ∀ y, Φ (u₂.val * y * u₁.val) = Φ y
  ker : X.IsKernel c
  cls : IsClassFn S la

variable (N R) in
structure Side.Coef where
  W : Type
  [group : AddCommGroup W]
  [module : Module R W]
  π : Submodule R (GA K N → W)
  A : Set (Pos K)
  supp : X.IsSupp S A

attribute [instance] Side.Coef.group Side.Coef.module
variable {X S}

abbrev Side.Coef.sys (C : X.Coef N R S) : OrdinaryCoefficientSystem N K R C.W := X.sys (coef S U C.π) C.A

def IsNat {Ψ₂ Ψ₁ : ∀ C : X.Coef N R S, OrdinaryCoefficientSystem N K R C.W} (T : ∀ C, (Ψ₂ C).Ch →ₗ[R] (Ψ₁ C).Ch) : Prop :=
  ∀ C C' φ, (Ψ₂ C).IsMap (Ψ₂ C') id id (locOp S φ) → (Ψ₁ C).IsMap (Ψ₁ C') id id (locOp S φ) →
    T C' ∘ₗ (Ψ₂ C).map _ id (locOp S φ) = (Ψ₁ C).map _ id (locOp S φ) ∘ₗ T C

def NatHtpy {Ψ₂ Ψ₁ : ∀ C : X.Coef N R S, OrdinaryCoefficientSystem N K R C.W} (T T' : ∀ C, (Ψ₂ C).Ch →ₗ[R] (Ψ₁ C).Ch) : Prop :=
  ∃ H : ∀ C, (Ψ₂ C).Ch →ₗ[R] (Ψ₁ C).Ch, IsNat H ∧ ∀ C, Deg 1 (H C) ∧ ∀ x, T C x - T' C x = d (H C x) + H C (d x)

end ArtinAllFields.Cx
