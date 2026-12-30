import Gln.AnabelianGeometry.CoveringTowers.Forms.Types
import Gln.AnabelianGeometry.ReciprocityLaw.Statement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open NumberField Filter

open scoped Pointwise

variable (K : Type) [Field K] [NumberField K]

abbrev galoisGroup : ProfiniteGrp := .of (AnabelianReciprocityLaw.GaloisGroup K)

variable {K} {p g k : ℕ} [Fact p.Prime]

def fieldOf (H : OpenSubgroup (galoisGroup K)) : IntermediateField K (AlgebraicClosure K) :=
  .fixedField H.toSubgroup

instance instFiniteDimensionalSubtypeAlgebraicClosureMemIntermediateFieldFieldOf (H : OpenSubgroup (galoisGroup K)) : FiniteDimensional K (fieldOf H) :=
  (InfiniteGalois.isOpen_iff_finite _).1 <| Subgroup.isOpen_mono
    ((IntermediateField.le_iff_le H.toSubgroup _).1 le_rfl) H.isOpen

instance instNumberFieldSubtypeAlgebraicClosureMemIntermediateFieldFieldOf (H : OpenSubgroup (galoisGroup K)) : NumberField (fieldOf H) := .of_module_finite K _

def FullRepresentation.IsCyclotomic (ρ : FullRepresentation p g (galoisGroup K)) : Prop :=
  ∀ σ : AnabelianReciprocityLaw.GaloisGroup K, ρ.multiplier σ = cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv

def AtAlmostAllFrobenius (X : Level p g k (galoisGroup K))
    (P : AnabelianReciprocityLaw.Place K → Ideal (𝓞 (AlgebraicClosure K)) → X.group → Prop) : Prop :=
  ∀ᶠ v : AnabelianReciprocityLaw.Place K in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime →
    𝔓.LiesOver v.asIdeal → ∀ e : X.group,
      (∀ x : 𝓞 (AlgebraicClosure K), X.proj e • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → P v 𝔓 e

def heckeEigenvalue {H : OpenSubgroup (galoisGroup K)} (π : List (AbelianCuspForms.WeightForm (fieldOf H)))
    (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) : ℂ :=
  ∑ᶠ (w : AnabelianReciprocityLaw.Place (fieldOf H)) (_ : 𝔓.LiesOver w.asIdeal),
    √(w.asIdeal.absNorm : ℝ) * (π.map fun f => (f.α w).sum).sum

structure Form (X : Level p g k (galoisGroup K)) where
  system : ArtinSystem p X
  component (i : system.index) : List (AbelianCuspForms.WeightForm (fieldOf (system.type i).base))
  rank : ∀ i, ¬ (system.type i).IsTrivialOn X.kernel →
    ((component i).map (·.f.n)).sum = (2 * g - 2) * (system.type i).dim

variable (ι : PadicAlgCl p ≃+* ℂ) (ρ : FullRepresentation p g (galoisGroup K))

namespace Form

variable {X : Level p g k (galoisGroup K)} (π : Form X)

def trace (N : Subgroup X.group) (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) : X.group → PadicAlgCl p :=
  π.system.sum N fun i (γ : AnabelianReciprocityLaw.GaloisGroup K) => ι.symm (heckeEigenvalue (π.component i) (γ⁻¹ • 𝔓))

structure IsEigenform : Prop where
  base : AtAlmostAllFrobenius X fun _ 𝔓 e =>
    π.trace ι X.kernel 𝔓 e = algebraMap ℚ_[p] _ ((ρ.hom (X.proj e)).trace : ℤ_[p])
  central : k = 1 → π.system.IsSplit ∧ ∀ i, ¬ (π.system.type i).IsTrivialOn X.kernel →
    ∀ᶠ w in cofinite, ((π.component i).map fun f => (f.α w).prod).prod = 1
  abelian : 2 ≤ k → ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → derived X.kernel 1 ≤ N →
    AtAlmostAllFrobenius X fun _ 𝔓 e => π.trace ι N 𝔓 e = homologyTrace p N e
  integral : ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    AtAlmostAllFrobenius X fun v 𝔓 e => ∃ a : ℤ_[p], (π.trace ι N 𝔓 e - 1 - v.asIdeal.absNorm) /
      Nat.card ↥(X.kernel.map (QuotientGroup.mk' N) ⊓ .centralizer {(e : X.group ⧸ N)}) =
        algebraMap ℚ_[p] _ a

def Matches (V : Family p X.group) : Prop :=
  ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    AtAlmostAllFrobenius X fun _ 𝔓 e => π.trace ι N 𝔓 e = V N e

def MatchesUpToTwist (W : Family p X.group) : Prop :=
  (∃ V, IsIntegralFamily ρ X V ∧ π.Matches ι V ∧ IsGenericTwist X V W) ∧ (k = 1 → π.Matches ι W)

def IsExtendedBy {k' : ℕ} {X' : Level p g k' (galoisGroup K)} (π' : Form X') (f : X'.Surjection X) :
    Prop :=
  ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → AtAlmostAllFrobenius X' fun _ 𝔓 e =>
    π'.trace ι (N.comap f.hom.toMonoidHom) 𝔓 e = π.trace ι N 𝔓 (f.hom e)

end Form

structure FormTower where
  chain : Chain p g (galoisGroup K)
  liesOver : (chain.level 0).LiesOver ρ
  form (k : ℕ) : Form (chain.level k)
  isEigenform : ∀ k, (form k).IsEigenform ι ρ
  produces : ∀ k, (form k).MatchesUpToTwist ι ρ ((chain.down k).family p)
  isExtendedBy : ∀ k, (form k).IsExtendedBy ι (form (k + 1)) (chain.down k)

variable {ι ρ}

def FormTower.IsNormalised (T : FormTower ι ρ) : Prop :=
  ∀ k, (T.form k).Matches ι ((T.chain.down k).family p)

def FormTower.Isomorphic (T T' : FormTower ι ρ) : Prop :=
  ∃ f : ∀ k, (T'.chain.level k).Surjection (T.chain.level k), ∀ k, Function.Injective (f k).hom ∧
    (∀ y, (T.chain.down k).hom ((f (k + 1)).hom y) = (f k).hom ((T'.chain.down k).hom y)) ∧
    (T.form k).IsExtendedBy ι (T'.form k) (f k)

abbrev Extension.toLaw {Δ : Type} [Group Δ] [TopologicalSpace Δ] (X : Extension Δ (galoisGroup K)) :
    AnabelianReciprocityLaw.Extension K where
  E := X.group
  proj := X.proj.toMonoidHom
  continuous := X.proj.continuous
  surjective := X.proj_surjective
  cuspGroups := ∅

def Lift.HasWeilLayers {X : Level p g k (galoisGroup K)} (L : Lift X) : Prop :=
  ∀ (Y : L.level.toLaw.Level) (V : Y.Layer p), L.down.hom.toMonoidHom.ker ≤ Y.R.toSubgroup →
    AnabelianReciprocityLaw.HasWeilNumbers V.ρ

variable (K p g) in
abbrev GaloisAction := Extension (SurfaceGroup p g) (galoisGroup K)

namespace GaloisAction

variable (Φ : GaloisAction K p g)

def HasWeilLayers : Prop := ∀ (Y : Φ.toLaw.Level) (V : Y.Layer p), AnabelianReciprocityLaw.HasWeilNumbers V.ρ

variable (ρ) in
def HasUnimodularFamily : Prop :=
  ∃ (X : Level p g 1 (galoisGroup K)) (f : Φ.Surjection X), IsUnimodular ρ X (f.family p)

def IsLimit (T : FormTower ι ρ) : Prop := Nonempty (T.chain.Cone Φ)

def Isomorphic (Φ' : GaloisAction K p g) : Prop :=
  ∃ f : Φ'.Surjection Φ, Function.Injective f.hom

def IsQuotient (Y : AnabelianReciprocityLaw.Extension K) : Prop :=
  ∃ f : Y.E →ₜ* Φ.group, Function.Surjective f ∧ ∀ y, Φ.proj (f y) = Y.proj y

end GaloisAction

def EigenformTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g k : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (X : Level p g k (galoisGroup K)) (π : Form X),
    2 ≤ g → 4 * g - 1 ≤ p → 1 ≤ k → ρ.IsCyclotomic → X.LiesOver ρ → π.IsEigenform ι ρ →
    (∃ L : Lift X, π.MatchesUpToTwist ι ρ L.family ∧
      ∀ L' : Lift X, π.MatchesUpToTwist ι ρ L'.family → L.Isomorphic L') ∧
    (∀ U : Cover X, Generically U.subgroup fun χ =>
      ∀ i, (π.system.type i).Contains χ → (π.component i).length = 1) ∧
    (k = 1 → ∀ i, ¬ (π.system.type i).IsTrivialOn X.kernel → (π.component i).length = 1)

def AutomorphyTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ (X : Level p g 1 (galoisGroup K)) (L : Lift X), X.LiesOver ρ →
      ((∃ π : Form X, π.IsEigenform ι ρ ∧ π.Matches ι L.family) ↔
        IsUnimodular ρ X L.family ∧ L.HasWeilLayers)) ∧
    ∀ (k : ℕ) (X : Level p g k (galoisGroup K)) (L : Lift X), 2 ≤ k → X.LiesOver ρ →
      ((∃ π : Form X, π.IsEigenform ι ρ ∧ π.Matches ι L.family) ↔ L.HasWeilLayers)

def DeterminationTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (T T' : FormTower ι ρ),
    2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∃ f : (T'.chain.level 0).Surjection (T.chain.level 0), Function.Injective f.hom) ∧
    ∀ (k : ℕ) (f : (T'.chain.level k).Surjection (T.chain.level k)), Function.Injective f.hom →
      (T.form k).IsExtendedBy ι (T'.form k) f →
      ∃ f' : (T'.chain.level (k + 1)).Surjection (T.chain.level (k + 1)), Function.Injective f'.hom ∧
        ∀ y, (T.chain.down k).hom (f'.hom y) = f.hom ((T'.chain.down k).hom y)

def TowerTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, ∃ (Φ : GaloisAction K p g) (c : T.chain.Cone Φ), Φ.LiesOver ρ ∧
      ∀ k, (T.form k).MatchesUpToTwist ι ρ ((c.toLevel k).family p)) ∧
    (∀ Φ : GaloisAction K p g, (∃ T : FormTower ι ρ, T.IsNormalised ∧ Φ.IsLimit T) ↔
      Φ.LiesOver ρ ∧ Φ.HasUnimodularFamily ρ ∧ Φ.HasWeilLayers) ∧
    ∀ (T T' : FormTower ι ρ) (Φ Φ' : GaloisAction K p g), T.IsNormalised → T'.IsNormalised →
      Φ.IsLimit T → Φ'.IsLimit T' → (T.Isomorphic T' ↔ Φ.Isomorphic Φ')

def CurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (Y : AnabelianReciprocityLaw.Extension K),
    2 ≤ g → 4 * g - 1 ≤ p → Y.HasType g 0 → Y.IsCurve →
    (∃ Φ : GaloisAction K p g, Φ.IsQuotient Y) ∧
    ∀ (Φ : GaloisAction K p g) (ι : PadicAlgCl p ≃+* ℂ) (ρ : FullRepresentation p g (galoisGroup K)),
      Φ.IsQuotient Y → ρ.IsCyclotomic → Φ.LiesOver ρ →
      ∃ T : FormTower ι ρ, T.IsNormalised ∧ Φ.IsLimit T

end MainClauses.AnabelianReciprocity.Tower
