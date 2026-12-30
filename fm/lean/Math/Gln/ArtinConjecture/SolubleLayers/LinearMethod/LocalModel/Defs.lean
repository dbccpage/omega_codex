import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Loc
open C.Rec
variable {p : ℕ} [Fact p.Prime]

structure Model (𝔈 : Curve p) (K : PField p) where
  le : Q2 p ≤ K
  m : ℕ
  b : Fin (m + 1) → K
  repr : K ≃ₗ[ℚ_[p]] Fin (m + 1) → Q2 p
  sum_repr : ∀ k, ∑ i, IntermediateField.inclusion le (repr k i) * b i = k
  emb : Bool × Fin (m + 1) ≃ Emb p K
  side_emb : ∀ s i, side (emb (s, i)) = s

attribute [simp] Model.side_emb

variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

instance : DecidableEq (Emb p K) := fun _ _ => Classical.propDecidable _

def embIn (R : Type) [CommRing R] [Algebra (PadicAlgCl p) R] (σ : Emb p K) : K →+* R :=
  (algebraMap (PadicAlgCl p) R).comp σ.toRingHom

def cEmb (σ : Emb p K) : C.Rec.Emb p K := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp σ

def Weight.IsBasic (W : Basic) (𝒱 : Weight W.N) : Prop := ∀ i, 𝒱.wt i = W.wt i.rev

def integerWeights (χ : Kˣ →ₜ* ℂ_[p]ˣ) (σ : Emb p K) : ℤ := Function.invFun (Int.cast : ℤ → ℂ_[p]) (wt χ σ)

def IsAlg (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Prop := ∀ σ : Emb p K, wt χ σ = (integerWeights χ σ : ℂ_[p])

def algHom (k : Emb p K → ℤ) : Kˣ →ₜ* ℂ_[p]ˣ :=
  ∏ σ : Emb p K, (⟨Units.map (embIn ℂ_[p] σ).toMonoidHom,
    Continuous.units_map _ (cEmb σ).toLinearMap.continuous_of_finiteDimensional⟩ : Kˣ →ₜ* ℂ_[p]ˣ) ^ k σ

def sm (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Kˣ →ₜ* ℂ_[p]ˣ := χ / algHom (integerWeights χ)

variable (K) in
abbrev Weight.End (𝒱 : Weight N) (R : Type) : Type := Matrix (Emb p K → 𝒱.d) (Emb p K → 𝒱.d) R

abbrev Weight.loc {R : Type} [CommRing R] [Algebra (PadicAlgCl p) R] [TopologicalSpace R] (𝒱 : Weight N) (χ : Kˣ →ₜ* Rˣ) :
    GL (Fin N) K →* 𝒱.End K R := 𝒱.twist (embIn R) χ.toMonoidHom

structure IsCc {G R : Type} [TopologicalSpace G] [Zero R] (Φ : G → R) : Prop where
  smooth : IsLocallyConstant Φ
  compact : HasCompactSupport Φ

def ext0 {A R : Type} [Monoid A] [Zero R] (Φ : Aˣ → R) : A → R := Function.extend Units.val Φ 0

def nebentypusIndicator {G R : Type} [Group G] [MonoidWithZero R] (J : Subgroup G) (ϰ : J →* Rˣ) : G → R :=
  Function.extend Subtype.val (fun g : J => ((ϰ g)⁻¹ : Rˣ)) 0

namespace Model
variable (F : Model 𝔈 K)

abbrev a : ℕ := F.m + 1

structure PosOn (s : Bool) (𝒱 : Weight N) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Prop where
  isAlg : IsAlg χ
  pos : ∀ i, 1 ≤ 𝒱.low + integerWeights χ (F.emb (s, i))

def l (σ : Emb p K) (x : Fin F.a → 𝔈.X) : ℂ_[p] := ∑ i, embIn ℂ_[p] σ (F.b i) * 𝔈.q (side σ) (x i)

abbrev Idx (N : ℕ) : Type := Fin F.a × Fin N × Fin N

def coord (s : Bool) (σ : Emb p K) (x : F.Idx N → 𝔈.X) : Matrix (Fin N) (Fin N) ℂ_[p] :=
  .of fun r c => 𝔈.per s (side σ) * F.l σ fun i => x (i, r, c)

def vec (k : Matrix (Fin N) (Fin N) K) : F.Idx N → Q2 p := fun i => F.repr (k i.2.1 i.2.2) i.1

def pt (s : Bool) (k : Matrix (Fin N) (Fin N) K) : F.Idx N → 𝔈.X := 𝔈.pt s (F.vec k)

def mulMat (g h : Matrix (Fin N) (Fin N) K) : Matrix (F.Idx N) (F.Idx N) (Q2 p) :=
  .of fun i i' => F.repr (g i.2.1 i'.2.1 * F.b i'.1 * h i'.2.2 i.2.2) i.1

def pull (g h : GL (Fin N) K) : M p (F.Idx N) →L[ℂ_[p]] M p (F.Idx N) := 𝔈.pull (F.mulMat g.1 h.1)

def act {V : Type} [AddCommGroup V] [Module (Z2 p) V] [TopologicalSpace V] (g h : GL (Fin N) K)
    (α : Pole p (F.Idx N) → V) : Pole p (F.Idx N) → V := 𝔈.op (F.mulMat g.1 h.1) α

structure IsTest {A : Type} [Ring A] [Module (Z2 p) A] [TopologicalSpace A] (J : Subgroup (GL (Fin N) K)) (σ : J → A)
    (α : Pole p (F.Idx N) → A) : Prop where
  null : Null α
  act : ∀ (g h : J) a, σ h * F.act g.1 h.1 α a * σ g = α a

def cls (s : Bool) (Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]) (g : (F.Idx N → 𝔈.X) → ℂ_[p]) :
    MvPolynomial (F.Idx N) ℂ_[p] →ₗ[ℂ_[p]] M p (F.Idx N) :=
  (𝔈.disc (F.Idx N)).dfrac (fun i x => F.coord s (F.emb (s, i.1)) x i.2.1 i.2.2) (F.pt s) Ψ g

def num (s : Bool) (f : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (k : Emb p K → ℤ) (x : F.Idx N → 𝔈.X) : ℂ_[p] :=
  ∏ i, (f (F.emb (!s, i))).eval (fun e => (F.coord s (F.emb (!s, i)) x)⁻¹ e.1 e.2) *
    (F.coord s (F.emb (!s, i)) x).det ^ (-k (F.emb (!s, i)))

def weightDetPolynomial (s : Bool) (f : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (k : Emb p K → ℤ) : MvPolynomial (F.Idx N) ℂ_[p] :=
  ∏ i, MvPolynomial.rename (fun e : Fin N × Fin N => (i, e.2, e.1))
    (f (F.emb (s, i)) * (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ_[p]).det ^ (k (F.emb (s, i)) - N).toNat)

def pol (s : Bool) (Φ : GL (Fin N) K → ℂ_[p]) (f : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (k : Emb p K → ℤ) :
    M p (F.Idx N) := F.cls s (ext0 Φ) (F.num s f k) (F.weightDetPolynomial s f k)

def tM (s : Bool) (𝒱 : Weight N) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (Φ : GL (Fin N) K → ℂ_[p]) (u v : Emb p K → 𝒱.d) : M p (F.Idx N) :=
  F.pol s (fun g => Φ g / sm χ g.det) (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) fun σ => integerWeights χ σ + 𝒱.shift

def t (s : Bool) (𝒱 : Weight N) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (Φ : GL (Fin N) K → ℂ_[p]) (a : Pole p (F.Idx N)) : 𝒱.End K ℂ_[p] :=
  .of fun u v => F.tM s 𝒱 χ Φ u v a

def tA {R : Type} [CommRing R] [Algebra ℂ_[p] R] (s : Bool) (𝒱 : Weight N) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (Φ : GL (Fin N) K → R)
    (a : Pole p (F.Idx N)) : 𝒱.End K R := ∑ᶠ r : R, (F.t s 𝒱 χ (Set.indicator (Φ ⁻¹' {r}) 1) a).map (· • r)

end Model

def scalePole {ι : Type} (l : ℤ) (a : Pole p ι) : Pole p ι :=
  ⟨fun i => ppow p l * a.e i, fun i =>
    mul_pos (α := ℚ) (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) l) (a.pos i)⟩

def dilate {ι V : Type} (n : ℤ) (α : Pole p ι → V) (a : Pole p ι) : V := α (scalePole (-(2 * n)) a)

end ArtinSoluble.L.Loc
