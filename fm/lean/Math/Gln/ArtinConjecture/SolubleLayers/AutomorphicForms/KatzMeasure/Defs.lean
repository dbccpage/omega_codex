import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
noncomputable section
namespace ArtinSoluble.X.Katz
open Matrix Filter Topology NumberField IsDedekindDomain
open L.Op (AdelicCochain Ker Chain Level IsNeat IsComplexCochain IsAbsoluteCochain IsKer IsClass IsFund Exact cap top low adet eulerAt)
open Z.K (cob padicEmb Witt)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ auxiliaryObject₂ IsLevelK HasWeights₂)
open scoped Classical

abbrev SquareMatrix₂ (N : ℕ) (A : Type) : Type := Matrix (Fin N) (Fin N) A

def ev {N : ℕ} {F : Type} [CommRing F] (ι : ℂ →+* F) (x : SquareMatrix₂ N F) : MvPolynomial (Fin N × Fin N) ℂ →+* F := MvPolynomial.eval₂Hom ι fun i => x i.1 i.2

section
variable {K : Type} [Field K] [NumberField K]

structure CriticalWeight (Φ : Finset (K →+* ℂ)) (N : ℕ) where
  k : (K →+* ℂ) → Fin N → ℤ
  anti : ∀ σ, StrictAnti (k σ)
  crit : ∀ σ i, 1 ≤ k σ i ↔ σ ∈ Φ
  d : (K →+* ℂ) → ℕ
  ξ : ∀ σ, GL (Fin N) ℂ →* SquareMatrix₂ (d σ) ℂ
  hw : ∀ σ, ArtinGalois.Z.IsHighestWeightRep₂ (fun i => k σ i + i.val) (ξ σ)
  poly : ∀ σ, SquareMatrix₂ (d σ) (MvPolynomial (Fin N × Fin N) ℂ)
  ev_poly : ∀ σ (g : GL (Fin N) ℂ), (poly σ).map (ev (.id ℂ) g.val) = if σ ∈ Φ then g.val.det ^ (-(N : ℤ)) • ξ σ g else ξ σ g⁻¹
  deg : (K →+* ℂ) → ℕ
  homog : ∀ σ i j, (poly σ i j).IsHomogeneous (deg σ)
  deg_eq : ∀ σ, (deg σ : ℤ) = if σ ∈ Φ then ∑ i, (k σ i + i.val) - N * N else -∑ i, (k σ i + i.val)

def IsType (Φ : Finset (K →+* ℂ)) : Prop := ∀ σ, σ ∈ Φ ↔ ComplexEmbedding.conjugate σ ∉ Φ

abbrev Fra (Φ : Finset (K →+* ℂ)) (N : ℕ) : Type := GL (Fin N) K → (Φ → SquareMatrix₂ N ℂ) → ℂ

variable {Φ : Finset (K →+* ℂ)} {N : ℕ} {F δ : Type} [Field F] [Fintype δ] [DecidableEq δ]

def gau (t : List (GL (Fin N) K × GL (Fin N) K)) (α : Fra Φ N) : ℂ :=
  Z.K.gauss (fun i => L.Op.metric (.refl _) Φ (t.getD (Fintype.equivFin _ i) 1)) fun z u =>
    ∑ᶠ (l : GL (Fin N) K) (_ : ∀ i, z i = i.1.1 (l.val i.2.1 i.2.2)), α l fun σ => .of fun i j => u (σ, j, i)

namespace CriticalWeight
variable (W : CriticalWeight Φ N)

protected abbrev δ : Type := ∀ σ, Fin (W.d σ)

def tens : (∀ σ, SquareMatrix₂ (W.d σ) F) →* Matrix W.δ W.δ F where
  toFun M := .of fun a b => ∏ σ, M σ (a σ) (b σ)
  map_one' := by ext a b; simp [one_apply, Finset.prod_ite_zero, funext_iff]
  map_mul' M M' := by ext a b; simp [mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

def rep : GL (Fin N) K →* Matrix W.δ W.δ ℂ := W.tens.comp (MonoidHom.pi fun σ => (W.ξ σ).comp (GeneralLinearGroup.map σ))

def padic {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (a : FiniteAdelicGeneralLinear₂ K N) : Matrix W.δ W.δ ℂ_[p] := W.tens fun σ =>
  if σ ∈ Φ then padicEmb ι σ a.val.det ^ N • (W.poly σ).map (ev ι (a.val.map (padicEmb ι σ))) else (W.poly σ).map (ev ι (a⁻¹.val.map (padicEmb ι σ)))
end CriticalWeight

variable (Φ) in
def polynomialWeightFraction (φ : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) (Q : (K →+* ℂ) → MvPolynomial (Fin N × Fin N) ℂ) : Fra Φ N := fun l u =>
  φ (iK K N l).val * ∏ σ, ev (.id ℂ) (if h : σ ∈ Φ then u ⟨σ, h⟩ else l.val.map σ) (Q σ)

def CriticalWeight.theta (W : CriticalWeight Φ N) (φ : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) : Ker K N ℂ W.δ W.δ := fun t a a' => .of fun x y =>
  gau t (polynomialWeightFraction Φ (fun l => φ (a⁻¹.val * l * a'.val)) fun σ => W.poly σ (x σ) (y σ))

def CriticalWeight.gam (W : CriticalWeight Φ N) : ℂ := (2 * Real.pi * Complex.I) ^ low K N * (∏ σ ∈ Φ, ∏ i, (W.k σ i - 1).toNat.factorial : ℕ)

abbrev far : Filter ℂ := atTop.comap Complex.re

def Series (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (φ : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) (η : AdelicCochain K N ℂ δ) (ξ : AdelicCochain K N ℂ δ →ₗ[ℂ] ℂ) (b : ℂ → ℂ) : Prop :=
  ∀ᶠ s in far, HasSum (fun d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U => (adet d.out : ℂ) ^ s * φ d.out.val *
    ξ fun t a => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), η t (a * x.out)) (b s)

variable {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)}

def lev (κ : U →* ℂˣ) : Subgroup (FiniteAdelicGeneralLinear₂ K N) := κ.ker.map U.subtype

structure IsTest (κ : U →* ℂˣ) (φ : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) : Prop where
  smooth : IsLocallyConstant φ
  compact : HasCompactSupport φ
  eqv : ∀ (u : U) x, φ (x * u.1.val) = κ u * φ x ∧ φ (u.1.val * x) = κ u * φ x
  sing : ∀ x, x.det = 0 → φ x = 0

def HasSeries (V : GL (Fin N) K →* Matrix δ δ ℂ) (H : RamanujanSelberg.Pl K → Polynomial ℂ) (κ : U →* ℂˣ) (φ : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) (b : ℂ → ℂ) : Prop :=
  ∀ η, IsClass (IsComplexCochain V (lev κ)) H η → (∀ (u : U) t a, (κ u : ℂ) • η t (a * u) = η t a) →
    ∀ ξ : AdelicCochain K N ℂ δ →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain V (lev κ) θ → ξ (cob θ) = 0) → ∀ F, Series (lev κ) φ η ξ F → F =ᶠ[far] fun s => κ.ker.index * b s * ξ η

def IsTheta (ι : ℂ →+* F) (W : CriticalWeight Φ N) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (φ : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) (z : F) (c : Ker K N F W.δ W.δ) : Prop :=
  ∃ β : Ker K N F W.δ W.δ, β [] = 0 ∧
    (∀ γ γ' t a a', β (t.map ((γ, γ') * ·)) (iK K N γ * a) (iK K N γ' * a') * (W.rep γ).map ι = (W.rep γ').map ι * β t a a') ∧
    (∀ u ∈ U, ∀ u' ∈ U, ∀ t a a', β t (a * u) (a' * u') = β t a a') ∧
    ∀ t a a', t.length = top K N → c t a a' = z • (W.theta φ t a a').map ι + cob β t a a'

structure Model (ι : ℂ →+* F) (W : CriticalWeight Φ N) (L : Level K N F δ) (κ : L.U →* ℂˣ) (H H' : RamanujanSelberg.Pl K → Polynomial ℂ) where
  val : FiniteAdelicGeneralLinear₂ K N → Matrix W.δ δ F
  inv : FiniteAdelicGeneralLinear₂ K N → Matrix δ W.δ F
  val_inv : ∀ a, val a * inv a = 1
  inv_val : ∀ a, inv a * val a = 1
  left : ∀ γ a, val (iK K N γ * a) = (W.rep γ).map ι * val a
  right : ∀ (u : L.U) a, val (a * u) = ι (κ u) • (val a * L.σ u)
  sph : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∃ c : ℂ, H' w = (H w).comp (.C c * .X) ∧
    ∀ j ≤ N, ∀ k ∈ RamanujanSelberg.KO w N, ∀ k' ∈ RamanujanSelberg.KO w N, ∀ a, inv (a * finitePlaceInclusion₂ w (k * RamanujanSelberg.blockScalarDiagonal j ϖ * k')) = ι c ^ j • inv a
end

def Eigen {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} (𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N) (Φ : Finset (K →+* ℂ)) (ε : ℤˣ) : Prop :=
  ∀ (W : CriticalWeight Φ N) U, IsNeat U → (∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N) → ∀ φ, IsTest (1 : U →* ℂˣ) φ →
  ∀ c β, IsAbsoluteCochain W.rep U (top K N) c → IsAbsoluteCochain W.rep U (top K N - 1) β → cob c = 0 →
    (∀ t, ¬ L.Op.Spans (t.map Prod.snd) → c t = 0) → (∀ t, t.length = top K N → c t = W.theta φ t + cob β t) → β [] = 0 →
  ∀ (f : Z.Form) η, HasWeights₂ f K W.k → IsClass (IsComplexCochain W.rep U) (eulerAt K f) η →
  ∀ ξ : AdelicCochain K N ℂ W.δ →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain W.rep U θ → ξ (cob θ) = 0) →
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Series U φ η ξ F ∧ ξ (cap (𝔣 U) c η) = (ε : ℤ) * W.gam * F 0

end ArtinSoluble.X.Katz
