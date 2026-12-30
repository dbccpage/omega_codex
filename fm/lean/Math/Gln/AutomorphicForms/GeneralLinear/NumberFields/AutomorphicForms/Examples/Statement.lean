import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Statement
import Gln.GaussianModel.Foundations.Statement.EllipticCurves

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open FiniteCoverTheory.Statement (IsMaassEigenform IsHolomorphicEigenform)
open GaussianCohomology.Weil (SmoothEquations)
open scoped MatrixGroups Classical

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

open Polynomial in
def two (t d : ℂ) : Multiset ℂ := (X ^ 2 - C t * X + C d).roots
abbrev nm {K : Type} [Field K] [NumberField K] (v : Pl K) : ℕ := Ideal.absNorm v.asIdeal
abbrev rt (n : ℕ) : ℂ := (√(n : ℝ) : ℝ)

section
variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (s : ℂ)
structure IsAdelisation (k : ℤ) (f : ℍ → ℂ) (φ : G ℚ 2 → ℂ) : Prop where
  cusp : RamanujanSelberg.IsCuspForm φ
  real (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) (g : GL (Fin 2) ℝ) : 0 < g.val.det →
    φ (infinitePlaceEmbedding w e g) = f (g • UpperHalfPlane.I) * (((√g.val.det : ℝ) : ℂ) / ((g.val 1 0 : ℝ) * I + (g.val 1 1 : ℝ))) ^ k
  rot (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) : k = 0 → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding w e) φ
  sat (v : Pl ℚ) (a) : ¬nm v ∣ N → (Sat v φ a ↔ a = two (b (nm v)) (χ (nm v)))
  inf (τ : ℚ →+* ℂ) (l) : RamanujanSelberg.HasInfinitesimalCharacter τ φ l ↔ l = {s, -s}
def IsMaass (ψ : GL (Fin 2) ℝ → ℂ) : Prop := IsMaassCuspFormGammaZero (n := 1) χ {s, -s} ψ ∧ LapFn N (1 / 4 - s ^ 2) ψ ∧
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ c : ℕ → ℂ, (∀ j, HeckeEigen (n := 1) χ (p ^ j) ψ (c j)) ∧ IsInverseEulerSeries c (two (b p) (χ p))
end

structure AutomorphicFormDictionary : Prop where
  holomorphic : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (k : ℤ) (f : CuspForm (Gamma1 N) k) a, IsHolomorphicEigenform χ f a →
    ∃ φ, IsAdelisation χ (fun p => a p / rt p ^ (k - 1)) ((k - 1) / 2) k f φ
  maass : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (s : ℂ) f a, IsMaassEigenform χ (1 / 4 - s ^ 2) f a →
    (∃ φ, IsAdelisation χ a s 0 f φ) ∧ IsMaass χ a s fun g => f (g • UpperHalfPlane.I)

def tau (n : ℕ) : ℂ := (qExpansion 1 ModularForm.discriminant).coeff n
def normalisedTau (n : ℕ) : ℂ := tau n / rt n ^ 11
def delta (v : Pl ℚ) : Multiset ℂ := two (normalisedTau (nm v)) 1

structure Forms : Prop where
  discriminant : ∃ φ, IsAdelisation (1 : DirichletCharacter ℂ 1) normalisedTau (11 / 2) 12 ModularForm.discriminant φ
  generic : ∃ π : ModelCorollaries.Statement.CuspFormAnyRank ℚ, π.params =ᶠ[cofinite] delta ∧ Link.ST.Fourth π.params ∧ Link.ST.Spread π.params
  weightOne : ∃ χ : DirichletCharacter ℂ 144, ∃ b φ, IsAdelisation χ b 0 1 (fun z => ModularForm.eta (12 * z) ^ 2) φ
  maass : ∃ b s f φ, IsAdelisation (1 : DirichletCharacter ℂ 1) b s 0 f φ ∧ IsMaass (1 : DirichletCharacter ℂ 1) b s fun g => f (g • UpperHalfPlane.I)
  every (K : Type) [Field K] [NumberField K] : ∀ n ≥ 1, ∃ f : RamanujanSelberg.Form K, f.n = n ∧ Eigen f ∧ ∀ τ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l
  sharp (v : Pl ℚ) : ∃ (ψ : G ℚ 2 → ℂ) (c : ℂ), RamanujanSelberg.IsCuspForm ψ ∧ IsUOperatorEigenfunction v 1 ψ c ∧ ‖c‖ = √(q v)
  constant (v : Pl ℚ) (τ : ℚ →+* ℂ) : let φ : G ℚ 2 → ℂ := fun _ => 1
    ¬RamanujanSelberg.IsCuspForm φ ∧ Sat v φ {rt (nm v), (rt (nm v))⁻¹} ∧ RamanujanSelberg.HasInfinitesimalCharacter τ φ {1 / 2, -(1 / 2)} ∧ ¬HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) φ ∧
      ∀ (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ), ¬HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w e) φ

structure RamanujanDeltaProperties : Prop where
  value : tau 2 = -24
  deligne (n : ℕ) : ‖tau n‖ ≤ n.divisors.card * √(n : ℝ) ^ 11
  riemann (s : ℂ) : ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s = 0 → s.re = 6
  satoTate : Link.ST.Circles (fun (_ : Unit) (v : Pl ℚ) => normalisedTau (nm v)) True

def cubic {R : Type} [CommRing R] (W : WeierstrassCurve R) : Set (MvPolynomial (Fin 3) R) := {W.toProjective.polynomial}
def weierstrassFrobeniusTrace {F : Type} [CommRing F] (W : WeierstrassCurve F) : ℤ := Nat.card F - Nat.card {P : F × F // W.toAffine.Equation P.1 P.2}
def weil (a : ℤ) (Q : ℕ) : ℕ → Multiset ℂ | 0 => {1} | 1 => two a Q | 2 => {(Q : ℂ)} | _ => 0

structure Curves : Prop where
  places (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve (𝓞 K)) : W.Δ ≠ 0 → SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' cubic W) 1 ∧
    ∀ v : Pl K, W.Δ ∉ v.asIdeal → Link.CountsAt K 1 (cubic W) v (weil (weierstrassFrobeniusTrace (W.map (Ideal.Quotient.mk v.asIdeal))) (nm v))
  primes (W : WeierstrassCurve ℤ) : W.Δ ≠ 0 → (∃ X : GaussianVarieties.Factor, X.d = 1 ∧ X.c = 1 ∧ HEq X.eqs (cubic W)) ∧
    Link.Counts 1 1 (cubic W) (W.Δ.natAbs + 1) fun j p => weil (weierstrassFrobeniusTrace (W.map (Int.castRingHom (ZMod p)))) p j
  first : (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℤ).Δ = -496 ∧ weierstrassFrobeniusTrace (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve (ZMod 5)) = -3

def Examples : Prop := AutomorphicFormDictionary ∧ Forms ∧ RamanujanDeltaProperties ∧ Curves

def ofCurve {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) (v : Pl K) : Multiset ℂ := two (GaussianFoundations.EllipticCurves.trace E v / rt (nm v)) 1
def Elliptic : Prop := ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Link.IsAutomorphic (ofCurve E) ∧ MainTheorems₃.IsMotivicForm 1 (ofCurve E) ∧
  (∃ Y : RealIsobaricSum K, Local.Has Y (ofCurve E) ∧ Y.rank = 2 ∧ ∀ τ, Y.HasIsobaricInfinitesimalCharacter τ {1 / 2, -(1 / 2)}) ∧
  (Nonempty (K →+* ℝ) → ∃ φ : G K 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ᶠ v in cofinite, Sat v φ (ofCurve E v)) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {1 / 2, -(1 / 2)})

def Modularity : Prop := ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ N > 0, ∃ f : CuspForm (Gamma0 N) 2, (qExpansion 1 f).coeff 1 = 1 ∧
  ∀ᶠ p : ℕ in atTop, p.Prime → (qExpansion 1 f).coeff p = weierstrassFrobeniusTrace (W.map (Int.castRingHom (ZMod p))) ∧ ∀ z : ℍ,
    p * f (ofComplex (p * z)) + (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) / p = (qExpansion 1 f).coeff p * f z
def Quarter : Prop := ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ b ψ, IsMaass χ b 0 ψ
def QuarterAndConditionalExamples : Prop := Quarter ∧ (MainTheorems₃.Result → (MainTheorems₃.Varieties → Modularity) ∧ ∀ m ≥ 1, ∃ f : RamanujanSelberg.Form ℚ, f.n = m + 1 ∧ ∀ᶠ v in cofinite, Sat v f.φ (ClassicalNewforms.sym m (delta v)))

end GeneralLinearForms.Examples₂
