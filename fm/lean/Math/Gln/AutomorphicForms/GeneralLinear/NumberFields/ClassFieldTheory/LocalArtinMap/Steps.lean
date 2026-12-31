import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.HeckeCharacters

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
def system (χ : (Ad K)ˣ →* ℂ) : Sys K := ch fun u => Classical.epsilon (IsUnramifiedWithValueAt χ u)
structure LawsAt (R : Family) (t : K →+* PadicAlgCl p) : Prop where
  deg v : PlaceOf t v → Deg t v
  hecke (χ : (Ad K)ˣ →* ℂ) : IsChar χ → IsWeaklyAutomorphic (system χ)
  congr (γ δ : Sys K) : IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → γ =ᶠ[cofinite] δ → R t δ = R t γ
  good (Y : RealIsobaricSum K) γ v a : Has Y γ → IsGoodFieldOrRankOne γ → PlaceOf t v → Y.HasIsobaricSatakeParameters v a → Unr t v (R t γ) a
  mul (γ δ : Sys K) : IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → IsGoodFieldOrRankOne γ → IsGoodFieldOrRankOne δ → R t (fun u => ten (γ u) (δ u)) = R t γ * R t δ
  bar (γ : Sys K) : IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → IsWeaklyAutomorphic (cj γ) ∧ R t (cj γ) = star (R t γ)
  moved (γ : Sys K) (h g : LG p) : IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → R (move h.1 t) γ (h * g * h⁻¹) = R t γ g
  sum (Y : RealIsobaricSum K) γ : GoodField K → Has Y γ → R t γ = ∑ i, R t (FunctorialLifts₂.sat (Y.f i))
  galois (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (l : Gal(N/K) →* ℂ) : ∃ χ, Corresponds l χ ∧
    ∀ (e : N →+* PadicAlgCl p) g (σ : Gal(N/K)), e.comp (algebraMap K N) = t → Twisted.ActsAs₂ e g σ → R t (system χ) g = l σ
def Laws (R : Family) : Prop := GoodFieldModel.IsRecOnAdmissible R ∧ ∃ A : Twisted.ArchFamily, ∀ (K : Type) [Field K] [NumberField K], 
  (GoodField K → GoodFieldModel.LocalAt K R A ∧ ∀ [AdeleTopologyProperties K] [AdeleTopologyProperties ℚ], EpsilonFactors₂.All K ∧ EpsilonFactors₂.Twist K ∧ EpsilonFactors₂.Inductive K) ∧
  (∀ v : Pl K, ∃ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v) ∧ ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), LawsAt R t
def Gives (R : Family) (t : K →+* PadicAlgCl p) (v : Pl K) (a : Weil t →ₜ* (kv v)ˣ) : Prop := ∀ χ (w : Weil t) c, IsChar χ → R t (system χ) (w.1, c) = cu χ v (a w)

def St_laws : Prop := ∃ R : Family, Laws R
variable (K)
def St_fields : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), (Weil t).FiniteIndex ∧ (∀ t' v, PlaceOf t v → (PlaceOf t' v ↔ ∃ w, move w t = t')) ∧ ∀ H ≤ Weil t,
  (IsOpen (H : Set (WeilGroup p)) → H.FiniteIndex →
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois K N) (e : N →+* PadicAlgCl p), e.comp (algebraMap K N) = t ∧ Weil e ≤ H) ∧
  ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (e : N →+* PadicAlgCl p), e.comp (algebraMap K N) = t → Weil e ≤ H →
    ∃ E : IntermediateField K N, Weil (e.comp (algebraMap E N)) = H ∧ ∃ s : H →* Gal(N/E), Function.Surjective s ∧ ∀ w x, e (s w x) = w.1 • e x
def St_grunwald : Prop := (∀ (S : Finset (Pl K)) (ξ : ∀ u : Pl K, (kv u)ˣ →ₜ* Circle), (∀ u ∈ S, IsOfFinOrder (ξ u)) →
    ∃ χ, IsChar χ ∧ IsOpen {x | χ x = 1} ∧ ∀ u ∈ S, ∀ x, cu χ u x = ξ u x) ∧
  ∀ (v : Pl K) (ξ : (kv v)ˣ →ₜ* Circle), (∃ χ, IsChar χ ∧ ∀ x, cu χ v x = ξ x) ∧
    ∃ (ξ₀ : (kv v)ˣ →ₜ* Circle) (y : ℝ), IsOfFinOrder ξ₀ ∧ ∀ x, (ξ x : ℂ) = ξ₀ x * (‖x.val‖ : ℂ) ^ (y * I)
def Always (P : Family → ∀ {p : Nat.Primes}, (K →+* PadicAlgCl p) → Pl K → Prop) : Prop :=
  ∀ (R : Family) (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, Laws R → PlaceOf t v → P R t v
def St_artin : Prop := Always K fun R p t v => (∃ a, Gives R t v a ∧ Function.Surjective a ∧ ∀ w, ‖(a w).val‖ = ((p : ℕ) : ℝ) ^ (-WeilGroup.deg w.1)) ∧
  ∀ χ : (Ad K)ˣ →* ℂ, IsChar χ → lr (system χ) v = if ∃ e, IsUnramifiedWithValueAt χ v e then system χ v else 0
def St_unique : Prop := Always K fun R _ t v => ∀ a, Gives R t v a → ∀ a', IsArtinMap t v a' ↔ a' = a
def St_onto : Prop := ClassField K
def St_compatible : Prop := ∀ R : Family, GoodField K → GoodFieldModel.IsRecAt K R → Compatible K R
def St_shift [AdeleTopologyProperties K] : Prop := GoodField K → Always K fun R _ t v => ∀ Y γ D (y : ℝ), Has Y γ → IsDif D → ∃ Y' γ', Has Y' γ' ∧
  onWeil t (R t γ') = onWeil t (R t γ) * normPow t y ∧ lr γ' v = (lr γ v).map (· * qs v (y * I)) ∧ EpsilonFactors₂.root Y' v = Pairs.epsilon Y D v (1 / 2 + y * I)

end GeneralLinearForms.Deligne
