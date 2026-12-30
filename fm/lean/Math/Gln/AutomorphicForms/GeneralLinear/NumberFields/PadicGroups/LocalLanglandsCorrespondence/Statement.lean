import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Statement

open NumberField Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {v : Pl K} {v' : Pl K'} {n : ℕ} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {t' : K' →+* PadicAlgCl p}
def toWeil (g : CompletionLanglandsSubgroup t) : Weil t := ⟨g.1.1, g.2⟩
def Irr.IsContragredient (π π' : Irr v n) : Prop := ∃ b : π.V →ₗ[ℂ] π'.V →ₗ[ℂ] ℂ, b ≠ 0 ∧ ∀ g x y, b (π.ρ g x) (π'.ρ g y) = b x y
def KeepsDeterminants (a : Weil t →ₜ* (kv v)ˣ) (par : Map v t) : Prop := ∀ n (π : Irr v n) (r : CompletionLanglandsSubgroup t →* Matrix (Fin n) (Fin n) ℂ), (∀ g, (r g).trace = par π g) →
  ∀ g, π.ρ (blockScalarDiagonal n (a (toWeil g))) = (r g).det • 1
def KeepsTwists (a : Weil t →ₜ* (kv v)ˣ) (par : Map v t) : Prop := ∀ n (π π' : Irr v n) (χ : (kv v)ˣ →ₜ* ℂ) g, π.Twist π' χ → par π' g = χ (a (toWeil g)) * par π g
def KeepsDuals (par : Map v t) : Prop := ∀ n (π π' : Irr v n), π.IsContragredient π' ↔ ∀ g, par π' g = par π g⁻¹
def KeepsFactors (ε : Constants) (par : Map v t) (n m : ℕ) : Prop := ∀ (le : m ≤ n) (π : Irr v n) (π' : Irr v m) μ ψ ϖ, IsStandard μ ψ → Unif v ϖ → π.Tempered → π'.Tempered →
  ∃ (e : ℂ) (β : Multiset ℂ), ∃ P ∈ laurent v, π'.ρ (-1) = e • 1 ∧ Roots v (par π * par π') β ∧
    (∀ y : ℝ, P (1 / 2 + y * I) = Deligne.factor ε t v (Function.extend Subtype.val (par π * par π') 0) β y) ∧
    Pairs.HasFactors μ ψ ϖ le (Pairs.rankinSelbergData (Pairs.whittakerModel π.ρ ψ) (Pairs.whittakerModel π'.ρ ψ⁻¹)) β fun s => e ^ (n - 1) * P s
structure IsCorrespondence (a : Weil t →ₜ* (kv v)ˣ) (ε : Constants) (par : Map v t) : Prop extends IsBijection par where
  determinants : KeepsDeterminants a par
  twists : KeepsTwists a par
  duals : KeepsDuals par
  factors n m : KeepsFactors ε par n m

variable (t t') in
def SameCompletion (e : kv v ≃+* kv v') : Prop := ∃ ι : kv v' →+* PadicAlgCl p, Continuous ι ∧ Continuous (ι ∘ e) ∧
  (∀ x, ι (algebraMap K' (kv v') x) = t' x) ∧ ∀ x, ι (e (algebraMap K (kv v) x)) = t x
def Irr.Along (e : kv v ≃+* kv v') (π : Irr v n) (π' : Irr v' n) : Prop := ∃ f : π.V ≃ₗ[ℂ] π'.V, ∀ g x, π'.ρ (GeneralLinearGroup.map e.toRingHom g) (f x) = f (π.ρ g x)

def Correspondence : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a (ε : Constants), GoodFieldModel.GoodField K → IsArtinMap t v a → IsDeligneLanglands ε →
  ∃ par : Map v t, IsCorrespondence a ε par ∧ (∀ R : Family, GoodFieldModel.IsRecAt K R → IsGlobal R par) ∧
    ∀ (K' : Type) [Field K'] [NumberField K'] (t' : K' →+* PadicAlgCl p) v' a' (par' : Map v' t') (e : kv v ≃+* kv v'), IsArtinMap t' v' a' → SameCompletion t t' e →
      IsCorrespondence a' ε par' → CompletionLanglandsSubgroup t = CompletionLanglandsSubgroup t' ∧ ∀ n (π : Irr v n) π' (g : CompletionLanglandsSubgroup t) (g' : CompletionLanglandsSubgroup t'), π.Along e π' → g.1 = g'.1 → par' π' g' = par π g
def Uniqueness : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v (ε : Constants) (par par' : Map v t), GoodFieldModel.GoodField K → PlaceOf t v →
  IsBijection par → IsBijection par' → (∀ π : Irr v 1, par' π = par π) → (∀ n, KeepsFactors ε par (n + 1) n ∧ KeepsFactors ε par' (n + 1) n) → ∀ n (π : Irr v n), par' π = par π

end GeneralLinearForms.LocalBijection
