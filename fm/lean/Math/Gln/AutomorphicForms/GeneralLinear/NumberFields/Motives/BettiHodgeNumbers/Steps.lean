import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.GammaFactors.HodgeFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.GaussianModel.Arakelov.Hodge.Main

open Filter ComplexConjugate Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.DeRham
variable {ι σ : Type} {V : Type 1} [Fintype ι] [Fintype σ] [AddCommGroup V] [Module ℂ V] {n : ℕ}

def pb (f : (ι → ℂ) →L[ℝ] σ → ℂ) (α : ComplexDifferentialForm σ n) : ComplexDifferentialForm ι n := fun x => (α (f x)).compContinuousLinearMap f
def lin (M : Matrix σ ι ℂ) : (ι → ℂ) →L[ℝ] σ → ℂ := (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

structure Iso (Z : Set (ι → ℂ)) (k : ComplexDifferentialForm ι n →ₗ[ℂ] V) (U : Submodule ℂ V) (A : ℂˣ → Module.End ℂ V) : Prop where
  mem {α} : Closed Z α → k α ∈ U
  ker {α} : Closed Z α → (k α = 0 ↔ Exact Z α)
  span : U ≤ .span ℂ {k α | (α) (p) (q) (_ : IsClosedOfBidegree Z p q α)}
  act {p q α} : IsClosedOfBidegree Z p q α → ∀ z : ℂˣ, A z (k α) = (z.val ^ p * conj z.val ^ q) • k α

def St_forms : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) (n : ℕ), 0 ∉ Z →
  (∀ α ∈ Submodule.span ℂ {α : ComplexDifferentialForm ι n | Closed Z α}, Closed Z α) ∧ (∀ α ∈ Submodule.span ℂ {α : ComplexDifferentialForm ι n | Exact Z α}, Exact Z α) ∧
  (∀ p ≤ n, hodge Z n (n - p) = hodge Z n p) ∧ exponents (star '' Z) n = exponents Z n

def St_dim : Prop := St_forms → ∀ (ι : Type) (V : Type 1) [Fintype ι] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (Z : Set (ι → ℂ)) (n : ℕ) (k : ComplexDifferentialForm ι n →ₗ[ℂ] V) U A,
  0 ∉ Z → Iso Z k U A → Decomposes Z n ∧ Module.finrank ℂ U = betti Z n ∧
    ∀ z, ∃ h : ∀ y ∈ U, A z y ∈ U, ((A z).restrict h).trace ℂ U = ∑ p ∈ Finset.range (n + 1), hodge Z n p * (z.val ^ p * conj z.val ^ (n - p))

def St_slot : Prop := St_forms → ∀ (T ι σ : Type) (V : Type 1) [Fintype T] [Fintype ι] [Fintype σ] [AddCommGroup V] [Module ℂ V] (W : Matrix (T × ι) σ ℂ) (C : Matrix σ (T × ι) ℂ)
  (Z : T → Set (ι → ℂ)) (s t : T) (n : ℕ) (k : ComplexDifferentialForm σ n →ₗ[ℂ] V) U A (F : Module.End ℂ V), W * C = 1 → C * W = 1 → (∀ t, 0 ∉ Z t) → s ≠ t → Z s = Z t →
    let Y := ⋃ r, lin (C.submatrix id (r, ·)) '' Z r
    Iso Y k U A → (∀ α, Closed Y α → k (pb (lin (C * W.submatrix (Prod.map (Equiv.swap s t) id) id)) α) = F (k α)) →
      ∃ k' : ComplexDifferentialForm ι n →ₗ[ℂ] V, Iso (Z s) k' (U ⊓ LinearMap.ker (F + 1)) A
end GeneralLinearForms.DeRham

namespace GeneralLinearForms.Link.BettiHodgeNumbers
open NumberField GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Weil GaussianVarieties.Weil.Super VarietiesAutomorphy
open Arakelov.Statement (DiffForm IsInfinite IsWeil)
open Arakelov.Hodge (Agrees Realises Arrow)
open GeneralLinearForms.LanglandsGroupStatements (Param tx)
open GeneralLinearForms.Twisted (eW)

def St_points : Prop := ∀ P : Factor, KahlerHodge.Patched P → (∀ n x (v : Fin n → P.Var → ℂ), Arakelov.Statement.Tangent x v ↔ DeRham.Tangent (KahlerHodge.cone P) x v) ∧
  ∀ (e : Qbar →+* ℂ) (α : DiffForm P 0), DeRham.IsForm α → (∀ x : P.points Qbar, α (e ∘ x.1.rep) ![] = 0) → DeRham.IsZeroOnTangents (KahlerHodge.cone P) α

section
open Setting Ground
variable [Ground]

structure Classes [Algebra Qbar ℂ] (h : ℂˣ → Z) (Φ : ∀ P : Factor, Arakelov.Hodge.Form P.blocks →ₗ[ℂ] Coh P) : Prop where
  real : Realises acts.theorem1 Φ
  act {P p q a} : Arakelov.Hodge.Pure p q a → ∀ z, ac P (h z) (Φ P a) = (z.val ^ p * conj z.val ^ q) • Φ P a
  pull {P p q a} (f : Arrow (obj P) (obj P)) : Arakelov.Hodge.Pure p q a → Φ P (f.pull a) = pl f.hom (Φ P a)
  point {P a} {α : DiffForm P 0} : Arakelov.Hodge.Pure 0 0 a → Agrees α a → Φ P a = 0 → ∀ x : P.points Qbar, α (algebraMap Qbar ℂ ∘ x.1.rep) ![] = 0

def St_cls : Prop := Ground.τ.base = Ground.τ.N → ∃ v, IsInfinite v ∧ ∃ _ : Algebra Qbar ℂ, ∀ h j, IsWeil v h j →
  (∀ a, algebraMap Qbar ℂ (gal j a) = conj (algebraMap Qbar ℂ a)) ∧ ∃ Φ, Classes h Φ ∨ Classes (fun z => h (star z)) Φ

def Compares (e : Qbar →+* ℂ) (h : ℂˣ → Z) : Prop := ∀ (P : Factor) (n : ℕ), ∃ k : DeRham.ComplexDifferentialForm P.Var n →ₗ[ℂ] Coh P, DeRham.Iso (KahlerHodge.cone P) k (dg P n) (ac P <| h ·) ∧
  ∀ M (f : obj P ⟶ obj P), IsLin (obj P).e M f.map → ∀ α, DeRham.Closed (KahlerHodge.cone P) α → k (DeRham.pb (DeRham.lin (M.map e)) α) = pl f (k α)

def St_iso : Prop := (∀ P, KahlerHodge.Patched P ∧ KahlerHodge.HodgeTheorem P) → St_points → ∀ [Algebra Qbar ℂ] h Φ, Classes h Φ → Compares (algebraMap Qbar ℂ) h

def St_comp : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' S) c → ∃ (P : Factor) (W : _) (C : _) (f : obj P ⟶ obj P), VarietiesAutomorphy.Model S P W C ∧ IsLin (obj P).e (swapAt W C {i}) f.map ∧
    let V (j) := dg P j ⊓ LinearMap.ker (pl f + 1)
    (∀ j z, mv z i = i → ∀ y ∈ V j, ac P z y ∈ V j) ∧
    ∀ᶠ x in Ground.frobenius, ∀ w, Over i x.1 w → mv (x.2 ^ LanglandsGroupTheory.primeDegree w) i = i ∧ CountsAt K d S w fun j => rootsOn (x.2 ^ LanglandsGroupTheory.primeDegree w) (V j)

structure Scene where
  Y : GaussianFoundations.Flow
  N : Cover Θ Y
  e : Y →ₜ* G
  ψ : Y → Z
  ι : QuaternionForms.WeilReal →ₜ* Y
  g : Y
  emb : Qbar →+* ℂ
  ψ_eq (u) : ψ u = (.ofAdd (Y.pos u), (e u)⁻¹)
  equipped : LanglandsGroupTheory.Equipped L
  absolute : LanglandsGroupTheory.IsAbsolute N
  infinite : FiniteCoverTheory.IsInfinite N ι
  fixes (v) : ∀ u ∈ N.act.periods v, Fixes (ψ u) v
  onto : Function.Surjective fun u => gal (ψ u)
  fields (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) : LanglandsGroupTheory.HasClassFields Θ (RayClassTheory.primeDiv matrices i)
  turn (a) : emb (gal (ψ (g * ι VH.quaternionJ * g⁻¹)) a) = conj (emb a)
  compares : Compares emb (fun z => ψ (g * ι (FiniteCoverTheory.toWeil z) * g⁻¹)) ∨ Compares emb fun z => ψ (g * ι (FiniteCoverTheory.toWeil (star z)) * g⁻¹)

namespace Scene
variable (s : Scene) {K : Type} [Field K] [NumberField K] {T : Subgroup s.Y} {m : ℕ}

def Carries (i : K →+* Qbar) (ρ : Param T m) (a : GeneralLinearForms.SatakeSystemBackground.Sys K) : Prop := (∀ u, mv (s.ψ u) i = i → u ∈ T) ∧ ∀ᶠ x in likely Θ.primes, ∀ w, Over i x w →
  ∀ θ ∈ s.N.act.periods x.2, s.Y.pos θ = Real.log x.1 → ∃ u : T, u.1 = θ ^ LanglandsGroupTheory.primeDegree w ∧ (ρ u).val.charpoly.roots = a w
def HasExponents (ρ : Param T m) (l : Multiset ℂ) : Prop := ∀ ζ, ∃ u : T, u.1 = s.g * s.ι (eW ζ) * s.g⁻¹ ∧ (ρ u).val.trace = tx l ζ

def St_labels : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar),
  (∃ Λ : LanglandsGroupTheory.Labels s.N K, (∀ u, u ∈ Λ.group ↔ mv (s.ψ u) i = i) ∧ ∀ m (ρ : Param Λ.group m) a, s.Carries i ρ a ↔ FiniteCoverTheory.Statement.HasEigenvalues Λ ρ a) ∧
  (∀ (T T' : Subgroup s.Y) m (ρ : Param T m) a, (∀ u, u ∈ T' ↔ mv (s.ψ u) i = i) → s.Carries i ρ a → ∃ ρ' : Param T' m, s.Carries i ρ' a ∧ ∀ u : T', ∃ h : u.1 ∈ T, ρ' u = ρ ⟨_, h⟩) ∧
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k K] (T : Subgroup s.Y) m (ρ : Param T m) a, s.Carries (i.comp (algebraMap k K)) ρ a → s.Carries i ρ (GeneralLinearForms.SatakeSystemBackground.res K a)

def St_param : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' S) c → ∀ α : RamanujanSelberg.Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K d S v (α v)) → ∀ j ≤ 2 * d,
    let X := coneAt S (s.emb.comp i)
    DeRham.Decomposes X j ∧ ∃ (T : Subgroup s.Y) (ρ : Param T (DeRham.betti X j)), s.HasExponents ρ (DeRham.exponents X j) ∧
      s.Carries i ρ fun v => (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))

def PlaceMatchingStatement : Prop := s.St_labels → (∀ (K : Type) [Field K] [NumberField K], (∀ Λ : LanglandsGroupTheory.Labels s.N K, InfinitePlacesLabelled Λ s.ι) ∧ ∀ a : GeneralLinearForms.SatakeSystemBackground.Sys K, GeneralLinearForms.LanglandsGroupStatements.IsWeaklyAutomorphic a → LanglandsGroupTheory.Represents Θ a) →
  ∃ e : Qbar →+* ℂ, (e = s.emb ∨ e = (starRingEnd ℂ).comp s.emb) ∧ ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) (T : Subgroup s.Y) m (ρ : Param T m) a l,
    s.Carries i ρ a → GeneralLinearForms.ExactTransfers.HasIsobaricInfinitesimalCharacter₂ a l → s.HasExponents ρ (l (e.comp i))
end Scene
end

def SettingExists : Prop := (∀ [Ground], St_cls ∧ St_iso) → (∀ P, KahlerHodge.Patched P ∧ KahlerHodge.HodgeTheorem P) → St_points → ∃ _ : Ground, Nonempty Scene
def St_rep : Prop := DeRham.St_forms → DeRham.St_dim → DeRham.St_slot → ∀ [Ground] (s : Scene), St_comp → s.St_param
def St_end : Prop := DeRham.St_forms → ∀ [Ground] (s : Scene), s.St_labels → s.St_param → VarietiesBetti ∧ (s.PlaceMatchingStatement → JoinVarietiesHodge)

end GeneralLinearForms.Link.BettiHodgeNumbers
