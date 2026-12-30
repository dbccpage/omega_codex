import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import Gln.GaussianModel.QuaternionForms.Statement.Factors
import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.Inertia
import Gln.GaussianModel.QuaternionForms.Statement.WeilMeasure
import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open GaussianFoundations.Lie (S3)
open GaussianFoundations.Motives (Qbar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance compactInertia (p : Nat.Primes) : CompactSpace (WeilGroup.inertia p) := isCompact_iff_compactSpace.1 QuaternionForms.Local.Fields.isCompact_inertia

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
abbrev LG (p : Nat.Primes) := WeilGroup p × S3
def CompletionLanglandsSubgroup (t : K →+* PadicAlgCl p) : Subgroup (LG p) := (⨅ x, MulAction.stabilizer (WeilGroup p) (t x)).comap (MonoidHom.fst _ _)
def PlaceOf (t : K →+* PadicAlgCl p) (v : Pl K) : Prop := ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ ‖t x‖ < 1
def sp (Q : ℝ) (j : ℕ) (c : S3) (z : ℂ) : ℂ := (z / ‖z‖) ^ j * spinChar ⌊-2 * Real.logb Q ‖z‖⌋₊ c
def HasHalfIntegralWeights (Q : ℝ) (β : Multiset ℂ) : Prop := ∀ z ∈ β, ∃ n : ℕ, ‖z‖ = Q ^ (-(n : ℝ) / 2)
def HasArtinLFactor (t : K →+* PadicAlgCl p) (v : Pl K) (F : LG p → ℂ) (β : Multiset ℂ) : Prop := HasHalfIntegralWeights (q v) β ∧ ∀ g ∈ CompletionLanglandsSubgroup t, ∀ j : ℕ+, WeilGroup.deg g.1 = primeDegreeK v * j →
  ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, F (g * (τ.1, 1)) ∂Measure.haar = (β.map (sp (q v) j g.2)).sum

abbrev Family : Type 1 := ∀ {K : Type} [Field K] [NumberField K] {p : Nat.Primes}, (K →+* PadicAlgCl p) → Sys K → LG p → ℂ
structure IsRec (R : Family) : Prop where
  char : ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) Y γ, Has Y γ → Automorphic.IsChar Y.rank fun g : CompletionLanglandsSubgroup t => R t γ g
  factor : ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v γ, IsWeaklyAutomorphic γ → PlaceOf t v → HasArtinLFactor t v (R t γ) (lr γ v)
  base : ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (p : Nat.Primes) (t : E →+* PadicAlgCl p) (γ : Sys K), IsWeaklyAutomorphic γ →
    ∀ g ∈ CompletionLanglandsSubgroup t, R t (res E γ) g = R (t.comp (algebraMap K E)) γ g

variable (K) (R : Family)
def LiftsRec : Prop := ∀ (s : ℕ) (f : Fin s → Form K), (∀ i, Eigen (f i)) → ∀ (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m), ∃ Y γ, Has Y γ ∧ (∀ v, LiftAt f r Y v) ∧
  ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∃ l : CompletionLanglandsSubgroup t →ₜ* UnitaryGroupProduct fun i => (f i).n, ∀ g : CompletionLanglandsSubgroup t,
    (∀ i, R t (FunctorialLifts₂.sat (f i)) g = (l g i).val.trace) ∧ R t γ g = (r (l g)).val.trace
def Spherical : Prop := ∀ γ : Sys K, IsWeaklyAutomorphic γ → ∃ Y, Has Y γ ∧ ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → ∀ a,
  Y.HasIsobaricSatakeParameters v a ↔ ∀ g ∈ CompletionLanglandsSubgroup t, ∀ j : ℕ, WeilGroup.deg g.1 = primeDegreeK v * j → R t γ g = FunctorialLifts₂.ps j a

section
variable [Algebra K Qbar] {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, Algebra K (E i)] (n : Fin s → ℕ)
abbrev Dual : Type := ∀ i, (E i →ₐ[K] Qbar) → unitaryGroup (Fin (n i)) ℂ
def permute : Gal(Qbar/K) →* MulAut (Dual K E n) where
  toFun σ := ⟨⟨fun U i x => U i (σ.symm.toAlgHom.comp x), fun U i x => U i (σ.toAlgHom.comp x),
    fun U => funext₂ fun i x => congrArg (U i) (AlgHom.ext fun a => σ.symm_apply_apply (x a)), fun U => funext₂ fun i x => congrArg (U i) (AlgHom.ext fun a => σ.apply_symm_apply (x a))⟩, fun _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev LGroup : Type := Dual K E n ⋊[permute K E n] Gal(Qbar/K)
end
def ExactLiftsAtFinitePlaces : Prop := ∀ [Algebra K Qbar] (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra K (E i)]
  (f : ∀ i, RealIsobaricSum (E i)) (δ : ∀ i, Sys (E i)), (∀ i, Has (f i) (δ i)) → ∀ (m : ℕ) (r : LGroup K E (fun i => (f i).rank) →* unitaryGroup (Fin m) ℂ),
  (Continuous fun a : Dual K E (fun i => (f i).rank) × Gal(Qbar/K) => r ⟨a.1, a.2⟩) → ∃ Y γ, Has Y γ ∧ Y.rank = m ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p),
    ∃ l : CompletionLanglandsSubgroup (e.comp (algebraMap K Qbar)) →* LGroup K E fun i => (f i).rank, (Continuous fun g => (l g).left) ∧ (Continuous fun g => (l g).right) ∧ ∀ g,
      (∀ a, e ((l g).right a) = g.1.1 • e a) ∧ (∀ i (x : E i →ₐ[K] Qbar), g.1 ∈ CompletionLanglandsSubgroup (e.comp x.toRingHom) → R (e.comp x.toRingHom) (δ i) g = ((l g).left i x).val.trace) ∧
      R (e.comp (algebraMap K Qbar)) γ g = (r (l g)).val.trace

def EndRec : Prop := ∃ R : Family, IsRec R ∧ ∀ (K : Type) [Field K] [NumberField K], LiftsRec K R ∧ ExactLiftsAtFinitePlaces K R ∧ Spherical K R ∧
  ∀ R' : Family, IsRec R' → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) γ, IsWeaklyAutomorphic γ → ∀ g ∈ CompletionLanglandsSubgroup t, R' t γ g = R t γ g

def JoinRec : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → AllWeakTransfers → EndRec

end GeneralLinearForms.Local
