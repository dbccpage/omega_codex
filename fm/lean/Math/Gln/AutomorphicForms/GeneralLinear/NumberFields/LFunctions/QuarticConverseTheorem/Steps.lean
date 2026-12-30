import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.ShiftsDetermineCharacter
import Gln.GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Local (sm)
open Automorphic (IsChar)

def Gam (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun m => Gammaℝ (s + conj m) / Gammaℝ (1 - s + m)).prod
def Kills {Z : Type} [Group Z] (f : Z → ℂ) (H : Subgroup Z) : Prop := ∀ x ∈ H, f x = f 1
def smT {K : Type} [Field K] [NumberField K] (α : Sys K) : Terms := fun p j => sm α p j

structure Loc (Z : Type) [Group Z] [TopologicalSpace Z] (R : Sys ℚ → Prop) where
  ι : QuaternionForms.WeilReal →ₜ* Z
  Fr : Nat.Primes → Z
  In : Nat.Primes → Subgroup Z
  J : Nat.Primes → ℝ → Subgroup Z
  tm : (Z → ℂ) → Terms
  cd : (Z → ℂ) → Nat.Primes → ℝ
  anti (p) : Antitone (J p) ∧ ∀ s, J p s ≤ In p
  one : tm 1 = 1 ∧ cd 1 = 0
  add {m n f g} : IsChar m f → IsChar n g → tm (f + g) = tm f + tm g
  cj {m f} : IsChar m f → tm (star f) = star (tm f)
  ae {m f} : IsChar m f → ∀ᶠ p in cofinite, Kills f (In p)
  unr {m n f g p} : IsChar m f → IsChar n g → Kills f (In p) → (∀ j : ℕ+, tm (f * g) p j = f (Fr p ^ (j : ℕ)) * tm g p j) ∧ cd (f * g) p = m * cd g p
  unit {e p} : IsChar 1 e → ‖tm e p 1‖ = 1 → Kills e (In p)
  deep {n e g p s} : IsChar 1 e → IsChar n g → Kills g (J p s) → ¬Kills e (J p s) → tm (e * g) p = 0 ∧ cd (e * g) p = n * cd e p ∧ HasEntireContinuation (tm (e * g))
  slope {n g} {p : Nat.Primes} {s : ℝ} : IsChar n g → 1 < s → cd g p < (s - 1) * Real.log (p : ℕ) → Kills g (J p s)
  bound (p s) : ∃ B, ∀ e, IsChar 1 e → Kills e (J p s) → cd e p ≤ B
  equation {m f μ} : IsChar m f → FiniteCoverTheory.HasShifts (f ∘ ι) μ → ∃ c : ℂ, HasFunctionalEquation₂ (tm f) (tm (star f)) fun s => c * exp ((∑ᶠ p, cd f p : ℝ) * s) * Gam μ s
  dense {m n f g} : IsChar m f → IsChar n g → tm f =ᶠ[cofinite] tm g → f = g
  exact {m f r} {T : Finset (Pl ℚ)} {c : Fin r → Sys ℚ} : IsChar m f → (∀ i, IsUnimodularCuspidalOff T (c i)) → tm f =ᶠ[cofinite] smT (∑ i, c i) →
    ∀ p : Nat.Primes, (∀ v ∈ T, ((p : ℕ) : 𝓞 ℚ) ∉ v.asIdeal) → tm f p = smT (∑ i, c i) p
  dirichlet {m} (χ : DirichletCharacter ℂ m) : m ≠ 0 → ∃ e, IsChar 1 e ∧ tm e =ᶠ[cofinite] dirichletCharacterTerms χ
  pure {K : Type} [Field K] [NumberField K] {n} {α : Sys K} : SteinbergRankThree.Full.IsPure n α → ∃ m f, IsChar m f ∧ tm f =ᶠ[cofinite] smT α
  rep {γ} : R γ → Tm γ ∧ ∃ m f, IsChar m f ∧ tm f =ᶠ[cofinite] smT γ

def St_cmp : Prop := ∀ u u' h, HasFunctionalEquation₂ u u' h → HasFunctionalEquation₂ u' u (fun s => (h (1 - s))⁻¹) ∧
  ∀ w w' h₁, HasFunctionalEquation₂ w w' h₁ → u =ᶠ[cofinite] w → u' =ᶠ[cofinite] w' → u = w ∧ u' = w' ∧ h =ᶠ[codiscrete ℂ] h₁
def St_gam : Prop := (∀ μ, NoZerosOrPolesAtLargeHeight (Gam μ)) ∧ ∀ (μ μ' : Multiset ℂ) (a a' : ℝ) (c : ℂ), (∀ m ∈ μ + μ', 0 ≤ m.re) →
  (fun s => exp (a * s) * Gam μ s) =ᶠ[codiscrete ℂ] (fun s => c * exp (a' * s) * Gam μ' s) → μ = μ' ∧ a = a'
def CompletedLFunctionGrowthStep : Prop := ∀ (u : Terms) (μ : Multiset ℂ) (Ξ : ℂ → ℂ) (a C : ℝ), (∀ p j, ‖u p j‖ ≤ C) → (∀ m ∈ μ, 0 ≤ m.re) → Differentiable ℂ Ξ →
  (∀ s, ‖Ξ s‖ ≤ C * Real.exp (‖s‖ ^ 2) ∧ ‖Ξ (1 - conj s)‖ = ‖Ξ s‖) → (∀ s : ℂ, 2 < s.re → Ξ s = exp (a * s) * (μ.map fun m => Gammaℝ (s + m)).prod * EulerProductOfTerms u s) → HasEntireContinuation u
def St_loc : Prop := St_cmp → St_gam → CompletedLFunctionGrowthStep → ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  ∃ Z : GaussianFoundations.Flow, Nonempty (Loc Z (LanglandsGroupTheory.Represents Θ))
def St_quad : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (ℓ : ℕ), ℓ.Prime → ℓ % 4 = 3 → IsRoot k K ℓ →
  ∀ α : Sys k, smT (res K α) =ᶠ[cofinite] (1 + legendre ℓ) * smT α

section
variable {Z : Type} [Group Z] [TopologicalSpace Z] {R : Sys ℚ → Prop} (W : Loc Z R) {d : ℕ} {S : Finset Nat.Primes} {k : Type} [Field k] [NumberField k] (F : Twists d S k)
def St_dir : Prop := (∀ (m : ℕ) (χ : DirichletCharacter ℂ m), m ≠ 0 → χ.IsPrimitive → ∃ e, IsChar 1 e ∧ W.tm e = dirichletCharacterTerms χ ∧ ∀ p : Nat.Primes, Kills e (W.In p) ↔ ¬(p : ℕ) ∣ m) ∧
  ∀ (p : Nat.Primes) s, ∃ (n : ℕ) (χ : DirichletCharacter ℂ ((p : ℕ) ^ n)) (e : Z → ℂ), IsChar 1 e ∧ W.tm e = dirichletCharacterTerms χ ∧ ¬Kills e (W.J p s) ∧ ∀ q ≠ p, Kills e (W.In q)
def St_glue : Prop := ∀ (γ : Sys ℚ) (M : ℕ), IsWeaklyAutomorphic γ → 0 < M → 8 ∣ M → (∀ ℓ : ℕ, ℓ.Prime → M ∣ ℓ + 1 → ∃ m f, IsChar m f ∧ W.tm f =ᶠ[cofinite] (1 + legendre ℓ) * smT γ) →
  ∃ m f, IsChar m f ∧ W.tm f =ᶠ[cofinite] smT γ
def IsCharacterWithTerms (τ : F.T) (f : Z → ℂ) : Prop := (∃ m, IsChar m f) ∧ W.tm f = F.u τ ∧ W.tm (star f) = F.u τ ∧ F.u' τ = F.u τ
def St_twist : Prop := WeakInduction ℚ k → ∀ τ, ∃ f, IsCharacterWithTerms W F τ f
def St_rigid : Prop := ∀ τ τ' f f', IsCharacterWithTerms W F τ f → IsCharacterWithTerms W F τ' f' → f ∘ W.ι = f' ∘ W.ι ∧
  (∑ᶠ p, W.cd f p) - Real.log (F.C τ) = (∑ᶠ p, W.cd f' p) - Real.log (F.C τ') ∧ ∀ p ∈ S, W.cd f p = W.cd f' p
def Nice (x : Terms) : Prop := ∃ G : ℂ → ℂ, ∀ τ, F.u' τ = F.u τ ∧ HasEntireContinuation (x * F.u τ) ∧ HasEntireContinuation (star x * F.u τ) ∧
  ∃ c : ℂ, HasFunctionalEquation₂ (x * F.u τ) (star x * F.u τ) fun s => c * G s * (F.C τ : ℂ) ^ (d * s)
def St_nice : Prop := S.Nonempty → (∀ τ, ∃ f, IsCharacterWithTerms W F τ f) → ∀ f, IsChar d f → (∀ p ∉ S, Kills f (W.In p)) →
  ∃ (m : ℕ) (χ : DirichletCharacter ℂ m), Within S m ∧ Nice F (dirichletCharacterTerms χ * W.tm f)
def St_root : Prop := ∀ (x : Terms) (t : ℕ → Fin d → ℝ), Nice F x → (∀ p ∉ S, ∀ j : ℕ+, x p j = ∑ i, (((p : ℕ) : ℂ) ^ (t p i * I)) ^ (j : ℕ)) →
  ∀ y : ℝ, IsWeaklyAutomorphic fun v : Pl k => pairs (fun i => t (Ideal.absNorm v.asIdeal).minFac i + y) (Ideal.absNorm v.asIdeal)
end

def St_fin {Z : Type} [Group Z] [TopologicalSpace Z] {R : Sys ℚ → Prop} (W : Loc Z R) : Prop := Descent.Cone → TwistedConverseTheorem →
  (∀ (d : ℕ) (S : Finset Nat.Primes) (k : Type) [Field k] [NumberField k] (F : Twists d S k), (∀ τ, ∃ f, IsCharacterWithTerms W F τ f) ∧ St_nice W F ∧ St_root F) → ∀ γ, R γ → Descent.IsPotentiallyAutomorphic γ

section
variable (P : ∀ {Z : Type} [Group Z] [TopologicalSpace Z] {R : Sys ℚ → Prop}, Loc Z R → Prop)
  (Q : ∀ {Z : Type} [Group Z] [TopologicalSpace Z] {R : Sys ℚ → Prop}, Loc Z R → ∀ {d S} {k : Type} [Field k] [NumberField k], Twists d S k → Prop)
def ForAllLocalData₂ : Prop := ∀ (Z : Type) [Group Z] [TopologicalSpace Z] R (W : Loc Z R), P W
def AllF : Prop := ∀ (Z : Type) [Group Z] [TopologicalSpace Z] R (W : Loc Z R) d S (k : Type) [Field k] [NumberField k] (F : Twists d S k), Q W F
end
def DirichletImplication : Prop := St_cmp → St_gam → ForAllLocalData₂ St_dir
def GluingImplication : Prop := ForAllLocalData₂ fun W => St_dir W → St_glue W
def TwistImplication : Prop := St_cmp → St_quad → AllF fun W _ _ _ _ _ F => St_glue W → St_twist W F
def RigidityImplication : Prop := St_cmp → St_gam → AllF fun W _ _ _ _ _ F => St_dir W → St_rigid W F
def NicenessImplication : Prop := AllF fun W _ _ _ _ _ F => St_dir W → St_rigid W F → St_nice W F
def RootImplication : Prop := St_cmp → ∀ d S (k : Type) [Field k] [NumberField k] (F : Twists d S k), St_root F
def FinalStepForAllLocalData : Prop := ForAllLocalData₂ St_fin

theorem potentialOfInductionAndBaseChange_of (cone : Descent.Cone) (l1 : St_cmp) (l2 : St_gam) (l3 : CompletedLFunctionGrowthStep) (l8 : St_loc) (l9 : DirichletImplication) (l10 : St_quad) (l11 : GluingImplication) (l12 : TwistImplication)
    (l13 : RigidityImplication) (l14 : NicenessImplication) (l15 : RootImplication) (l16 : FinalStepForAllLocalData) : PotentialOfConverseAndTransfers := fun s e L _ _ Θ hE =>
  let ⟨_, ⟨W⟩⟩ := l8 l1 l2 l3 L Θ hE
  have d := l9 l1 l2 _ _ W
  l16 _ _ W cone s fun _ _ k _ _ F => ⟨l12 l1 l10 _ _ W _ _ k F (l11 _ _ W d) (e k).1, l14 _ _ W _ _ k F d (l13 l1 l2 _ _ W _ _ k F d), l15 l1 _ _ k F⟩

end GeneralLinearForms.Converse
