import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Whittaker
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Mellin

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Whittaker Rapid ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
section
variable (κ : ArchimedeanType)
abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ
def gl (g : M2) : GL (Fin 2) ℝ := if h : g.det ≠ 0 then (Matrix.GeneralLinearGroup.mkOfDetNeZero g h).map (Rat.castHom ℝ) else 1
def act (f : ℍ → ℂ) (g : M2) : ℍ → ℂ := (√|(g.det : ℝ)| : ℂ) ^ (2 - κ.k) • f ∣[κ.k] gl g
def up (x : ℚ) : M2 := !![1, x; 0, 1]
def dg (x y : ℚ) : M2 := !![x, 0; 0, y]
def om (N : ℕ) : M2 := !![0, -1; N, 0]
def Sol (f : ℍ → ℂ) : Prop := match κ with | .hol _ => MDiff f | .maass t => HasEigenvalue (1 / 4 + (t : ℂ) ^ 2) f
def IsWeightedBoundedBy (f : ℍ → ℂ) (C : ℝ) : Prop := ∀ z, ‖f z‖ * √z.im ^ κ.k ≤ C
def Fix (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop := ∀ γ ∈ Γ, f ∣[κ.k] γ = f
def InV (f : ℍ → ℂ) : Prop := Sol κ f ∧ (∃ C, IsWeightedBoundedBy κ f C) ∧ ∃ M > 0, Fix κ (Gamma M) f
def V : Submodule ℂ (ℍ → ℂ) := .span ℂ {f | InV κ f}
def co (f : ℍ → ℂ) : ℤ → ℂ := Classical.epsilon (Expands κ f)
def St_space : Prop := (∀ f, f ∈ V κ ↔ InV κ f) ∧ (∀ f (g h : M2), (g * h).det ≠ 0 → act κ f (g * h) = act κ (act κ f g) h) ∧ (∀ f, ∀ x > 0, act κ f (dg x x) = f) ∧
  (∀ f (g : M2), g.det ≠ 0 → (∀ C, IsWeightedBoundedBy κ f C → IsWeightedBoundedBy κ (act κ f g) C) ∧ (Sol κ f → Sol κ (act κ f g)) ∧ (f ∈ V κ → act κ f g ∈ V κ) ∧
    (g 0 1 = 0 ∧ g 1 0 = 0 ∨ g 0 0 = 0 ∧ g 1 1 = 0 → κ.refl (act κ f g) = act κ (κ.refl f) g)) ∧ ∀ f ∈ V κ, Continuous f ∧ κ.refl f ∈ V κ
def St_bessel : Prop := ContinuousOn κ.W (.Ioi 0) ∧ (∃ C, ∀ y > 0, |κ.W y| ≤ C * Real.exp (-y)) ∧ (∃ y > 0, κ.W y ≠ 0) ∧ (∀ t, κ = .maass t → Whittaker (1 / 4 + (t : ℂ) ^ 2) 1 (κ.W ·)) ∧
  ∀ e ≤ 1, (e = 1 → κ.k = 0) → ∀ s : ℂ, 1 < s.re → HasMellin (fun y : ℝ => (2 * y ^ e * κ.W y : ℂ)) (s - 1 / 2) ((κ.shifts e 1).map fun m => Gammaℝ (s + m)).prod
def St_four : Prop := (∀ f c, Expands κ f c → co κ f = c ∧ (∀ x : ℚ, Expands κ (act κ f (up x)) fun n => ex (n * x) * c n) ∧ Expands κ (act κ f (dg (-1) 1)) (star c) ∧
    ∀ d : ℕ, 0 < d → (Expands κ (act κ f (dg d 1)) fun n => if (d : ℤ) ∣ n then c (n / d) else 0) ∧ Expands κ (∑ j ∈ .range d, act κ f (dg 1 d * up j)) fun n => d * c (d * n)) ∧
  ∃ A : ℝ, ∀ f ∈ V κ, act κ f (up 1) = f → Expands κ f (co κ f) ∧ (∀ C n, IsWeightedBoundedBy κ f C → ‖co κ f n‖ ≤ A * C) ∧ ∀ n > 0, co κ f (-n) = if κ.k = 0 then co κ (κ.refl f) n else 0
def FormSpaceCharacterization₂ : Prop := ∀ N > 0, (∀ (χ : DirichletCharacter ℂ N) f, IsForm κ χ f ↔ f ∈ V κ ∧ ∀ γ ∈ Gamma0 N, f ∣[κ.k] γ = χ (γ 1 1) • f) ∧
  FiniteDimensional ℂ (Submodule.span ℂ {f | f ∈ V κ ∧ Fix κ (Gamma N) f})
def Per (Γ : Subgroup SL(2, ℤ)) (Φ : ℍ → ℂ) : Prop := IsCongruenceSubgroup Γ ∧ Continuous Φ ∧ (∃ C, ∀ z, ‖Φ z‖ ≤ C) ∧ ∀ γ ∈ Γ, ∀ z, Φ (γ • z) = Φ z
def avg (Γ : Subgroup SL(2, ℤ)) (Φ : ℍ → ℂ) : ℂ := (∑ᶠ γ : SL(2, ℤ) ⧸ Γ, ∫ z in ModularGroup.fd, Φ (γ.out⁻¹ • z)) / Γ.index
def ip (g f : ℍ → ℂ) : ℂ := avg (Classical.epsilon fun Γ => Per Γ (petersson κ.k g f)) (petersson κ.k g f)
def St_mean : Prop := volume ModularGroup.fd < ⊤ ∧ ∀ Γ Γ' Φ g, Per Γ Φ → Per Γ' (fun z => Φ (gl g • z)) → avg Γ' (fun z => Φ (gl g • z)) = avg Γ Φ
def PeterssonInnerProductCore : Prop := (∃ P : InnerProductSpace.Core ℂ (V κ), ∀ g f, P.inner g f = ip κ g f) ∧ ∀ g ∈ V κ, ∀ f ∈ V κ, ip κ (κ.refl g) (κ.refl f) = ip κ g f ∧
  (∀ x : M2, 0 < x.det → ip κ (act κ g x) (act κ f x) = ip κ g f) ∧ ∀ N > 0, Fix κ (Gamma1 N) g → Fix κ (Gamma1 N) f → peterssonIntegral κ N g f = (Gamma1 N).index * ip κ g f

variable {N : ℕ} (χ : DirichletCharacter ℂ N)
def From (P : ∀ M, DirichletCharacter ℂ M → (ℍ → ℂ) → Prop) : Submodule ℂ (ℍ → ℂ) :=
  .span ℂ {h | ∃ (M d : ℕ) (m : M ∣ N), ∃ ψ g, M * d ∣ N ∧ DirichletCharacter.changeLevel m ψ = χ ∧ IsForm κ ψ g ∧ P M ψ g ∧ h = dilateUpperHalfPlane g d}
abbrev Oldforms₂ := From κ χ fun M _ _ => M < N
def Pure (f : ℍ → ℂ) : Prop := (∃ a, IsNew κ χ f a) ∧ (κ.refl f = f ∨ κ.refl f = -f)
def St_level : Prop := (∀ f ∈ V κ, act κ f (up 1) = f → act κ f !![1, 0; N, 1] = f → f ∈ Submodule.span ℂ {g | ∃ ψ : DirichletCharacter ℂ N, IsForm κ ψ g}) ∧
  (∀ f ∈ From κ χ fun _ _ _ => True, IsForm κ χ f) ∧ ∀ f, IsForm κ χ f → IsForm κ χ (κ.refl f) ∧ IsForm κ χ⁻¹ (act κ f (om N)) ∧ IsForm κ χ⁻¹ (act κ f (dg (-1) 1)) ∧
    (f ∈ Submodule.span ℂ (oldForms κ N) ↔ f ∈ Oldforms₂ κ χ) ∧ ((∀ g ∈ oldForms κ N, peterssonIntegral κ N g f = 0) ↔ ∀ g ∈ Oldforms₂ κ χ, ip κ g f = 0)
def St_main : Prop := ∀ f, IsForm κ χ f → (∀ n : ℤ, IsCoprime n N → co κ f n = 0) → f ∈ Oldforms₂ κ χ
def St_hecke : Prop := ∀ f (p : ℕ), IsForm κ χ f → p.Prime → IsForm κ χ (hecke κ χ f p) ∧
  (∀ n, √(p : ℝ) * co κ (hecke κ χ f p) n = p * co κ f (p * n) + if (p : ℤ) ∣ n then χ p * co κ f (n / p) else 0) ∧
  (¬p ∣ N → ∀ g, IsForm κ χ g → ip κ g (hecke κ χ f p) = χ p * ip κ (hecke κ χ g p) f) ∧ ∀ a : ℂ, hecke κ χ f p = a • f →
    (¬p ∣ N → hecke κ χ (act κ f (om N * dg (-1) 1)) p = a • act κ f (om N * dg (-1) 1)) ∧ (f ≠ 0 → ∀ z : ℂ, z ^ 2 - a * z + χ p = 0 → ‖z‖ < √(p : ℝ))
def St_span : Prop := (∀ f, IsForm κ χ f → f ∈ From κ χ fun _ ψ g => Pure κ ψ g) ∧ Oldforms₂ κ χ = From κ χ fun M ψ g => M < N ∧ Pure κ ψ g
def St_one : Prop := ∀ f, Pure κ χ f → ∃ (x : ℂ), ∃ b e ξ, Normal κ χ (x • f) b e ξ
def axis (e : ℕ) (c : ℤ → ℂ) (y : ℝ) : ℂ := ∑' n : ℕ, c n * (n * y : ℂ) ^ e * κ.W (n * y)
def St_axis : Prop := ∀ f b e ξ, Normal κ χ f b e ξ → Rapid (axis κ e (co κ f)) ∧ ∀ y > 0, axis κ e (co κ f) (1 / (N * y)) = sign κ e ξ * conj (axis κ e (co κ f) y)
def WeakFunctionalEquation (β : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) (Q : ℝ) (ε : ℂ) : Prop := (∃ D, ∀ p, (β p).card ≤ D ∧ ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ < √((p : ℕ) : ℝ)) ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
  ∃ (T : Multiset ℝ) (Λ : ℂ → ℂ), Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ ∀ s : ℂ, 2 < s.re → HasProd (fun p => (SatakeSystemBackground.eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹)
    (Λ s * SelbergMembership.ig μ s / ((Q : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))
def St_eqn : Prop := ∀ f b e ξ, Normal κ χ f b e ξ → WeakFunctionalEquation (roots χ b ·) (κ.shifts e 1) N (sign κ e ξ) ∧ ∃ Λ, Complete (roots χ b) (κ.shifts e 1) N (sign κ e ξ) Λ
end
def All (S : ∀ (_ : ArchimedeanType) {N : ℕ}, DirichletCharacter ℂ N → Prop) : Prop := ∀ κ N (χ : DirichletCharacter ℂ N), 0 < N → S κ χ
def St_uniq : Prop := ∀ β μ Q ε β' μ' Q' ε', WeakFunctionalEquation β μ Q ε → WeakFunctionalEquation β' μ' Q' ε' → β =ᶠ[cofinite] β' → β = β' ∧ μ = μ' ∧ Q = Q' ∧ ε = ε'
def St_all : Prop := AtkinLehner

end GeneralLinearForms.ClassicalNewforms
