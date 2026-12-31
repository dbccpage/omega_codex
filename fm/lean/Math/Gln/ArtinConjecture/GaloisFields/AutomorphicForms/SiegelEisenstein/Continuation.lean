import Mathlib
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SiegelEisenstein.Series
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TEisA
open Matrix ArtinGalois.UnitaryWeilRepresentation ArtinGalois.TEis ArtinGalois.TEisG ArtinGalois.UGrp

variable {Kp : Type} [Field Kp] [NumberField Kp]

structure HolFam (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ) where
  f : ℂ → GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d) → ℂ
  sec : ∀ s, IsSectionG d N χ s (f s)
  cont : ∀ s, Continuous (fun g : DoubledUnitaryGroup (cA d) N => f s g.1)
  hol : ∀ g, Differentiable ℂ (fun s => f s g)
  K : Subgroup (GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d))
  K_le : K ≤ DoubledUnitaryGroup (cA d) N
  K_cpt : IsCompact (K : Set (GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d)))
  iwasawa : ∀ g ∈ DoubledUnitaryGroup (cA d) N, ∃ p k, InP (cA d) p ∧ k ∈ K ∧ g = p * k
  V : Submodule ℂ (K → ℂ)
  V_fin : FiniteDimensional ℂ V
  V_stable : ∀ v ∈ V, ∀ k₀ : K, (fun k => v (k * k₀)) ∈ V
  f_mem : ∀ s, (fun k : K => f s k.1) ∈ V

def SiegelEisensteinConvergence : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ), (∀ x : Kp, x * x ≠ d) →
    IsAutChar d χ → ∀ F : HolFam d N χ, ∀ s : ℂ, (N : ℝ) / 2 < s.re → ∀ g ∈ DoubledUnitaryGroup (cA d) N,
      Summable (fun x : Cosets d N => ‖F.f s (rationalToAdelicGL₈ d N (Quotient.out x).1 * g)‖)

def IsCont (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ) (F : HolFam d N χ) (E : ℂ → GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d) → ℂ) :
    Prop :=
  ∃ P : Set ℂ, IsClosed P ∧ DiscreteTopology P ∧ (∀ s ∈ P, s.re ≠ 0 ∧ s.re ≤ (N : ℝ) / 2) ∧
    (∀ g ∈ DoubledUnitaryGroup (cA d) N, DifferentiableOn ℂ (fun s => E s g) Pᶜ) ∧
    (∀ g ∈ DoubledUnitaryGroup (cA d) N, ∀ s₀ ∈ P, MeromorphicAt (fun s => E s g) s₀) ∧
    ∀ s : ℂ, (N : ℝ) / 2 < s.re → ∀ g ∈ DoubledUnitaryGroup (cA d) N, E s g = Eis d N (F.f s) g

def LanglandsEisensteinContinuation : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ), (∀ x : Kp, x * x ≠ d) →
    IsAutChar d χ → ∀ F : HolFam d N χ, ∃ E, IsCont d N χ F E

def EisensteinValueAtZero (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ) (F : HolFam d N χ) (g : GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d)) : ℂ :=
  open Classical in
  if h : ∃ E, IsCont d N χ F E then h.choose 0 g else 0

def ValueAtZeroDependsOnlyOnSection : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ), (∀ x : Kp, x * x ≠ d) →
    IsAutChar d χ → ∀ F F' : HolFam d N χ, F.f 0 = F'.f 0 → ∀ g ∈ DoubledUnitaryGroup (cA d) N, EisensteinValueAtZero d N χ F g = EisensteinValueAtZero d N χ F' g

def EEquiv : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ), (∀ x : Kp, x * x ≠ d) →
    IsAutChar d χ → ∀ F F' : HolFam d N χ, ∀ h ∈ DoubledUnitaryGroup (cA d) N, (∀ g, F'.f 0 g = F.f 0 (g * h)) →
      ∀ g ∈ DoubledUnitaryGroup (cA d) N, EisensteinValueAtZero d N χ F' g = EisensteinValueAtZero d N χ F (g * h)

end ArtinGalois.TEisA
