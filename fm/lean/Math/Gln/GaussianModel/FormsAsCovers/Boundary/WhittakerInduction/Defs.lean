import Gln.GaussianModel.FormsAsCovers.Boundary.InductionStages

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.𝔸 Matrix MeasureTheory
open GaussianFoundations.Ideles (Adele arch)
variable {P : Type} {n j : ℕ} [HasField n]

def Indep (Λ : Frame n j) : Prop :=
  LinearIndependent (NumberField.mixedEmbedding.mixedSpace (Fld n)) fun i a => arch (Λ i a)

structure IsWeight {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] [Zero V] (K : Set X) (w : X → V) : Prop where
  continuous : Continuous w
  mem {x} : w x ≠ 0 → x ∈ K

variable [Divisors P] (S : Support P n) (early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ)

structure Fits (l : Multiset (P → ℝ)) (K : Set (Frame n j)) : Prop where
  compact : IsCompact K
  indep : ∀ Λ ∈ K, Indep Λ
  div : ∀ u ∈ l, S.IsDiv u
  near : ∀ Λ ∈ K, Near late S.Vertical l Λ

structure Measures (E : Type*) [Values E] where
  ν (l : Multiset (P → ℝ)) {j : ℕ} : (Frame n (j + 1) → ℝ) →ₗ[ℝ] E
  bound {j l K} : Fits (j := j + 1) S late l K → ∃ C, ∀ w, IsWeight K w → (∀ Λ, |w Λ| ≤ 1) → |ν l w| ≤ C
  bound_cons {j l K} : Fits (j := j + 1) S late l K → ∀ H, ∃ C, ∀ u w, S.Dom H u → IsWeight K w → (∀ Λ, |w Λ| ≤ 1) → |ν (u ::ₘ l) w| ≤ C
  add {j u v l K w} : Fits (j := j + 1) S late (u ::ₘ l) K → Fits S late (v ::ₘ l) K → IsWeight K w →
    ν ((u + v) ::ₘ l) w = ν (u ::ₘ l) w + ν (v ::ₘ l) w
  smul {j u l K w} (r : ℝ) : Fits (j := j + 1) S late (u ::ₘ l) K → IsWeight K w → ν ((r • u) ::ₘ l) w = r • ν (u ::ₘ l) w
  null {j l K w} : Fits (j := j + 1) S late l K → (∀ Λ ∈ K, Near late S.Null l Λ) → IsWeight K w → ν l w = 0
  unit {j u l K w} : Fits (j := j + 1) S late l K → u ∈ units P → IsWeight K w → ν (u ::ₘ l) w = 0
  cons {j l K w} {g : Test (Fin n) ℝ} : Fits (j := j + 1) S late l K → IsWeight K w → HasCompactSupport g →
    (∀ x, adelicCoordinates n x ∈ tsupport g → ∀ Λ ∈ K, Indep (Fin.cons x Λ : Frame n (j + 2))) →
    ν l (fun Λ : Frame n (j + 2) => g (adelicCoordinates n (Λ 0)) * w (Fin.tail Λ)) = ν (late g ::ₘ l) w
  shift {j l K w} (γ : Fin j → Fld n) : Fits (j := j + 1) S late l K → IsWeight K w →
    ν l (fun Λ : Frame n (j + 1) => w (Fin.cons (Λ 0 + ∑ k, algebraMap _ (Adele (Fld n)) (γ k) • Λ k.succ) (Fin.tail Λ))) = ν l w

structure Halves : Prop where
  unit (g) : early (Test.realPartFourierTransform g) + late g ∈ units P
  even (φ) : early (Test.reflect φ) = early φ
  nonneg {φ : Test (Fin n) ℝ} : (∀ x, 0 ≤ φ x) → φ 0 = 0 → 0 ≤ early φ ∧ 0 ≤ late φ
  dom {N} : N ≠ 0 → ∃ H k, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → φ.seminorm k ≤ 1 → S.Dom H (early φ)
  apart {x v : AdelicVector n} : (fun a => arch (x a)) ≠ 0 → x ⬝ᵥ v ∉ Set.range (algebraMap (Fld n) _) →
    ∃ φ g, IsBump φ v ∧ IsBump g x ∧ S.Null {early φ, late g}

def square (Λ : Frame n j) : Matrix (Fin (frank n)) (Fin (frank n)) (Adele (Fld n)) := .of fun i => if h : i.1 < j then Λ ⟨i, h⟩ else 0

def comb (x : Fin n → 𝔸) (Λ : Frame n j) : AdelicVector n := (adelicCoordinates n).symm x ᵥ* square Λ

def slide : ∀ {j}, (Fin j → Fin n → 𝔸) → Frame n (j + 1) → Frame n (j + 1)
  | 0, _, Λ => Λ
  | _ + 1, x, Λ => Fin.cons (Λ 0 + comb (x 0) (Fin.tail Λ)) (slide (Fin.tail x) (Fin.tail Λ))

structure IsKernel (μ : Test (Fin n) ℂ) : Prop where
  compact : HasCompactSupport μ
  eq_zero (t : Fin (frank n) → Fld n) : (t ≠ fun i => if i.1 = 0 then 1 else 0) → ∫ x, psi (x ⬝ᵥ (twist n).1 *ᵥ rat (restrictionCoordinates n t)) * μ x = 0

def average (μ : Test (Fin n) ℂ) (w : Frame n (j + 1) → ℂ) (Λ : Frame n (j + 1)) : ℂ := ∫ x : Fin j → Fin n → 𝔸, (∏ i, μ (x i)) * w (slide x Λ)

end FormsAsCovers.Boundary
