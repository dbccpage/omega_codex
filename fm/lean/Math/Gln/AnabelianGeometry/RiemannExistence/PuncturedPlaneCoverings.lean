import Mathlib

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex
open scoped Classical

abbrev Base (S : Set ℂ) : Type := {z : ℂ // z ∉ S}

def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

abbrev Smooth (f : ℂ → ℂ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y]

def IsLocSec (p : Y → Base S) (V : Set ℂ) (s : ℂ → Y) : Prop :=
  IsOpen V ∧ V ∩ S = ∅ ∧ ContinuousOn s V ∧ ∀ z ∈ V, ((p (s z) : Base S) : ℂ) = z

def SmoothY (p : Y → Base S) (b : Y → ℂ) : Prop :=
  ∀ V s, IsLocSec p V s → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b ∘ s) V

def IsHolomorphicOnCover (p : Y → Base S) (W : Set Y) (b : Y → ℂ) : Prop :=
  IsOpen W ∧ ContinuousOn b W ∧ ∀ V s, IsLocSec p V s → s '' V ⊆ W → DifferentiableOn ℂ (b ∘ s) V

def LocIntY (p : Y → Base S) (W : Set Y) (F : Y → ℂ) : Prop :=
  ∀ V s, IsLocSec p V s → s '' V ⊆ W → LocallyIntegrableOn (F ∘ s) V

def trY (p : Y → Base S) (b : Y → ℝ) (z : ℂ) : ℝ :=
  if h : z ∈ S then 0 else ∑ᶠ y ∈ p ⁻¹' {⟨z, h⟩}, b y
def fibreTrace₂ (p : Y → Base S) (b : Y → ℂ) (z : ℂ) : ℂ :=
  if h : z ∈ S then 0 else ∑ᶠ y ∈ p ⁻¹' {⟨z, h⟩}, b y

def dbarOnCover (p : Y → Base S) (b : Y → ℂ) (y : Y) : ℂ :=
  if h : ∃ V s, IsLocSec p V s ∧ ((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y then dbar (b ∘ Classical.choose (Classical.choose_spec h)) (p y) else 0
def dzOnCover (p : Y → Base S) (b : Y → ℂ) (y : Y) : ℂ :=
  if h : ∃ V s, IsLocSec p V s ∧ ((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y then dz (b ∘ Classical.choose (Classical.choose_spec h)) (p y) else 0

structure Cov (S : Set ℂ) (Y : Type) [TopologicalSpace Y] (p : Y → Base S) : Prop where
  fin : S.Finite
  cov : IsCoveringMap p
  fib : ∀ x, (p ⁻¹' {x}).Finite

end NonPolarizableAndCovers

end
