import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Cover
import Gln.AbcConjecture.NumberFields.Torelli.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open Moduli Series Polynomial Topology Filter ComplexConjugate
open AbcNumberFields.Torelli (dz dzBar)
open scoped ContDiff Real

variable {G : Type} [Group G] {n : ℕ}

section ring
variable {A : Type} [CommRing A] (W : Cover G n A) (Δ : A[X])

theorem poly_mem_ring (q : A[X]) : poly q ∈ W.ring :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 W.coord_mem) (aeval_mem_adjoin_singleton A _)

def etaleRing : Subalgebra A (Series G n A) where
  carrier := {f | ∃ m : ℕ, poly Δ ^ m * f ∈ W.ring}
  mul_mem' := by
    rintro f f' ⟨m, h⟩ ⟨m', h'⟩
    exact ⟨m + m', by convert mul_mem h h' using 1; ring⟩
  add_mem' := by
    rintro f f' ⟨m, h⟩ ⟨m', h'⟩
    refine ⟨m + m', ?_⟩
    convert add_mem (mul_mem (pow_mem (poly_mem_ring W Δ) m') h)
      (mul_mem (pow_mem (poly_mem_ring W Δ) m) h') using 1
    ring
  algebraMap_mem' a := ⟨0, by simp⟩

theorem ring_le_etaleRing : W.ring ≤ etaleRing W Δ := fun _ h => ⟨0, by simpa using h⟩

variable {W Δ} in
theorem smul_mem_etaleRing (γ : G) {f : Series G n A} (h : f ∈ etaleRing W Δ) : γ • f ∈ etaleRing W Δ := by
  obtain ⟨m, h⟩ := h
  have hΔ : γ • (poly Δ : Series G n A) = poly Δ :=
    (aeval_algHom_apply (MulSemiringAction.toAlgHom A (Series G n A) γ) coord Δ).symm
  exact ⟨m, by simpa only [smul_mul', smul_pow', hΔ] using W.smul_mem γ _ h⟩

end ring

variable (W : Cover G n ℂ) (Δ : ℂ[X])

abbrev Point := etaleRing W Δ →ₐ[ℂ] ℂ

variable {W Δ}

open Classical in
def value (φ : Point W Δ) (f : Series G n ℂ) : ℂ := if h : f ∈ etaleRing W Δ then φ ⟨f, h⟩ else 0

theorem value_eq (φ : Point W Δ) {f : Series G n ℂ} (h : f ∈ etaleRing W Δ) : value φ f = φ ⟨f, h⟩ := by
  simp [value, h]

theorem point_ext {φ φ' : Point W Δ} (h : ∀ f, value φ f = value φ' f) : φ = φ' :=
  AlgHom.ext fun f => by simpa only [value_eq _ f.2] using h f

def deck (γ : G) (φ : Point W Δ) : Point W Δ :=
  φ.comp (((MulSemiringAction.toAlgHom ℂ (Series G n ℂ) γ).comp (etaleRing W Δ).val).codRestrict _
    fun f => smul_mem_etaleRing γ f.2)

@[simp] theorem value_deck (γ : G) (φ : Point W Δ) (f : Series G n ℂ) :
    value (deck γ φ) f = value φ (γ • f) := by
  by_cases h : f ∈ etaleRing W Δ
  · rw [value_eq _ h, value_eq _ (smul_mem_etaleRing γ h)]
    rfl
  · have : γ • f ∉ etaleRing W Δ := fun h' => h (by simpa using smul_mem_etaleRing γ⁻¹ h')
    simp [value, h, this]

theorem value_deck_coord (γ : G) (φ : Point W Δ) : value (deck γ φ) coord = value φ coord := value_deck ..

theorem deck_deck (γ γ' : G) (φ : Point W Δ) : deck γ' (deck γ φ) = deck (γ * γ') φ :=
  point_ext fun f => by simp [mul_smul]

@[simp] theorem deck_one (φ : Point W Δ) : deck 1 φ = φ := point_ext fun f => by simp

structure IsSheet (s : ℂ → Point W Δ) (c : ℂ) : Prop where
  coord : ∀ᶠ z in 𝓝 c, value (s z) coord = z
  continuousAt : ∀ f, ContinuousAt (fun z => value (s z) f) c

structure IsLogDerivative (a : Point W Δ → ℂ) (α : Point W Δ → ℂ × ℂ) : Prop where
  ne_zero : ∀ φ, a φ ≠ 0
  support : ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, Δ.eval z ≠ 0) ∧ ∀ φ, value φ coord ∉ K → a φ = 1 ∧ α φ = 0
  sheet : ∀ s c, IsSheet s c → ContDiffAt ℝ ∞ (fun z => a (s z)) c ∧
    dz (fun z => a (s z)) c = π * a (s c) * (α (s c)).1 ∧ dzBar (fun z => a (s z)) c = π * a (s c) * (α (s c)).2

theorem IsLogDerivative.mul {a b : Point W Δ → ℂ} {α β : Point W Δ → ℂ × ℂ} (h : IsLogDerivative a α)
    (h' : IsLogDerivative b β) : IsLogDerivative (a * b) (α + β) where
  ne_zero φ := mul_ne_zero (h.ne_zero φ) (h'.ne_zero φ)
  support := by
    obtain ⟨K, h₁, h₂, h₃⟩ := h.support
    obtain ⟨K', h₁', h₂', h₃'⟩ := h'.support
    refine ⟨K ∪ K', h₁.union h₁', fun z hz => hz.elim (h₂ z) (h₂' z), fun φ hφ => ?_⟩
    simp [h₃ φ fun h => hφ (.inl h), h₃' φ fun h => hφ (.inr h)]
  sheet s c hs := by
    obtain ⟨h₁, h₂, h₃⟩ := h.sheet s c hs
    obtain ⟨h₁', h₂', h₃'⟩ := h'.sheet s c hs
    have e := fderiv_fun_mul (h₁.differentiableAt (by simp)) (h₁'.differentiableAt (by simp))
    simp only [dz, dzBar] at h₂ h₃ h₂' h₃'
    refine ⟨h₁.mul h₁', ?_, ?_⟩
    · simp [dz, e]
      linear_combination b (s c) * h₂ + a (s c) * h₂'
    · simp [dzBar, e]
      linear_combination b (s c) * h₃ + a (s c) * h₃'

theorem IsLogDerivative.inv {a : Point W Δ → ℂ} {α : Point W Δ → ℂ × ℂ} (h : IsLogDerivative a α) :
    IsLogDerivative a⁻¹ (-α) where
  ne_zero φ := inv_ne_zero (h.ne_zero φ)
  support := by simpa using h.support
  sheet s c hs := by
    obtain ⟨h₁, h₂, h₃⟩ := h.sheet s c hs
    have h₀ := h.ne_zero (s c)
    have e : fderiv ℝ (fun z => (a (s z))⁻¹) c = _ :=
      ((hasDerivAt_inv h₀).comp_hasFDerivAt c (h₁.differentiableAt (by simp)).hasFDerivAt).fderiv
    simp only [dz, dzBar] at h₂ h₃
    refine ⟨h₁.inv h₀, ?_, ?_⟩
    · simp [dz, e]
      field_simp
      linear_combination -2 * h₂
    · simp [dzBar, e]
      field_simp
      linear_combination -2 * h₃

variable (W Δ) in
def cocycles : AddSubgroup (Point W Δ → ℂ × ℂ) where
  carrier := {α | ∃ a, IsLogDerivative a α}
  zero_mem' := ⟨1, by simp, ⟨∅, by simp⟩, by simp [dz, dzBar, contDiffAt_const]⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.inv⟩

theorem IsSheet.deck {s : ℂ → Point W Δ} {c : ℂ} (h : IsSheet s c) (γ : G) : IsSheet (deck γ ∘ s) c :=
  ⟨h.coord.mono fun _ hz => (value_deck_coord ..).trans hz, fun f => by simpa using h.continuousAt (γ • f)⟩

theorem comp_deck_mem {α : Point W Δ → ℂ × ℂ} (h : α ∈ cocycles W Δ) (γ : G) : α ∘ deck γ ∈ cocycles W Δ := by
  obtain ⟨a, h₀, ⟨K, h₁, h₂, h₃⟩, h⟩ := h
  exact ⟨a ∘ deck γ, fun _ => h₀ _, ⟨K, h₁, h₂, fun φ hφ => h₃ _ (by rwa [value_deck_coord])⟩,
    fun s c hs => h _ c (hs.deck γ)⟩

def integral (f : Point W Δ → ℂ) : ℂ := ∫ z : ℂ, ∑ᶠ (φ : Point W Δ) (_ : value φ coord = z), f φ

theorem integral_deck (f : Point W Δ → ℂ) (γ : G) : (integral fun φ => f (deck γ φ)) = integral f := by
  unfold integral
  congr 1 with z
  refine finsum_eq_of_bijective (deck γ) (Function.bijective_iff_has_inverse.2
    ⟨deck γ⁻¹, fun φ => by simp [deck_deck], fun φ => by simp [deck_deck]⟩) fun φ => ?_
  rw [value_deck_coord]

variable (W Δ) in
def hodge (u u' : Series G n ℂ) : ℂ := integral fun φ : Point W Δ => conj (value φ u) * value φ u'

def period (α : Point W Δ → ℂ × ℂ) (u : Series G n ℂ) : ℂ := -integral fun φ => (α φ).2 * value φ u

def cup (α β : Point W Δ → ℂ × ℂ) : ℂ :=
  (integral fun φ => (α φ).1 * (β φ).2 - (α φ).2 * (β φ).1) / (2 * Complex.I)

theorem hodge_smul (γ : G) (u u' : Series G n ℂ) : hodge W Δ (γ • u) (γ • u') = hodge W Δ u u' := by
  simpa only [value_deck, hodge] using integral_deck (fun φ : Point W Δ => conj (value φ u) * value φ u') γ

theorem period_smul (γ : G) (α : Point W Δ → ℂ × ℂ) (u : Series G n ℂ) :
    period (α ∘ deck γ) (γ • u) = period α u := by
  simpa [period] using integral_deck (fun φ => (α φ).2 * value φ u) γ

end MainClauses.AnabelianReciprocity.Forms.Prym.Families
