import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Extensions
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FixedCoefficientsMem

open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem closed_k (k : FinitePadicSubfield l) : IsClosed (k.1 : Set ℂ_[l]) := by
  let S : Submodule ℚ_[l] ℂ_[l] := k.1.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[l] S := k.2
  exact (S.complete_of_finiteDimensional).isClosed

theorem mem_of_fixed (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (k : FinitePadicSubfield l) (x : ℂ_[l]) (hx : ∀ σ, IsIsometryFixingField k σ → σ x = x) : x ∈ k.1 := by
  obtain ⟨c, hc⟩ := hAx l
  have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := by have := k.2; infer_instance
  suffices hcl : x ∈ closure (k.1 : Set ℂ_[l]) by rwa [(closed_k k).closure_eq] at hcl
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hΔ : 0 < ε / (2 * (|c| + 1)) := by positivity
  obtain ⟨y, hy, hxy⟩ := hc k.1 halg x _ hΔ (fun σ hσ hf => by
    rw [hx σ ⟨hσ, hf⟩, sub_self, norm_zero]; exact hΔ.le)
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  have h1 : c * (ε / (2 * (|c| + 1))) ≤ |c| * (ε / (2 * (|c| + 1))) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hΔ.le
  have h2 : |c| * (ε / (2 * (|c| + 1))) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  linarith

theorem isIsometryFixingField_one (k : FinitePadicSubfield l) : IsIsometryFixingField k (1 : Au l) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem isIsometryFixingField_mul (k : FinitePadicSubfield l) {σ τ : Au l} (hσ : IsIsometryFixingField k σ) (hτ : IsIsometryFixingField k τ) : IsIsometryFixingField k (σ * τ) :=
  ⟨fun z => by show ‖σ (τ z)‖ = ‖z‖; rw [hσ.1, hτ.1], fun a ha => by show σ (τ a) = a; rw [hτ.2 a ha, hσ.2 a ha]⟩

def orb (k : FinitePadicSubfield l) (z : ℂ_[l]) : Set ℂ_[l] := {w | ∃ σ : Au l, IsIsometryFixingField k σ ∧ σ z = w}

def T (k : FinitePadicSubfield l) (z : ℂ_[l]) : Finset ℂ_[l] := if h : (orb k z).Finite then h.toFinset else ∅

def P (k : FinitePadicSubfield l) (z : ℂ_[l]) : ℂ_[l][X] := ∏ t ∈ T k z, (X - C t)

theorem mem_T (k : FinitePadicSubfield l) (z : ℂ_[l]) (h : (orb k z).Finite) (w : ℂ_[l]) : w ∈ T k z ↔ w ∈ orb k z := by
  simp [T, h]

theorem self_mem (k : FinitePadicSubfield l) (z : ℂ_[l]) (h : (orb k z).Finite) : z ∈ T k z :=
  (mem_T k z h z).mpr ⟨1, isIsometryFixingField_one k, rfl⟩

theorem image_eq (k : FinitePadicSubfield l) (z : ℂ_[l]) (h : (orb k z).Finite) (σ : Au l) (hσ : IsIsometryFixingField k σ) :
    (T k z).image σ = T k z := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨τ, hτ, rfl⟩ := (mem_T k z h t).mp ht
    exact (mem_T k z h _).mpr ⟨σ * τ, isIsometryFixingField_mul k hσ hτ, rfl⟩
  · rw [Finset.card_image_of_injective _ σ.injective]

theorem coeff_fixed (k : FinitePadicSubfield l) (z : ℂ_[l]) (h : (orb k z).Finite) (σ : Au l) (hσ : IsIsometryFixingField k σ) (i : ℕ) :
    σ ((P k z).coeff i) = (P k z).coeff i := by
  have hm : (P k z).map (σ : ℂ_[l] →+* ℂ_[l]) = P k z := by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← image_eq k z h σ hσ]
    rw [Finset.prod_image (fun a _ b _ hab => σ.injective hab)]
    rfl
  have := congrArg (fun p => Polynomial.coeff p i) hm
  simpa [Polynomial.coeff_map] using this

theorem coeff_mem (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (k : FinitePadicSubfield l) (z : ℂ_[l]) (h : (orb k z).Finite) (i : ℕ) :
    (P k z).coeff i ∈ k.1 :=
  mem_of_fixed hAx k _ fun σ hσ => coeff_fixed k z h σ hσ i
