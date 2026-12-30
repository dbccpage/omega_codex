import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Extensions
noncomputable section
open Classical
namespace PadicSections.G.PrimeDegreeCyclicExtension
open PadicSections.G.SectionDatumSenTheory PadicSections.G.SenCyclotomicExtensions

variable {l : ℕ} [Fact l.Prime]

theorem isIsometryFixing_one (k : FinitePadicSubfield l) : IsIsometryFixingField k (1 : Au l) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem isIsometryFixing_mul {k : FinitePadicSubfield l} {σ τ : Au l} (h1 : IsIsometryFixingField k σ) (h2 : IsIsometryFixingField k τ) : IsIsometryFixingField k (σ * τ) :=
  ⟨fun z => by show ‖σ (τ z)‖ = ‖z‖; rw [h1.1, h2.1],
   fun a ha => by show σ (τ a) = a; rw [h2.2 a ha, h1.2 a ha]⟩

theorem isIsometryFixing_inv {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ :=
  ⟨fun z => by
    show ‖σ.symm z‖ = ‖z‖
    have := h.1 (σ.symm z); rw [σ.apply_symm_apply] at this; exact this.symm,
   fun a ha => by show σ.symm a = a; exact σ.symm_apply_eq.2 (h.2 a ha).symm⟩

theorem Gk_pow_of_Gk {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) (n : ℕ) : IsIsometryFixingField k (σ ^ n) := by
  induction n with
  | zero => simpa using isIsometryFixing_one k
  | succ n ih => rw [pow_succ]; exact isIsometryFixing_mul ih h

theorem isIsometryFixing_of_le {k K : FinitePadicSubfield l} (h : k.1 ≤ K.1) {σ : Au l} (hσ : IsIsometryFixingField K σ) : IsIsometryFixingField k σ :=
  ⟨hσ.1, fun a ha => hσ.2 a (h ha)⟩

theorem pow_fix {σ : Au l} {x : ℂ_[l]} (h : σ x = x) (n : ℕ) : (σ ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ]; show (σ ^ n) (σ x) = x; rw [h, ih]

theorem fixIn (hAx : AxLemma₄) (K : FinitePadicSubfield l) {x : ℂ_[l]} (h : ∀ σ, IsIsometryFixingField K σ → σ x = x) : x ∈ K.1 := by
  obtain ⟨c, hc⟩ := hAx l
  have := K.2
  have hcl : IsClosed (K.1 : Set ℂ_[l]) := by
    have := Submodule.closed_of_finiteDimensional (K.1.toSubalgebra.toSubmodule)
    simpa using this
  suffices hm : x ∈ closure (K.1 : Set ℂ_[l]) by rw [hcl.closure_eq] at hm; exact hm
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hΔ : 0 < ε / (|c| + 1) := by positivity
  obtain ⟨y, hy, hxy⟩ := hc K.1 (Algebra.IsAlgebraic.of_finite _ _) x _ hΔ
    (fun σ hσ hfix => by rw [h σ ⟨hσ, hfix⟩, sub_self, norm_zero]; exact hΔ.le)
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  have h1 : c * (ε / (|c| + 1)) ≤ |c| * (ε / (|c| + 1)) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hΔ.le
  have h2 : |c| * (ε / (|c| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg c]
  linarith

section E
variable {k K : FinitePadicSubfield l} {η : Au l → ZMod l} {τ : Au l}

theorem eta_mul (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) {σ ρ : Au l} (h1 : IsIsometryFixingField k σ) (h2 : IsIsometryFixingField k ρ) :
    η (σ * ρ) = η σ + η ρ := by
  have := hC.1.2 σ ρ h1 h2; simpa using this

theorem eta_one (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) : η 1 = 0 := by
  have h := eta_mul hC (isIsometryFixing_one k) (isIsometryFixing_one k)
  rw [mul_one] at h
  have h' : η 1 + η 1 = η 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

theorem eta_inv (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) {σ : Au l} (h : IsIsometryFixingField k σ) : η σ⁻¹ = -η σ := by
  have h1 := eta_mul hC (isIsometryFixing_inv h) h
  rw [inv_mul_cancel, eta_one hC] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

theorem eta_pow (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) (n : ℕ) : η (τ ^ n) = n := by
  induction n with
  | zero => simpa using eta_one hC
  | succ n ih => rw [pow_succ, eta_mul hC (Gk_pow_of_Gk hC.2.2.1 n) hC.2.2.1, ih, hC.2.2.2.1]; push_cast; ring

theorem decomp (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) {σ : Au l} (hσ : IsIsometryFixingField k σ) : IsIsometryFixingField K ((τ ^ (η σ).val)⁻¹ * σ) := by
  have hτ := hC.2.2.1
  have hg : IsIsometryFixingField k ((τ ^ (η σ).val)⁻¹ * σ) := isIsometryFixing_mul (isIsometryFixing_inv (Gk_pow_of_Gk hτ _)) hσ
  refine (hC.2.2.2.2 _ hg).1 ?_
  rw [eta_mul hC (isIsometryFixing_inv (Gk_pow_of_Gk hτ _)) hσ, eta_inv hC (Gk_pow_of_Gk hτ _), eta_pow hC, ZMod.natCast_zmod_val]
  ring

theorem apply_mem_cyclicExtension (hAx : AxLemma₄) (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) {σ : Au l} (hσ : IsIsometryFixingField k σ) {x : ℂ_[l]} (hx : x ∈ K.1) :
    σ x ∈ K.1 := by
  apply fixIn hAx K
  intro ρ hρ
  have hρk : IsIsometryFixingField k ρ := isIsometryFixing_of_le hC.2.1 hρ
  have hc : IsIsometryFixingField k (σ⁻¹ * ρ * σ) := isIsometryFixing_mul (isIsometryFixing_mul (isIsometryFixing_inv hσ) hρk) hσ
  have h0 : η (σ⁻¹ * ρ * σ) = 0 := by
    rw [eta_mul hC (isIsometryFixing_mul (isIsometryFixing_inv hσ) hρk) hσ, eta_mul hC (isIsometryFixing_inv hσ) hρk, eta_inv hC hσ,
      (hC.2.2.2.2 ρ hρk).2 hρ]
    ring
  have hK : σ.symm (ρ (σ x)) = x := ((hC.2.2.2.2 _ hc).1 h0).2 x hx
  calc ρ (σ x) = σ (σ.symm (ρ (σ x))) := (σ.apply_symm_apply _).symm
    _ = σ x := by rw [hK]

theorem mem_base_of_generator_fixed (hAx : AxLemma₄) (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) {x : ℂ_[l]} (hx : x ∈ K.1) (h : τ x = x) : x ∈ k.1 := by
  apply fixIn hAx k
  intro σ hσ
  have hK : ((τ ^ (η σ).val)⁻¹ * σ) x = x := (decomp hC hσ).2 x hx
  have e : σ = τ ^ (η σ).val * ((τ ^ (η σ).val)⁻¹ * σ) := (mul_inv_cancel_left _ _).symm
  rw [e]
  show (τ ^ (η σ).val) (((τ ^ (η σ).val)⁻¹ * σ) x) = x
  rw [hK, pow_fix h]

theorem pow_prime_apply_eq_of_mem (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) {x : ℂ_[l]} (hx : x ∈ K.1) : (τ ^ l) x = x := by
  have hg := Gk_pow_of_Gk hC.2.2.1 l
  have h0 : η (τ ^ l) = 0 := by rw [eta_pow hC]; exact ZMod.natCast_self l
  exact ((hC.2.2.2.2 _ hg).1 h0).2 x hx

theorem pow_ne (hC : IsCyclicPrimeDegreeExtension₂ k K η τ) {i : ℕ} (h0 : 0 < i) (hi : i < l) : ∃ x ∈ K.1, (τ ^ i) x ≠ x := by
  by_contra hne
  push Not at hne
  have hg := Gk_pow_of_Gk hC.2.2.1 i
  have hK : IsIsometryFixingField K (τ ^ i) := ⟨hg.1, fun a ha => hne a ha⟩
  have h1 := (hC.2.2.2.2 _ hg).2 hK
  rw [eta_pow hC] at h1
  have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff (ZMod l) l i).1 h1)
  omega

end E

end PadicSections.G.PrimeDegreeCyclicExtension
