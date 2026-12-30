import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.ValuationSubringDivisibility

noncomputable section

open Classical

namespace PadicSections.G.ReductionLinearCombination

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FunctionReductionAdditive

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {s : Sp Ω} {L0 : IntermediateField K Ω}

theorem red_const (hc : ∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩)) (a : Ω) (h : a ∈ s.w) :
    Red rd (algebraMap Ω C.F a) (algebraMap Ω C.F (s.ρ ⟨a, h⟩)) := hc a h

theorem red_comb (hc : ∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩))
    (hfix : ∀ f ∈ C.FunctionSubfieldOver L0, ∃ h : f ∈ u, rd ⟨f, h⟩ = f) {n : ℕ} (c : Fin n → Ω)
    (hcw : ∀ i, c i ∈ s.w) (e : Fin n → C.F) (he : ∀ i, e i ∈ C.FunctionSubfieldOver L0) :
    Red rd (∑ i, c i • e i) (∑ i, s.ρ ⟨c i, hcw i⟩ • e i) := by
  apply red_sum
  intro i
  rw [Algebra.smul_def, Algebra.smul_def]
  exact red_mul (red_const hc _ _) (hfix _ (he i))

theorem rho_zero_of_not_mem {a : Ω} (ha : a ∉ s.w) : ∃ h : a⁻¹ ∈ s.w, s.ρ ⟨a⁻¹, h⟩ = 0 := by
  have hi : a⁻¹ ∈ s.w := (s.w.mem_or_inv_mem a).resolve_left ha
  refine ⟨hi, ?_⟩
  by_contra h0
  have hu : IsUnit (⟨a⁻¹, hi⟩ : s.w) := by
    have := s.loc
    exact IsLocalHom.map_nonunit _ (Ne.isUnit h0)
  obtain ⟨v, hv⟩ := hu
  apply ha
  have hva : ((v : s.w) : Ω) = a⁻¹ := congrArg Subtype.val hv
  have h1 : (((v⁻¹ : s.wˣ) : s.w) : Ω) * ((v : s.w) : Ω) = 1 := by
    rw [← Subring.coe_mul, Units.inv_mul]
    rfl
  rw [hva] at h1
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have : (((v⁻¹ : s.wˣ) : s.w) : Ω) = a := (mul_inv_eq_one₀ ha0).1 h1
  exact this ▸ ((v⁻¹ : s.wˣ) : s.w).2

theorem coef_mem (hc : ∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩))
    (hfix : ∀ f ∈ C.FunctionSubfieldOver L0, ∃ h : f ∈ u, rd ⟨f, h⟩ = f) {n : ℕ} (e : Fin n → C.F)
    (he : ∀ i, e i ∈ C.FunctionSubfieldOver L0) (hli : LinearIndependent Ω e) (d : Fin n → Ω)
    (hd : ∑ i, d i • e i ∈ u) : ∀ i, d i ∈ s.w := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i₀, hi₀⟩ := hneg
  have hne : ∃ i, d i ≠ 0 := ⟨i₀, fun h => hi₀ (h ▸ s.w.zero_mem)⟩
  obtain ⟨j, hj0, hj⟩ := exists_max (w := s.w) d hne
  have hjw : d j ∉ s.w := by
    intro hjw
    apply hi₀
    have := s.w.mul_mem _ _ (hj i₀) hjw
    rwa [div_mul_cancel₀ _ hj0] at this
  obtain ⟨hinv, hρ⟩ := rho_zero_of_not_mem hjw
  have h1 : Red rd (algebraMap Ω C.F (d j)⁻¹ * ∑ i, d i • e i) (algebraMap Ω C.F 0 * rd ⟨_, hd⟩) :=
    red_mul (hρ ▸ red_const hc _ hinv) ⟨hd, rfl⟩
  rw [map_zero, zero_mul] at h1
  have heq : algebraMap Ω C.F (d j)⁻¹ * ∑ i, d i • e i = ∑ i, (d i / d j) • e i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (d i)]
  rw [heq] at h1
  have h2 := red_comb hc hfix (fun i => d i / d j) hj e he
  have h3 := red_unique h2 h1
  have h4 := (Fintype.linearIndependent_iff.1 hli) _ h3 j
  have h5 : (⟨d j / d j, hj j⟩ : s.w) = 1 := Subtype.ext (div_self hj0)
  rw [h5, map_one] at h4
  exact one_ne_zero h4

theorem coef_red_ne (hc : ∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩))
    (hfix : ∀ f ∈ C.FunctionSubfieldOver L0, ∃ h : f ∈ u, rd ⟨f, h⟩ = f) {n : ℕ} (e : Fin n → C.F)
    (he : ∀ i, e i ∈ C.FunctionSubfieldOver L0) (hli : LinearIndependent Ω e) (c : Fin n → Ω)
    (hcw : ∀ i, c i ∈ s.w) (j : Fin n) (hj : c j = 1) :
    Red rd (∑ i, c i • e i) (∑ i, s.ρ ⟨c i, hcw i⟩ • e i) ∧ ∑ i, s.ρ ⟨c i, hcw i⟩ • e i ≠ 0 := by
  refine ⟨red_comb hc hfix c hcw e he, fun h0 => ?_⟩
  have h4 := (Fintype.linearIndependent_iff.1 hli) _ h0 j
  have h5 : (⟨c j, hcw j⟩ : s.w) = 1 := Subtype.ext hj
  rw [h5, map_one] at h4
  exact one_ne_zero h4

end PadicSections.G.ReductionLinearCombination
