import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexOrder ENNReal Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a12_as
open AutomorphicRepresentationsGL CMBaseChange RankinSelbergTheory.ArchimedeanIwasawa
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one archimedeanAbsDet_unipotent_mul archimedeanAbsDet_pos continuous_archimedeanAbsDet₂ cpow_cont int_sat differentiable_integral_mul_archimedeanAbsDet_cpow sat' norm_archimedeanCharacter)

def ArchimedeanMellinExpBound : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ (n : ℕ) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) (s₀ : ℂ), RankinSelbergTheory.IsSec ν →
  ∃ Ω ∈ 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ L n), ∀ f : RankinSelbergTheory.ArchimedeanGL₃ L n → ℂ, IsKirillovTestFunction Ω f →
    (∀ s : ℂ, Integrable (fun h => f (E.κI h) * (RankinSelbergTheory.adI h : ℂ) ^ s) ν) ∧
    (Differentiable ℂ fun s : ℂ => ∫ h, f (E.κI h) * (RankinSelbergTheory.adI h : ℂ) ^ s ∂ν) ∧
    (∫ h, f (E.κI h) * (RankinSelbergTheory.adI h : ℂ) ^ s₀ ∂ν ≠ 0) ∧
    ∃ C : ℝ, ∀ s : ℂ, ‖∫ h, f (E.κI h) * (RankinSelbergTheory.adI h : ℂ) ^ s ∂ν‖ ≤ C * Real.exp ‖s‖

theorem archimedeanMellinExpBound_of_cmp (hC : CMBaseChange.Cmp) : ArchimedeanMellinExpBound := by
  intro K L _ _ _ _ _ E n ν s₀ hν
  have hκ := κI_cont hC E (n := n)
  have one_cb : RankinSelbergTheory.cb true (1 : RankinSelbergTheory.ArchimedeanGL₃ L n) = 1 := by
    have := (κI_N hC E (n := n) (u := 1) (RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 (one_mem _))).2
    rwa [κI_one] at this
  have Vc : {x : RankinSelbergTheory.ArchimedeanGL₃ L n | ‖RankinSelbergTheory.cb true x - 1‖ < 1 / 8} ∈ 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ L n) := by
    have c : Continuous fun x : RankinSelbergTheory.ArchimedeanGL₃ L n => ‖RankinSelbergTheory.cb true x - 1‖ := ((RankinSelbergTheory.A1.continuous_cb true).sub continuous_const).norm
    exact (isOpen_lt c continuous_const).mem_nhds (by simp [one_cb])
  obtain ⟨W, hW, hW2⟩ := exists_nhds_split_inv Vc
  have O1 : {x : RankinSelbergTheory.ArchimedeanGL₃ K n | ‖((RankinSelbergTheory.adI x : ℝ) : ℂ) ^ s₀ - 1‖ < 1 / 8} ∈ 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ K n) := by
    have c : Continuous fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => ‖((RankinSelbergTheory.adI x : ℝ) : ℂ) ^ s₀ - 1‖ := ((cpow_cont s₀).sub continuous_const).norm
    exact (isOpen_lt c continuous_const).mem_nhds (by simp [archimedeanAbsDet_one])
  have O2 : {x : RankinSelbergTheory.ArchimedeanGL₃ K n | 1 / 2 < RankinSelbergTheory.adI x} ∈ 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ K n) :=
    (isOpen_lt continuous_const continuous_archimedeanAbsDet₂).mem_nhds (by simp [archimedeanAbsDet_one]; norm_num)
  have O3 : {x : RankinSelbergTheory.ArchimedeanGL₃ K n | RankinSelbergTheory.adI x < 2} ∈ 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ K n) :=
    (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const).mem_nhds (by simp [archimedeanAbsDet_one])
  have O4 : E.κI ⁻¹' W ∈ 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ K n) := hκ.continuousAt.preimage_mem_nhds (by rwa [κI_one])
  obtain ⟨O, hO, hOs, cO⟩ := local_compact_nhds (Filter.inter_mem (Filter.inter_mem O1 O2) (Filter.inter_mem O3 O4))
  obtain ⟨Q, cQ, hQ⟩ := exists_compact_mem_nhds (1 : RankinSelbergTheory.ArchimedeanGL₃ L n)
  obtain ⟨V, hV, hB⟩ := exists_nhds_unipotent_descent hC E hO cQ
  refine ⟨Q ∩ V ∩ W, Filter.inter_mem (Filter.inter_mem hQ hV) hW, fun f hf => ?_⟩
  obtain ⟨fc, f1, fN, fs⟩ := hf
  have supp : ∀ x, f (E.κI x) ≠ 0 → 1 / 2 ≤ RankinSelbergTheory.adI x ∧ RankinSelbergTheory.adI x ≤ 2 := by
    intro x hx
    obtain ⟨u, hu, ρ, hρ, e, f0⟩ := fs _ hx
    obtain ⟨u₀, hu₀, o, ho, rfl⟩ := hB x u hu ρ hρ.1 e
    rw [archimedeanAbsDet_unipotent_mul hu₀]
    exact ⟨(hOs ho).1.2.le, (hOs ho).2.1.le⟩
  have main := concl hν cO (fun x hx => ⟨(hOs hx).1.2.le, (hOs hx).2.1.le⟩) (fun x hx => (hOs hx).1.1) (g := fun h => f (E.κI h))
    (fc.comp hκ) (by simp [κI_one, f1]) (fun u hu x => ?_) fun x hx => ?_
  rotate_left
  · obtain ⟨a, b⟩ := κI_N hC E hu
    show f (E.κI (u * x)) = f (E.κI x)
    rw [κI_mul, fN _ a, b, one_mul]
  · obtain ⟨u, hu, ρ, hρ, e, f0⟩ := fs _ hx
    obtain ⟨u₀, hu₀, o, ho, rfl⟩ := hB x u hu ρ hρ.1 e
    have N₀ := (κI_N hC E hu₀).1
    let u' := (E.κI u₀)⁻¹ * u
    have hu' : IsArchimedeanUnitriangular u' := inN_mul (inN_inv N₀) hu
    have eo : E.κI o = u' * ρ := by
      rw [κI_mul] at e
      simp only [u', mul_assoc]
      rw [← e]; group
    have mc : ‖RankinSelbergTheory.cb true u' - 1‖ < 1 / 8 := by
      have := hW2 _ (hOs ho).2.2 _ hρ.2
      rwa [eo, mul_div_cancel_right] at this
    have hre := Complex.le_def.1 f0
    have e1 : f ρ = ((f ρ).re : ℝ) := Complex.ext rfl (by simpa using hre.2.symm)
    refine ⟨u₀, hu₀, o, ho, rfl, (f ρ).re, by simpa using hre.1, RankinSelbergTheory.cb true u', mc, ?_⟩
    show f (E.κI o) = _
    rw [eo, fN _ hu', e1]
    simp [mul_comm]
  obtain ⟨Is, Id, Inz⟩ := main
  refine ⟨Is, Id, Inz, ∫ h, ‖f (E.κI h)‖ ∂ν, fun s => ?_⟩
  have hb : ∀ h, ‖f (E.κI h) * (RankinSelbergTheory.adI h : ℂ) ^ s‖ ≤ ‖f (E.κI h)‖ * Real.exp ‖s‖ := by
    intro h
    by_cases h0 : f (E.κI h) = 0
    · rw [h0]; simp
    obtain ⟨a1, a2⟩ := supp h h0
    have hpos : 0 < RankinSelbergTheory.adI h := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.rpow_def_of_pos hpos]
    refine Real.exp_le_exp.2 ?_
    have hl : |Real.log (RankinSelbergTheory.adI h)| ≤ 1 := by
      rw [abs_le]; constructor
      · have := Real.log_le_log (by norm_num) a1
        have h2 : Real.log (1 / 2) ≥ -1 := by
          rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
        linarith
      · have := Real.log_le_log hpos a2
        linarith [Real.log_two_lt_d9]
    calc Real.log (RankinSelbergTheory.adI h) * s.re ≤ |Real.log (RankinSelbergTheory.adI h) * s.re| := le_abs_self _
      _ = |Real.log (RankinSelbergTheory.adI h)| * |s.re| := abs_mul _ _
      _ ≤ 1 * ‖s‖ := mul_le_mul hl (Complex.abs_re_le_norm s) (abs_nonneg _) zero_le_one
      _ = ‖s‖ := one_mul _
  have hi0 : Integrable (fun h => f (E.κI h)) ν := by simpa using Is 0
  calc ‖∫ h, f (E.κI h) * (RankinSelbergTheory.adI h : ℂ) ^ s ∂ν‖ ≤ ∫ h, ‖f (E.κI h)‖ * Real.exp ‖s‖ ∂ν :=
        norm_integral_le_of_norm_le (hi0.norm.mul_const _) (.of_forall hb)
    _ = (∫ h, ‖f (E.κI h)‖ ∂ν) * Real.exp ‖s‖ := integral_mul_const _ _

end ArtinGaloisProofs.a12_as
