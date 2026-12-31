import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.PeriodicCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicFourierSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

theorem mean (hA : AdelicAverageProperties k ι) : Mean (avg (k := k) (ι := ι)) := by
  refine ⟨fun F G hF hG => ?_, fun c F => ?_, hA.le, fun F => ?_⟩
  · exact integral_add (hA.int F hF) (hA.int G hG)
  · exact integral_const_mul c F
  · exact integral_conj

theorem avg_one (hp : St_psi) (hA : AdelicAverageProperties k ι) : avg (ch (0 : ι → k)) = 1 := by
  have := hA.prob
  have h : ch (0 : ι → k) = fun _ => (1 : ℂ) := funext fun x => (chr hp).zero x
  rw [h]; unfold avg; simp

theorem average_rationalCharacter_eq_zero (hb : St_bas) (hp : St_psi) (hA : AdelicAverageProperties k ι) (ξ : ι → k) (hξ : ξ ≠ 0) : avg (ch ξ) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
  obtain ⟨z, hz⟩ := psi_ne (k := k) hb hp
  set y : ι → Ad k := Pi.single i (algebraMap k (Ad k) (ξ i)⁻¹ * z) with hy
  have h1 : ch ξ y = psi z := by
    show psi _ = _
    rw [hy, dotProduct_single, ra, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hi, map_one, one_mul]
  have h2 := hA.shift (ch ξ) y ((chr hp).c ξ) (per_of_inv hp _ fun x y h => h ξ)
  have h3 : (fun x => ch ξ (x + y)) = fun x => psi z * ch ξ x := funext fun x => by
    rw [rationalCharacter_add hp, h1, mul_comm]
  rw [h3, (mean hA).smul] at h2
  have h4 : (psi z - 1) * avg (ch ξ) = 0 := by rw [sub_mul, h2, one_mul, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hz)

theorem eq_zero_of_average_mul_conj_eq_zero (hA : AdelicAverageProperties k ι) (H : (ι → Ad k) → ℂ) (hH : Continuous H) (h0 : avg (fun x => H x * conj (H x)) = 0)
    (x : ι → Ad k) (hx : x ∈ Set.univ.pi fun _ : ι => interior (D0 k)) : H x = 0 := by
  have := hA.haar
  have e : (fun x => H x * conj (H x)) = fun x => ((‖H x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hi : IntegrableOn (fun x => ‖H x‖ ^ 2) (Set.univ.pi fun _ => D0 k) (muP k ι) := by
    have := (hA.int (fun x => H x * conj (H x)) (hH.mul (continuous_conj.comp hH))).norm
    simpa [pow_two, IntegrableOn] using this
  unfold avg at h0
  rw [e, integral_complex_ofReal, Complex.ofReal_eq_zero,
    setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hi] at h0
  have hsub : (Set.univ.pi fun _ : ι => interior (D0 k)) ⊆ Set.univ.pi fun _ => D0 k :=
    Set.pi_mono fun _ _ => interior_subset
  have h1 := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub h0)
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_interior) (hH.norm.pow 2).continuousOn continuousOn_const hx
  have h2 : ‖H x‖ ^ 2 = 0 := h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

theorem pos (hsa : St_sa) (hp : St_psi) (hA : AdelicAverageProperties k ι) (G : (ι → Ad k) → ℂ) (hG : Continuous G)
    (hi : ∀ x y, (∀ ξ, ch ξ x = ch ξ y) → G x = G y) (h0 : avg (fun x => G x * conj (G x)) = 0)
    (x : ι → Ad k) : G x = 0 := by
  obtain ⟨a, ha⟩ := (hsa k).2.2.2.1
  have hP : Per fun x => G x * conj (G x) := fun η x => by
    have := per_of_inv hp G hi η x
    simp only [this]
  have h1 := hA.shift (fun x => G x * conj (G x)) (x - fun _ => a) (hG.mul (continuous_conj.comp hG)) hP
  rw [h0] at h1
  have h2 := eq_zero_of_average_mul_conj_eq_zero hA (fun z => G (z + (x - fun _ => a))) (hG.comp (continuous_id.add continuous_const)) h1
    (fun _ => a) (fun _ _ => ha)
  simpa using h2

theorem main : St_bas → St_box → St_sa → St_psi → St_sep → St_avg → St_four := by
  intro hb hbox hsa hp hsep havg k _ _ _ ι _ F hF hP hs x
  obtain ⟨R, hR⟩ := cover (k := k) (ι := ι) hsa hp
  exact four_abs ch (chr hp) (mean (havg k ι)) _ (isCompact_univ_pi fun _ => hbox k R) hR
    (average_rationalCharacter_eq_zero hb hp (havg k ι)) (avg_one hp (havg k ι)) (pos hsa hp (havg k ι)) F hF (inv_of_per hp hsep F hP) hs x

end GeneralLinearForms.Proofs₂.AdelicFourierSeries
