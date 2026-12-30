import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.Nonzero

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ht_norm {v : Pl k} (hq : 1 < q v) {z : ℂ} (hz : z ≠ 0) : ‖z‖ = q v ^ ht v z := by
  have h0 : 0 < q v := by linarith
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq).ne'
  rw [Real.rpow_def_of_pos h0, ht, mul_div_cancel₀ _ hl, Real.exp_log (norm_pos_iff.2 hz)]

theorem ht_zero {v : Pl k} (hq : 1 < q v) {z : ℂ} (hz : z ≠ 0) (h : ht v z = 0) : ‖z‖ = 1 := by
  rw [ht_norm hq hz, h, Real.rpow_zero]

theorem ht_one {v : Pl k} {z : ℂ} (h : ‖z‖ = 1) : ht v z = 0 := by rw [ht, h, Real.log_one, zero_div]

theorem ht_mirror (v : Pl k) (z : ℂ) : ht v (conj z)⁻¹ = - ht v z := by
  rw [ht, ht, norm_inv, RCLike.norm_conj, Real.log_inv, neg_div]

theorem mirror_eq {u : Pl k} (hq : 1 < q u) {p f : ℕ} (hp : 0 < p) (e : q u = (p : ℝ) ^ f) {z : ℂ} (hz : z ≠ 0) :
    z = (((p : ℝ) ^ (2 * ht u z) : ℝ) : ℂ) ^ f * (conj z)⁻¹ := by
  have hp' : (0 : ℝ) ≤ p := by positivity
  have h1 : ((p : ℝ) ^ (2 * ht u z)) ^ f = ‖z‖ ^ 2 := by
    rw [ht_norm hq hz, e, ← Real.rpow_natCast, ← Real.rpow_mul hp', ← Real.rpow_natCast ((p : ℝ)), ← Real.rpow_mul hp', ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hp']
    congr 1; push_cast; ring
  have hc : conj z ≠ 0 := by simpa using hz
  rw [← Complex.ofReal_pow, h1, eq_mul_inv_iff_mul_eq₀ hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem pair {u : Pl k} (hq : 1 < q u) {p f : ℕ} (hp : 0 < p) (e : q u = (p : ℝ) ^ f) {b : Fin m → ℂ}
    (h0 : (0 : ℂ) ∉ Finset.univ.val.map b) (hm : (Finset.univ.val.map b).map (fun z => (conj z)⁻¹) = Finset.univ.val.map b)
    {h : ℝ} (hh : h ≠ 0) (hz : h ∈ (Finset.univ.val.map b).map (ht u)) :
    ∃ i j, i ≠ j ∧ b i = (((p : ℝ) ^ (2 * h) : ℝ) : ℂ) ^ f * b j := by
  obtain ⟨z, hw, rfl⟩ := Multiset.mem_map.1 hz
  have hz' : (conj z)⁻¹ ∈ Finset.univ.val.map b := by
    rw [← hm]; exact Multiset.mem_map_of_mem _ hw
  have z0 : z ≠ 0 := fun e => h0 (e ▸ hw)
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hw
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hz'
  refine ⟨i, j, fun e => hh ?_, by rw [hi, hj]; exact mirror_eq hq hp e z0⟩
  have := ht_mirror u z
  rw [← hj, ← e, hi] at this
  linarith

theorem exPar [IsTotallyReal k] (q3 : NumberFieldPlaces.St_q3) (f : Form k) (hf : Eigen f) (T : Finset (Pl k)) (β : Sys k) (hβ : ∀ u ∈ T, Sat u f.φ (β u))
    (G : ℕ → Prop) (hG : ∀ p, G p → p.Prime ∧ ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → u ∈ T) :
    ∃ (S'' : Finset (Pl k)) (b : Sys k), LevelPlaces S'' ∧ (∀ w : Pl k, ∀ p, G p → (p : 𝓞 k) ∈ w.asIdeal → w ∉ S'') ∧ Par f S'' b ∧ (∀ u ∈ T, b u = β u) ∧
      ∀ u ∉ T, (∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1) → ∀ z ∈ b u, ‖z‖ = 1 := by
  have hfin : {u : Pl k | ¬ ∃ a, Sat u f.φ a}.Finite := hf
  obtain ⟨S'', h1, h2, h3⟩ := exS q3 hfin.toFinset T (fun u hu hT => (hfin.mem_toFinset.1 hu) ⟨_, hβ u hT⟩) G hG
  refine ⟨S'', fun u => if u ∈ T then β u else if h : ∃ a, Sat u f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 then h.choose else
    if h : ∃ a, Sat u f.φ a then h.choose else 0, h1, h3, fun u hu => ?_, fun u hu => if_pos hu, fun u hu h => ?_⟩
  · have hex : ∃ a, Sat u f.φ a := by
      by_contra hn
      exact hu (h2 (hfin.mem_toFinset.2 hn))
    show Sat u f.φ (if u ∈ T then β u else _)
    split_ifs with a1 a2
    · exact hβ u a1
    · exact a2.choose_spec.1
    · exact hex.choose_spec
  · show ∀ z ∈ (if u ∈ T then β u else _), ‖z‖ = 1
    rw [if_neg hu, dif_pos h]
    exact h.choose_spec.2

end GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
