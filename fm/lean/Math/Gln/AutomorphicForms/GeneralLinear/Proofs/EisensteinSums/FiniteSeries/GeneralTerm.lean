import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.ZeroTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}

theorem mul_pow_mul_inv_pow_le_of_two_le (c0 c1 L h : ℝ) (B s m : ℕ) (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (hL : 2 ≤ L) (hh1 : 1 ≤ h) (hle : h ≤ c1 * L) :
    (c0 * L) ^ B * (L ^ (B + s + m))⁻¹ ≤ c0 ^ B * c1 ^ s * (2 ^ m)⁻¹ * (h ^ s)⁻¹ := by
  have Lp : 0 < L := by linarith
  have hp : 0 < h := by linarith
  have e : (c0 * L) ^ B * (L ^ (B + s + m))⁻¹ = c0 ^ B * (L ^ s)⁻¹ * (L ^ m)⁻¹ := by
    rw [mul_pow, pow_add, pow_add]; field_simp
  have a1 : (L ^ s)⁻¹ ≤ c1 ^ s * (h ^ s)⁻¹ := by
    have : h ^ s ≤ c1 ^ s * L ^ s := by rw [← mul_pow]; exact pow_le_pow_left₀ hp.le hle s
    calc (L ^ s)⁻¹ = h ^ s * ((L ^ s)⁻¹ * (h ^ s)⁻¹) := by field_simp
      _ ≤ (c1 ^ s * L ^ s) * ((L ^ s)⁻¹ * (h ^ s)⁻¹) := by gcongr
      _ = c1 ^ s * (h ^ s)⁻¹ := by field_simp
  have a2 : (L ^ m)⁻¹ ≤ (2 ^ m)⁻¹ := by gcongr
  rw [e]
  calc c0 ^ B * (L ^ s)⁻¹ * (L ^ m)⁻¹ ≤ c0 ^ B * (c1 ^ s * (h ^ s)⁻¹) * (2 ^ m)⁻¹ := by gcongr
    _ = _ := by ring

theorem term [AdeleTopologyProperties k] (hq : NumberFieldPlaces.St_q1) (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hps : St_psi) (hht : GodementJacquet.St_ht) (hmin : EisensteinSums.St_min) (hU : BigCellFactorsUnique) (hF : BigCellSectionWellDefined)
    (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (W : G k i → ℂ) (W' : G k l → ℂ) (E : EisensteinWhittakerCoefficientData c S M b W W') (C : ℝ) (B : ℕ)
    (hB : ∀ (z : ℂ) (D : BigCellDecomposition₂ k i l), D.IsAdaptedToPlaces S → ‖D.vl S M b W W' z‖ ≤ C * hh D.el ^ B * Real.exp (-z.re * lnd D.d)) (C' : ℝ) (hC' : 0 ≤ C')
    (z : ℂ) (ξ : Blk (i + l) l → k) (hξ : (fun p => algebraMap k (Ad k) (ξ p)) ∉ AdelicBlockBox S M) :
    UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin ξ) = 0 ∨ ∃ t : ℝ, 2 ≤ Real.exp t ∧
      ‖UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin ξ)‖ ≤ |C| * (hh (wb i l : G k (i + l)) * (1 + 2 * (‖(1 : Matrix (Fin (i + l)) (Fin (i + l)) (EE k))‖ + (i + l : ℕ) * 0)) * Real.exp t) ^ B * Real.exp (-z.re * t) ∧
      ∀ x : Blk (i + l) l → k, (fun p => algebraMap k (Ad k) (x p)) ∈ AdelicBlockBox S M → (∀ p, ‖pinf (algebraMap k (Ad k) (ξ p + x p))‖ ≤ C') →
        hh (rat (uni (ξ + x)) : G k (i + l)) ≤ (1 + 2 * (‖(1 : Matrix (Fin (i + l)) (Fin (i + l)) (EE k))‖ + (i + l : ℕ) * C')) * Real.exp t := by
  by_cases h : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = wb i l * uni (fin ξ) * 1
  swap
  · left; unfold UnfoldedWhittakerIntegrand sec; rw [dif_neg h, zero_mul]
  obtain ⟨D, hD, he⟩ := h
  have hsec : sec S M b W W' z (wb i l * uni (fin ξ) * 1) = D.vl S M b W W' z := by rw [← he]; exact hF k i l S M b W W' z E.toSecD D hD
  by_cases hr : rho S M b D.x = 0
  · left; unfold UnfoldedWhittakerIntegrand; rw [hsec]; unfold BigCellDecomposition₂.vl; rw [hr]; simp
  right
  obtain ⟨k1, k2, k3, k4⟩ := key hmin hb hc hU S M b E.lt ξ D hD he hr
  obtain ⟨l0, l1, -⟩ := lnF hb hl _ k1 k2
  refine ⟨lnd D.d, ?_, ?_, fun x hx hi => ?_⟩
  · have : ∃ p v, ¬ ‖pv v (algebraMap k (Ad k) (ξ p))‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1 := by
      by_contra hn; push Not at hn; exact hξ hn
    obtain ⟨p, v, hv⟩ := this
    by_cases hS : v ∈ S
    · rw [if_pos hS] at hv; exact absurd (k4 v hS p) hv
    · rw [if_neg hS] at hv
      exact ((val2 hq hb v _ (not_le.1 hv)).trans (k3 v p)).trans (l1 v)
  · have n1 : ‖UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin ξ)‖ = ‖D.vl S M b W W' z‖ := by
      unfold UnfoldedWhittakerIntegrand; rw [hsec, norm_mul, RCLike.norm_conj, (hps k).2.1, mul_one]
    have n2 : hh D.el ≤ hh (wb i l : G k (i + l)) * (1 + 2 * (‖(1 : Matrix (Fin (i + l)) (Fin (i + l)) (EE k))‖ + (i + l : ℕ) * 0)) * Real.exp (lnd D.d) := by
      rw [he, mul_one, mul_assoc]
      refine (((hht k _).one _).2.2.2 _).trans (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one ((hht k _).one _).1))
      refine height_blockUnipotent_le hb hl _ k1 k2 0 le_rfl _ (fun v p => by rw [placeComponent_finitePart hb]; exact k3 v p) fun p => by rw [pinf_fin_eq_zero hb]; simp
    have n3 : 0 ≤ hh D.el := le_trans zero_le_one ((hht k _).one _).1
    rw [n1]
    refine (hB z D hD).trans ?_
    gcongr
    exact le_abs_self C
  · have e : (rat (uni (ξ + x)) : G k (i + l)) = uni (fun p => algebraMap k (Ad k) (ξ p + x p)) := map_uni _ _
    rw [e]
    refine height_blockUnipotent_le hb hl _ k1 k2 C' hC' _ (fun v p => ?_) hi
    rw [map_add, map_add]
    refine ((((hb k).nrm v _).2.2 _).2).trans (max_le (k3 v p) (((hx p v).trans ?_).trans (k2 v)))
    split_ifs
    · exact E.md.2.1 v
    · exact le_rfl

end GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
