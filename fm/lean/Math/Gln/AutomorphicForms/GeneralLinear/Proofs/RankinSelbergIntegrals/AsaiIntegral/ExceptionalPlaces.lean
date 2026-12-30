import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.CentralCharacter
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem exceptionalPlaces_exp_bound (C C₁ Cf : ℝ) (e : ℕ) (lnM y N K' : ℝ) (h1 : -lnM ≤ Cf * y) (hy : 1 ≤ y) (hN0 : 0 ≤ N) (hN : N ≤ 1)
    (hK : K' = C₁ * N * Real.exp (-C₁ * (e * lnM))) (hK0 : 0 ≤ K') :
    C * (1 + K') * Real.exp (-C * (e * lnM)) ≤
      Real.exp ((max C 0 + max C₁ 0 + max C₁ 0 * (e * |Cf|) + max C 0 * (e * |Cf|)) * y) := by
  set a := max C 0
  set b := max C₁ 0
  set c := (e : ℝ) * |Cf|
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hc : 0 ≤ c := by positivity
  have hy0 : 0 ≤ y := by linarith
  have hcy : 0 ≤ c * y := mul_nonneg hc hy0
  have hx : (e : ℝ) * (-lnM) ≤ c * y := by
    have : -lnM ≤ |Cf| * y := h1.trans (by gcongr; exact le_abs_self _)
    calc (e : ℝ) * (-lnM) ≤ e * (|Cf| * y) := by gcongr
      _ = c * y := by ring
  have key : ∀ t : ℝ, 0 ≤ t → Real.exp (-t * (e * lnM)) ≤ Real.exp (t * (c * y)) := fun t ht => by
    apply Real.exp_le_exp.2
    calc -t * (e * lnM) = t * (e * (-lnM)) := by ring
      _ ≤ t * (c * y) := by gcongr
  rcases lt_or_ge C 0 with hC | hC
  · have h2 : C * (1 + K') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.le (by linarith)
    exact (mul_nonpos_of_nonpos_of_nonneg h2 (Real.exp_pos _).le).trans (Real.exp_pos _).le
  · have haC : a = C := max_eq_left hC
    have hK' : K' ≤ b * Real.exp (b * (c * y)) := by
      rcases lt_or_ge C₁ 0 with h | h
      · have : K' ≤ 0 := by
          rw [hK]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le hN0) (Real.exp_pos _).le
        exact this.trans (mul_nonneg hb (Real.exp_pos _).le)
      · have hbC : b = C₁ := max_eq_left h
        rw [hK, hbC]
        calc C₁ * N * Real.exp (-C₁ * (e * lnM)) ≤ C₁ * 1 * Real.exp (C₁ * (c * y)) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hN h) (key _ h) (Real.exp_pos _).le (by linarith)
          _ = _ := by ring
    have hz : 1 ≤ Real.exp (b * (c * y)) := Real.one_le_exp (mul_nonneg hb hcy)
    have h2 : 1 + K' ≤ Real.exp b * Real.exp (b * (c * y)) := by
      have : 1 + b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
      nlinarith
    have h3 : C ≤ Real.exp a := by rw [haC]; linarith [Real.add_one_le_exp C]
    have h4 := key C hC
    rw [← haC] at h4
    calc C * (1 + K') * Real.exp (-C * (e * lnM))
        ≤ Real.exp a * (Real.exp b * Real.exp (b * (c * y))) * Real.exp (a * (c * y)) := by
          rw [haC] at h4 ⊢
          rw [haC] at h3
          gcongr
      _ = Real.exp (a + b + b * (c * y) + a * (c * y)) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          nlinarith [mul_nonneg ha (sub_nonneg.2 hy), mul_nonneg hb (sub_nonneg.2 hy)]

variable {k : Type} [Field k] [NumberField k] {k' : Type} [Field k'] [NumberField k'] [Algebra k k'] {n : ℕ}

theorem good_mono {S : Finset (Pl k)} {E : Pl k → ℂ → ℂ} {s₀ : ℂ} {σ₀ R B B' : ℝ} {P P' : Prop} (h : Good S E s₀ σ₀ R B P)
    (hB : B ≤ B') (hP : P → P') : Good S E s₀ σ₀ R B' P' := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨H, h1, fun s a b => (h2 s a b).trans hB, h3, fun a b => hP (h4 a b)⟩

theorem hasAllGauges_of_norm_eq {a A : ℕ → G k n → ℂ} (h : ∀ p g, ‖A p g‖ = ‖a p g‖) (ha : HasAllGauges a) : HasAllGauges A := fun p hp N => by
  obtain ⟨M, K, hh⟩ := ha p hp N
  exact ⟨M, K, fun y t o hy ho => by rw [h]; exact hh y t o hy ho⟩

theorem exists_finset_split_or_inert_norm_eq (hlaw : IsobaricUniqueness.St_law) (hb' : AdeleComponentProperties k') (hfin : Module.finrank k k' = 2) (c : k') (hc : c ≠ 0) (D' : (Ad k')ˣ) :
    ∃ S₀ : Finset (Pl k), ∀ v ∉ S₀, (Split k' v ∨ Inert k' v) ∧
      ∀ w : Pl k', w.under (𝓞 k) = v → ‖pv w (algebraMap k' (Ad k') c)‖ = ‖pv w D'.val‖ := by
  have f1 : {v : Pl k | ¬ (Split k' v ∨ Inert k' v)}.Finite := (hlaw k k' hfin).2
  have f2 : {w : Pl k' | ¬ (‖pv w (algebraMap k' (Ad k') c)‖ = ‖pv w D'.val‖)}.Finite := by
    have : ∀ᶠ w : Pl k' in cofinite, ‖pv w (algebraMap k' (Ad k') c)‖ = ‖pv w D'.val‖ := by
      filter_upwards [norm_unit_ae hb' (Units.map (algebraMap k' (Ad k')).toMonoidHom (Units.mk0 c hc)), norm_unit_ae hb' D']
        with w h1 h2
      rw [h2]; exact h1
    exact this
  refine ⟨f1.toFinset ∪ (f2.image fun w => w.under (𝓞 k)).toFinset, fun v hv => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image, not_or, not_not, not_exists, not_and] at hv
  exact ⟨or_iff_not_imp_left.2 hv.1, fun w hw => by
    by_contra hn
    exact hv.2 w hn hw⟩

end GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
