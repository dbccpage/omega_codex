import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorisationNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem re_lb {z w : ℂ} (hz : ‖z‖ ≤ 1 / 4) (hw : ‖w‖ ≤ 1 / 5) : 1 / 4 ≤ ((1 + z) * exp w).re := by
  have hu : ‖exp w - 1‖ ≤ 2 / 5 := (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hzu : ‖z * (exp w - 1)‖ ≤ 1 / 10 := by
    rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg (exp w - 1)]
  have hsum : ‖z + (exp w - 1) + z * (exp w - 1)‖ ≤ 3 / 4 :=
    (norm_add_le _ _).trans (by linarith [norm_add_le z (exp w - 1)])
  have e : (1 + z) * exp w = 1 + (z + (exp w - 1) + z * (exp w - 1)) := by ring
  rw [e, Complex.add_re, Complex.one_re]
  have := Complex.abs_re_le_norm (z + (exp w - 1) + z * (exp w - 1))
  linarith [neg_abs_le (z + (exp w - 1) + z * (exp w - 1)).re]

theorem norm_exp_mul (s : ℂ) (κ x : ℝ) : ‖exp ((s - κ) * (x : ℂ))‖ = Real.exp ((s.re - κ) * x) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

theorem norm_w_le {s : ℂ} {κ R δ x : ℝ} (hκ : 0 ≤ κ) (hs : ‖s‖ < R) (hx : |x| ≤ δ) :
    ‖(s - κ) * (x : ℂ)‖ ≤ (R + κ) * δ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖s - (κ : ℂ)‖ ≤ R + κ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]; linarith
  exact mul_le_mul h1 hx (abs_nonneg _) (by linarith [norm_nonneg s])

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem near_mono {S : Set (Pl k)} {ε ε' : ℝ} {M : (Ad k)ˣ} {σ : G k m} (h : Near S ε M σ) (he : ε ≤ ε') :
    Near S ε' M σ := ⟨h.1.trans he, h.2⟩

theorem near_split (hC : AdelicGLComponentProperties k m) {S : Finset (Pl k)} {ε : ℝ} {M' : (Ad k)ˣ} (hM : IsModulus₂ (S : Set (Pl k)) M')
    {y : G k m} (hy : Near Set.univ ε M' y) :
    ∃ yS x : G k m, y = yS * x ∧ Near (S : Set (Pl k)) ε M' yS ∧ Near (S : Set (Pl k))ᶜ 0 1 x := by
  obtain ⟨yS, h1, h2⟩ := hC.ex (glInfiniteComponent y) (fun v => if v ∈ S then gv v y else 1)
    (Filter.Eventually.of_forall fun v => by
      split_ifs
      · exact (hy.2.2 v).1
      · exact (KO v m).one_mem)
  refine ⟨yS, yS⁻¹ * y, by rw [mul_inv_cancel_left], ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [h1]; exact hy.1
  · intro v hv; rw [h2, if_neg (by simpa using hv)]
  · intro v; rw [h2]; split_ifs with hv
    · exact hy.2.2 v
    · exact ⟨(KO v m).one_mem, fun a b => by simp⟩
  · rw [map_mul, map_inv, h1, inv_mul_cancel]; simp
  · intro v hv; rw [map_mul, map_inv, h2, if_pos (by simpa using hv), inv_mul_cancel]
  · intro v; rw [map_mul, map_inv, h2]; split_ifs with hv
    · rw [inv_mul_cancel]; exact ⟨(KO v m).one_mem, fun a b => by simp⟩
    · rw [inv_one, one_mul]
      refine ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans_eq ?_⟩
      rw [hM.2.2 v (by simpa using hv), Units.val_one, map_one, norm_one]

end GeneralLinearForms.Proofs₂.EulerFactorisationNonvanishing
