import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TateAlgebraDivision.LeadingFormProductsKey

namespace AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {h k : ℕ}

theorem sum_smul_prod_eq_zero_of_forall_eval {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℂ_[p] A] (w : ι → List (Fin h)) (r : ι → ℂ_[p])
    (hr : ∀ y : Fin h → ℂ_[p], ∑ t, ((w t).map y).prod * r t = 0) (o : Fin h → A) :
    ∑ t, r t • ((w t).map o).prod = 0 := by
  have h1 : (∑ t, r t • ((w t).map MvPolynomial.X).prod : MvPolynomial (Fin h) ℂ_[p]) = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_zero, ← hr y, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.smul_eval, map_list_prod, List.map_map, mul_comm]
    congr 3
    funext i; simp
  have h2 := congrArg (MvPolynomial.aeval o) h1
  rw [map_zero, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, map_list_prod, List.map_map]
  congr 3
  funext i; simp

theorem groupRingEvalAtRoots_mul_sum {ι : Type} [Fintype ι] (r : ι → ℂ_[p]) (γ : ι → (Fin h → ZMod (p ^ k)) → ℂ_[p]) (s : ℂ_[p])
    (ζ : Fin h → ℂ_[p]) : groupRingEvalAtRoots p (fun a => s * ∑ t, r t * γ t a) ζ = s * ∑ t, r t * groupRingEvalAtRoots p (γ t) ζ := by
  simp only [groupRingEvalAtRoots, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem exists_eq_sum_prod_torsionSeries {f : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (hf : HasTateGaussNormLe p k f B) (j : ℕ)
    (hv : ∀ (y' z : Fin h → ℂ_[p]) (m : ℕ), isLevelTorsionPoint p k z → m < j → evalCpPowerSeries p z ((directionalDerivation p y')^[m] f) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → List (Fin h)) (c : ι → MvPowerSeries (Fin h) ℂ_[p]),
      (∀ t, (w t).length = j) ∧ (∀ t, HasTateGaussNormLe p k (c t) (((p : ℝ) ^ h) ^ j * B)) ∧
      f = ∑ t, ((w t).map (torsionSeries p k)).prod * c t := by
  induction j with
  | zero => exact ⟨Unit, inferInstance, fun _ => [], fun _ => f, fun _ => rfl, fun _ => by simpa using hf, by simp⟩
  | succ j ih =>
    obtain ⟨ι, _, w, c, hw, hc, e⟩ := ih fun y z m hz hm => hv y z m hz (by omega)
    choose γ g hγ hg he using fun t => exists_tateAlgebra_division p (hc t)
    refine ⟨ι × Fin h, inferInstance, fun q => q.2 :: w q.1, fun q => g q.1 q.2, fun q => by simp [hw],
      fun q => gaussNormLe_mono p (hg _ _) (le_of_eq (by ring)), ?_⟩
    have hs : (j.factorial : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p]) ^ j ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 j.factorial_ne_zero)
        (pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_pos (Fact.out : p.Prime).pos k).ne'))
    have h0 : ∀ a, ∑ t, γ t a • ((w t).map (torsionSeries p k)).prod = 0 := fun a => by
      refine sum_smul_prod_eq_zero_of_forall_eval p w (fun t => γ t a) (fun y => ?_) _
      have := eq_zero_of_groupRingEvalAtRoots_eq_zero p (fun a => 1 * ∑ t, ((w t).map y).prod * γ t a) (fun z hz => ?_) a
      · rwa [one_mul] at this
      have h1 := hv y z j hz (Nat.lt_succ_self j)
      rw [e, leading_form_sum_prod_key p w c hw (fun t => (hc t).1) y hz] at h1
      rw [groupRingEvalAtRoots_mul_sum, one_mul, ← (mul_eq_zero.1 h1).resolve_left hs]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← evalCpPowerSeries_division p hz (γ t) (g t) (fun i => (hg t i).1), ← he t]
    have h2 : ∑ t, ((w t).map (torsionSeries p k)).prod * ∑ a, γ t a • oneAddXMonomial p a = 0 := by
      simp only [Finset.mul_sum, mul_smul_comm, ← smul_mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h0, zero_mul, Finset.sum_const_zero]
    rw [e, Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (he t)]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h2, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_cons, List.prod_cons]; ring

theorem norm_prod_map_le_pow_length (y : Fin h → ℂ_[p]) (l : List (Fin h)) : ‖(l.map y).prod‖ ≤ ‖y‖ ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (norm_le_pi_norm y i) ih (norm_nonneg _) (norm_nonneg _)

theorem divisionLeadingForm_holds₃ : PowerSeriesDivisionStep p := by
  intro h j y
  refine ⟨‖y‖ ^ j * ((p : ℝ) ^ h) ^ (j + 1), by positivity, fun k f B hf hv => ?_⟩
  have hB := nonneg_of_gaussNormLe p hf
  obtain ⟨ι, _, w, c, hw, hc, e⟩ := exists_eq_sum_prod_torsionSeries p hf j hv
  choose γ g hγ hg he using fun t => exists_tateAlgebra_division p (hc t)
  refine ⟨fun a => (j.factorial : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p]) ^ j * ∑ t, ((w t).map y).prod * γ t a,
    fun a => ?_, fun z hz => ?_⟩
  · have h1 : ‖∑ t, ((w t).map y).prod * γ t a‖ ≤ ‖y‖ ^ j * ((p : ℝ) ^ h * (((p : ℝ) ^ h) ^ j * B)) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hw t ▸ norm_prod_map_le_pow_length p y (w t)) (hγ t a) (norm_nonneg _) (by positivity)
    have h2 : ‖((p ^ k : ℕ) : ℂ_[p]) ^ j‖ = ((p : ℝ)⁻¹) ^ (j * k) := by
      rw [Nat.cast_pow, norm_pow, norm_pow, norm_prime_padicComplex₆, ← pow_mul, mul_comm]
    have h3 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] j.factorial
    rw [norm_mul, norm_mul, h2]
    calc _ ≤ 1 * ((p : ℝ)⁻¹) ^ (j * k) * (‖y‖ ^ j * ((p : ℝ) ^ h * (((p : ℝ) ^ h) ^ j * B))) := by gcongr
      _ = _ := by ring
  · rw [groupRingEvalAtRoots_mul_sum, e, leading_form_sum_prod_key p w c hw (fun t => (hc t).1) y hz]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← evalCpPowerSeries_division p hz (γ t) (g t) (fun i => (hg t i).1), ← he t]

end
end AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
