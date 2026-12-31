import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentUnfolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarUnipotentCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.HaarUnipotentUnfolding

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem uni_mul (y y' : GL (Fin n) 𝕜) (hy : Uni y) (hy' : Uni y') : Uni (y * y') := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [hy a a le_rfl, if_pos rfl, one_mul, hy' a b hab]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hy a k h.le, if_neg (ne_of_gt h), zero_mul]
    · rw [hy' k b (hab.trans h.le), if_neg (ne_of_gt (lt_of_le_of_lt hab h)), mul_zero]
  · simp

def nr (x : GL (Fin n) 𝕜) : ℝ := ‖(fun a b => x.val a b : Mx n 𝕜)‖
theorem nr_cont : Continuous (nr : GL (Fin n) 𝕜 → ℝ) :=
  continuous_norm.comp (continuous_pi fun a => continuous_pi fun b => Units.continuous_val.matrix_elem a b)
theorem nr_ent (x : GL (Fin n) 𝕜) (a b : Fin n) : ‖x.val a b‖ ≤ nr x :=
  (norm_le_pi_norm (fun b => x.val a b) b).trans (norm_le_pi_norm (fun a b => x.val a b : Mx n 𝕜) a)
theorem nr_nn (x : GL (Fin n) 𝕜) : 0 ≤ nr x := norm_nonneg _

theorem ubd (hU : ∀ u : UnipotentEntryIndex n → 𝕜, cN (nN u : GL (Fin n) 𝕜) = u) (u : UnipotentEntryIndex n → 𝕜) (x : GL (Fin n) 𝕜) : 1 + ‖u‖ ≤ (1 + nr (nN u * x)) * (1 + n * nr x⁻¹) := by
  have h : ‖u‖ ≤ n * (nr (nN u * x) * nr x⁻¹) := by
    refine (pi_norm_le_iff_of_nonneg (by have := nr_nn (nN u * x); have := nr_nn x⁻¹; positivity)).2 fun p => ?_
    have e : u p = ((nN u * x) * x⁻¹).val p.1.1 p.1.2 := by rw [mul_inv_cancel_right]; exact (congrFun (hU u) p).symm
    rw [e, Units.val_mul, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.univ, ‖(nN u * x).val p.1.1 k * x⁻¹.val k p.1.2‖ ≤ nr (nN u * x) * nr x⁻¹ := fun k _ => by
      rw [norm_mul]; exact mul_le_mul (nr_ent _ _ _) (nr_ent _ _ _) (norm_nonneg _) (nr_nn _)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have := nr_nn (nN u * x); have := nr_nn x⁻¹
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (nr_nn x⁻¹)]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem main : UnipotentCoordinatesHaarInvariant → ArchimedeanWhittakerIntegrals.St_th := by
  intro hnh 𝕜 _ _ _ μ hμ n
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨hU, hN, hc, -, hT⟩ := hnh 𝕜 μ hμ n
  set π : Measure (UnipotentEntryIndex n → 𝕜) := Measure.pi fun _ => μ with hπ
  set N : ℕ := Module.finrank ℝ (UnipotentEntryIndex n → 𝕜) + 1 with hNN
  set β : GL (Fin n) 𝕜 → ℝ := fun x => ((1 + nr x) ^ N)⁻¹ with hβ
  have pβ : ∀ x, 0 < β x := fun x => by have := nr_nn x; simp only [hβ]; positivity
  have cβ : Continuous β := by
    have c1 : Continuous fun x : GL (Fin n) 𝕜 => (1 + nr x) ^ N := (continuous_const.add nr_cont).pow N
    exact c1.inv₀ fun x => (pow_pos (by have := nr_nn x; linarith) N).ne'
  have ig : Integrable (fun u : UnipotentEntryIndex n → 𝕜 => (1 + ‖u‖) ^ (-(N : ℝ))) π := integrable_one_add_norm (by rw [hNN]; push_cast; linarith)
  have iβ : ∀ x : GL (Fin n) 𝕜, Integrable (fun u => β (nN u * x)) π := fun x => by
    refine (ig.const_mul ((1 + n * nr x⁻¹) ^ N)).mono' (cβ.comp (hc.mul continuous_const)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    have h1 := ubd (fun u => (hU u).2) u x
    have p1 : 0 < 1 + ‖u‖ := by positivity
    have p2 : 0 < 1 + nr (nN u * x) := by have := nr_nn (nN u * x); positivity
    have p3 : 0 < 1 + n * nr x⁻¹ := by have := nr_nn x⁻¹; positivity
    rw [Real.norm_eq_abs, abs_of_pos (pβ _), Real.rpow_neg p1.le, Real.rpow_natCast]
    simp only [hβ]
    rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv, ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ p1.le h1 N
  set D : GL (Fin n) 𝕜 → ℝ := fun x => ∫ u, β (nN u * x) ∂π with hD
  have pD : ∀ x, 0 < D x := fun x => by
    rw [hD]
    simp only
    rw [integral_pos_iff_support_of_nonneg (fun u => (pβ _).le) (iβ x)]
    have : Function.support (fun u : UnipotentEntryIndex n → 𝕜 => β (nN u * x)) = Set.univ := Set.eq_univ_of_forall fun u => (pβ _).ne'
    rw [this]
    exact isOpen_univ.measure_pos π Set.univ_nonempty
  have invD : ∀ (y x : GL (Fin n) 𝕜), Uni y → D (y * x) = D x := fun y x hy => by
    have mp := (hT y hy).1
    have e : ∀ u : UnipotentEntryIndex n → 𝕜, β (nN u * (y * x)) = (fun v : UnipotentEntryIndex n → 𝕜 => β (nN v * x)) (cN (nN u * y)) := fun u => by
      simp only; rw [hN _ (uni_mul _ _ (hU u).1 hy), mul_assoc]
    simp only [hD]
    simp_rw [e]
    have := integral_map mp.measurable.aemeasurable (f := fun v : UnipotentEntryIndex n → 𝕜 => β (nN v * x)) (by rw [mp.map_eq]; exact (iβ x).aestronglyMeasurable)
    rw [mp.map_eq] at this
    exact this.symm
  have mD : Measurable D := by
    have c2 : Continuous fun p : GL (Fin n) 𝕜 × (UnipotentEntryIndex n → 𝕜) => β (nN p.2 * p.1) := cβ.comp ((hc.comp continuous_snd).mul continuous_fst)
    exact (c2.measurable.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨fun x => β x / D x, cβ.measurable.div mD, fun x => (div_pos (pβ x) (pD x)).le, fun x => ?_⟩
  have e : ∀ u : UnipotentEntryIndex n → 𝕜, β (nN u * x) / D (nN u * x) = β (nN u * x) / D x := fun u => by rw [invD _ x (hU u).1]
  simp_rw [e]
  refine ⟨(iβ x).div_const _, ?_⟩
  rw [integral_div]
  exact div_self (pD x).ne'

end GeneralLinearForms.Proofs₂.HaarUnipotentCutoff
