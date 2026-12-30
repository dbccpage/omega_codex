import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
set_option autoImplicit false
open MeasureTheory Filter
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7

theorem tend_int {m : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot] (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν]
    (d : (Fin m → ℝ) → ℂ) (hd : Measurable d) (hd1 : ∀ t, ‖d t‖ ≤ 1)
    (F : (Fin m → ℝ) → ℂ) (hF : Continuous F) (hFc : HasCompactSupport F)
    (G : ι → (Fin m → ℝ) → ℂ) (E : (Fin m → ℝ) → ℂ) (hG : ∀ i, Continuous (G i))
    (hU : TendstoUniformlyOn G E l (tsupport F)) :
    Tendsto (fun i => ∫ t, F t * G i t * d t ∂ν) l (nhds (∫ t, F t * E t * d t ∂ν)) := by
  have hK : IsCompact (tsupport F) := hFc
  have hKm : MeasurableSet (tsupport F) := (isClosed_tsupport F).measurableSet
  have hE : ContinuousOn E (tsupport F) :=
    hU.continuousOn (Frequently.of_forall fun i => (hG i).continuousOn)
  obtain ⟨CF0, hCF0⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  set CF := max CF0 0 with hCFdef
  have hCF : ∀ t ∈ tsupport F, ‖F t‖ ≤ CF := fun t ht => (hCF0 t ht).trans (le_max_left _ _)
  have hCF1 : 0 ≤ CF := le_max_right _ _
  have hz : ∀ (H : (Fin m → ℝ) → ℂ) t, t ∉ tsupport F → F t * H t * d t = 0 := fun H t ht => by
    rw [image_eq_zero_of_notMem_tsupport ht]; ring
  have hνK : ν (tsupport F) < ⊤ := measure_lt_top ν _
  have hint : ∀ H : (Fin m → ℝ) → ℂ, ContinuousOn H (tsupport F) →
      IntegrableOn (fun t => F t * H t * d t) (tsupport F) ν := by
    intro H hH
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH
    refine Integrable.of_bound (((hF.continuousOn.mul hH).aestronglyMeasurable hKm).mul
      hd.aestronglyMeasurable) (CF * C) ?_
    refine (ae_restrict_iff' hKm).mpr (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, norm_mul]
    have h1 := hCF t ht
    have h2 := hC t ht
    have h3 := hd1 t
    have h4 : 0 ≤ ‖H t‖ := norm_nonneg _
    have h5 : 0 ≤ ‖d t‖ := norm_nonneg _
    calc ‖F t‖ * ‖H t‖ * ‖d t‖ ≤ CF * C * 1 :=
          mul_le_mul (mul_le_mul h1 h2 h4 hCF1) h3 h5 (mul_nonneg hCF1 (h4.trans h2))
      _ = CF * C := mul_one _
  have key : ∀ i, ∫ t, F t * G i t * d t ∂ν - ∫ t, F t * E t * d t ∂ν =
      ∫ t in tsupport F, F t * (G i t - E t) * d t ∂ν := by
    intro i
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hz (G i)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hz E),
      ← integral_sub (hint _ (hG i).continuousOn) (hint _ hE)]
    congr 1; funext t; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set νr := ν.real (tsupport F)
  have hνr : 0 ≤ νr := measureReal_nonneg
  have hA : 0 ≤ CF * νr := mul_nonneg hCF1 hνr
  set δ := ε / (CF * νr + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with i hi
  rw [dist_eq_norm, key i]
  calc ‖∫ t in tsupport F, F t * (G i t - E t) * d t ∂ν‖ ≤ (CF * δ) * νr := by
        refine norm_setIntegral_le_of_norm_le_const hνK (fun t ht => ?_)
        rw [norm_mul, norm_mul]
        have h1 := hCF t ht
        have h2 : ‖G i t - E t‖ ≤ δ := by
          rw [← dist_eq_norm, dist_comm]; exact (hi t ht).le
        have h3 := hd1 t
        calc ‖F t‖ * ‖G i t - E t‖ * ‖d t‖ ≤ CF * δ * 1 := by gcongr
          _ = CF * δ := mul_one _
    _ = (CF * νr) * ε / (CF * νr + 1) := by rw [hδdef]; ring
    _ < ε := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith

theorem rat_val (I : ℂ → ℂ) (q : ℕ) (hq : 1 < q) (X0 y : ℂ) (pa pb ha hb : Polynomial ℂ) (hpb : pb.eval X0 ≠ 0)
    (hpa : pa.eval X0 = y * pb.eval X0) (C C' : ℝ)
    (hP : ∀ s : ℂ, s.re < C → I s * pb.eval ((q : ℂ) ^ (-s)) = pa.eval ((q : ℂ) ^ (-s)))
    (hH : ∀ s : ℂ, s.re < C' → I s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) :
    y * hb.eval X0 = ha.eval X0 := by
  have hpoly : ha * pb = pa * hb := by
    by_contra hne
    have h0 : ha * pb - pa * hb ≠ 0 := sub_ne_zero.mpr hne
    apply h0
    apply Polynomial.eq_zero_of_infinite_isRoot
    obtain ⟨N0, hN0⟩ := exists_nat_gt (-(min C C'))
    let f : ℕ → ℂ := fun n => ((q ^ (n + N0) : ℕ) : ℂ)
    have finj : Function.Injective f := fun a b hab => by
      have h1 : q ^ (a + N0) = q ^ (b + N0) := Nat.cast_injective hab
      have h2 := Nat.pow_right_injective hq h1
      omega
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective finj)
    rintro _ ⟨j, rfl⟩
    have hs : (-(((j + N0 : ℕ) : ℂ))).re < min C C' := by
      have : (-(((j + N0 : ℕ) : ℂ))).re = -((j + N0 : ℕ) : ℝ) := by simp
      rw [this]
      have : (N0 : ℝ) ≤ ((j + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 j
      linarith
    have hX : (q : ℂ) ^ (-(-(((j + N0 : ℕ) : ℂ)))) = f j := by
      rw [neg_neg, Complex.cpow_natCast]; simp [f]
    have e1 := hP _ (lt_of_lt_of_le hs (min_le_left _ _))
    have e2 := hH _ (lt_of_lt_of_le hs (min_le_right _ _))
    rw [hX] at e1 e2
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul]
    show Polynomial.eval (f j) ha * Polynomial.eval (f j) pb - Polynomial.eval (f j) pa * Polynomial.eval (f j) hb = 0
    rw [← e1, ← e2]; ring
  have h := congrArg (Polynomial.eval X0) hpoly
  simp only [Polynomial.eval_mul] at h
  apply mul_right_cancel₀ hpb
  linear_combination -h - hb.eval X0 * hpa

end ArtinGaloisProofs.a12_l7n_norm7
