import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.ParametricContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentIntegrandBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (P)

variable {𝕜 : Type} [RCLike 𝕜] {l n : ℕ}

lemma exists_one_le_entryBound (g : GL (Fin n) 𝕜) : ∃ C : ℝ, 1 ≤ C ∧ HasEntriesBoundedBy C g := by
  refine ⟨1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), ?_, fun a b => ?_⟩
  · have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
    linarith
  · have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
      Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun b _ => by positivity) (Finset.mem_univ b)
    have h2 : ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
      Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
        (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ a)
    have := norm_nonneg (g.val a b)
    have := norm_nonneg (g.inv a b)
    constructor <;> linarith

lemma entryBound_mono₂ {C C' : ℝ} (hC : C ≤ C') {x : GL (Fin n) 𝕜} (h : HasEntriesBoundedBy C x) : HasEntriesBoundedBy C' x :=
  fun a b => ⟨(h a b).1.trans hC, (h a b).2.trans hC⟩

theorem wB (F : GL (Fin (1 + l)) 𝕜 → ℂ) (B : ℝ) (r : ℕ) (hFb : ∀ x (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C x → ‖F x‖ ≤ B * C ^ r)
    (g : GL (Fin (1 + l)) 𝕜) (V : ℝ) (hV : 1 ≤ V) : ∃ B' : ℝ, ∀ (v : Fin l → Fin 1 → 𝕜), 1 + ‖v‖ ≤ V →
    ∀ x x' : GL (Fin l) 𝕜, (∀ C, HasEntriesBoundedBy C x → HasEntriesBoundedBy C x') →
      ‖F (bl 1 x' * lo v * g)‖ ≤ B' * (P (fun a b => x.val a b : Mx l 𝕜) ^ 1 * (1 + (md (dt x).val)⁻¹)) ^ ((l + 1) * r) := by
  obtain ⟨Cg, hCg, hg⟩ := exists_one_le_entryBound g
  set c : ℝ := (((1 + l : ℕ) : ℝ) + 1) with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith [(Nat.cast_nonneg (1 + l) : (0 : ℝ) ≤ ((1 + l : ℕ) : ℝ))]
  refine ⟨|B| * (c * (c * (l ! : ℝ) * V) * Cg) ^ r, fun v hv x x' hx => ?_⟩
  have u1 : 0 < md (dt x).val := pow_pos (norm_pos_iff.2 (dt x).ne_zero) _
  have n1 := GeneralLinearForms.Proofs₂.DeterminantAdjugateBound.bn x
  have y1 : 1 ≤ (1 + ‖(fun a b => x.val a b : Mx l 𝕜)‖) * (1 + (md (dt x).val)⁻¹) :=
    one_le_mul_of_one_le_of_one_le (by simp) (by simp [u1.le])
  have f1 : (1 : ℝ) ≤ (l ! : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos l)
  rw [pow_one]
  unfold P
  generalize (1 + ‖(fun a b => x.val a b : Mx l 𝕜)‖) * (1 + (md (dt x).val)⁻¹) = Y at *
  have c1 : 1 ≤ (l ! : ℝ) * Y ^ (l + 1) := one_le_mul_of_one_le_of_one_le f1 (one_le_pow₀ y1)
  have b1 : HasEntriesBoundedBy ((l ! : ℝ) * Y ^ (l + 1)) (bl (1 : GL (Fin 1) 𝕜) x') := entryBound_blockDiag_one_left x' _ c1 (hx _ n1)
  have b2 : HasEntriesBoundedBy V (lo v) := entryBound_mono₂ hv (bn_one_add_norm_lo v)
  have b3 := GeneralLinearForms.Proofs₂.WhittakerTranslation.entryBound_mul₃ _ _ _ _ (by linarith) (by linarith) b1 b2
  have h3 : 1 ≤ c * ((l ! : ℝ) * Y ^ (l + 1)) * V :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 c1) hV
  have b4 := GeneralLinearForms.Proofs₂.WhittakerTranslation.entryBound_mul₃ _ _ _ _ (by linarith) (by linarith) b3 hg
  have h4 : 1 ≤ c * (c * ((l ! : ℝ) * Y ^ (l + 1)) * V) * Cg :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h3) hCg
  refine (hFb _ _ h4 b4).trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)).trans (le_of_eq ?_))
  rw [pow_mul Y, mul_assoc |B|, ← mul_pow]
  congr 2
  ring

lemma mp_norm (t : 𝕜) (ht : 0 < md t) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  unfold mp; rw [Complex.norm_exp, Real.rpow_def_of_pos ht]; simp [mul_comm]

lemma continuous_modulus₅ : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

lemma continuous_detUnit : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩

lemma m_pos (t : 𝕜ˣ) : 0 < md t.val := pow_pos (norm_pos_iff.2 t.ne_zero) _

lemma mp_cont (w : ℂ) : Continuous fun t : 𝕜ˣ => mp t.val w := by
  unfold mp
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_modulus₅.comp Units.continuous_val).log fun t => (m_pos t).ne')))

theorem kB (k : 𝕜ˣ → ℂ) (Cs σ s ρ : ℝ) (hk : ∀ t, ‖k t‖ ≤ Cs * md t.val ^ σ) (Q : ℕ) (hσ : s / 2 + s * σ + ρ = (Q : ℝ))
    (b d d' : 𝕜ˣ) (hd : md d'.val = md d.val ^ s) (A : ℝ) (hA : md b.val ^ σ ≤ A) :
    ‖mp d'.val (1 / 2) * k (b * d') * ((md d.val ^ ρ : ℝ) : ℂ)‖ ≤ |Cs| * A * md d.val ^ Q := by
  have hm := m_pos d
  have hb := m_pos b
  have e0 : md (b * d').val = md b.val * md d.val ^ s := by
    rw [← hd, Units.val_mul]; unfold md; rw [norm_mul, mul_pow]
  have e1 : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
  rw [norm_mul, norm_mul, mp_norm _ (m_pos d'), e1, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _), hd]
  have h1 := hk (b * d')
  rw [e0, Real.mul_rpow hb.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le] at h1
  rw [← Real.rpow_mul hm.le]
  have p1 : 0 ≤ md b.val ^ σ := Real.rpow_nonneg hb.le _
  have p2 : 0 ≤ md d.val ^ (s * σ) := Real.rpow_nonneg hm.le _
  have h2 : ‖k (b * d')‖ ≤ |Cs| * (A * md d.val ^ (s * σ)) :=
    h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cs) (by positivity)).trans (by gcongr))
  have e2 : md d.val ^ (s * (1 / 2)) * md d.val ^ (s * σ) * md d.val ^ ρ = md d.val ^ Q := by
    rw [← Real.rpow_add hm, ← Real.rpow_add hm, ← Real.rpow_natCast, ← hσ]; congr 1; ring
  calc md d.val ^ (s * (1 / 2)) * ‖k (b * d')‖ * md d.val ^ ρ
      ≤ md d.val ^ (s * (1 / 2)) * (|Cs| * (A * md d.val ^ (s * σ))) * md d.val ^ ρ := by gcongr
    _ = |Cs| * A * (md d.val ^ (s * (1 / 2)) * md d.val ^ (s * σ) * md d.val ^ ρ) := by ring
    _ = _ := by rw [e2]

end GeneralLinearForms.Proofs₂.DescentIntegrandBounds
