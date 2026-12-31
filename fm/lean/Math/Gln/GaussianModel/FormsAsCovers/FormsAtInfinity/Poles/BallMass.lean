import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.UnitOrderRankOne
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.EvenFourierTransform

noncomputable section

namespace FormsAsCovers.Infinity.Pole
open Real MeasureTheory Grand Set
open scoped SchwartzMap

variable {M N : ℝ} {f k : ℂ → ℝ}

structure Tempered (M : ℝ) (f : ℂ → ℝ) : Prop where
  nonneg : 0 ≤ M
  continuous : Continuous f
  le (v : ℂ) : |f v| ≤ M / (1 + ‖v‖) ^ 8
  sub (v w : ℂ) : |f (v + w) - f v| ≤ M * (1 + ‖w‖) ^ 4 / (1 + ‖v‖) ^ 4 * ‖w‖

theorem Tempered.abs_le (h : Tempered M f) (v) : |f v| ≤ M :=
  (h.le v).trans (div_le_self h.nonneg (one_le_pow₀ (by simp)))

theorem tempered_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : 𝓢(V, ℝ)) (e : ℂ →ₗᵢ[ℝ] V)
    (h : ∀ j ≤ 1, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j F x‖ ≤ M) : Tempered M fun v => F (e v) := by
  refine ⟨le_trans (by positivity) (h 1 le_rfl 0), by fun_prop, fun v => (le_div_iff₀' (by positivity)).2 (by simpa using h 0 zero_le_one (e v)), fun v w => ?_⟩
  have := (convex_closedBall (e v) ‖w‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (C := M * (1 + ‖w‖) ^ 4 / (1 + ‖v‖) ^ 4) (x := e v) (y := e (v + w))
    (fun _ _ => F.differentiableAt) (fun x m => ?_) (by simp) (by simp)
  · simpa using this
  have a : 1 + ‖v‖ ≤ (1 + ‖x‖) ^ 2 * (1 + ‖w‖) := by
    have := norm_le_of_mem_closedBall (Metric.mem_closedBall_comm.1 m)
    rw [e.norm_map] at this
    linarith [show 0 ≤ (‖x‖ + ‖x‖ ^ 2) * (1 + ‖w‖) + ‖x‖ * ‖w‖ by positivity]
  rw [le_div_iff₀ (by positivity)]
  grw [← h 1 le_rfl x, a, norm_iteratedFDeriv_one]
  exact le_of_eq (by ring)

def bell (x : ℝ) : ℝ := exp (-π * x ^ 2)

theorem bell_pos (x) : 0 < bell x := exp_pos _

theorem bell_le_one (x) : bell x ≤ 1 := by simp [bell]; positivity

theorem exists_bell_le : ∃ C > 0, ∀ x ≥ 0, bell x ≤ C / (1 + x) ^ 9 := by
  refine ⟨Nat.factorial 9 * exp 2, by positivity, fun x p => ?_⟩
  rw [le_div_iff₀ (by positivity), ← div_le_iff₀' (by positivity), mul_div_assoc, bell]
  grw [pow_div_factorial_le_exp _ (by positivity), ← exp_add]; gcongr; nlinarith [two_le_pi, sq_nonneg (x - 1), sq_nonneg x]

theorem exists_tempered : ∃ N, Tempered N fun v => bell ‖v‖ := by
  obtain ⟨F, e⟩ := (Graph.GraphBandOrders.isPair_gauss (d := 2)).schwartz
  exact ⟨_, by
    convert tempered_of F Complex.orthonormalBasisOneI.repr.toLinearIsometry
      fun j l x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 1)) le_rfl l F x using 2
    simp [e, Graph.GraphBandOrders.gauss, bell]⟩

theorem exists_mean_sub : ∃ C ≥ 0, ∀ {M N f k}, Tempered N k → Tempered M f → ∀ v p : ℂ, ‖p‖ ≤ 1 →
    |(∫ ζ, k ζ * f (v + ζ * p)) - (∫ ζ, k ζ) * f v| ≤ C * N * M * ‖p‖ / (1 + ‖v‖) ^ 4 := by
  have I : Integrable fun ζ : ℂ => ((1 + ‖ζ‖) ^ 3)⁻¹ := (integrable_one_add_norm (r := 3) (by norm_num)).congr (.of_forall fun ζ => by
    dsimp only; rw [rpow_neg (by positivity)]; norm_cast)
  refine ⟨∫ ζ : ℂ, ((1 + ‖ζ‖) ^ 3)⁻¹, by positivity, fun {M N f k} a b v p l => ?_⟩
  have := a.nonneg; have := b.nonneg; have := b.continuous
  have i : Integrable k := (I.const_mul N).mono' a.continuous.aestronglyMeasurable (.of_forall fun ζ => (a.le ζ).trans (by
    rw [← div_eq_mul_inv]; gcongr <;> simp))
  rw [← integral_mul_const, ← integral_sub (i.mul_bdd (c := M) (by fun_prop) (.of_forall fun _ => b.abs_le _)) (i.mul_const _)]
  refine (norm_integral_le_of_norm_le (f := fun ζ => k ζ * f (v + ζ * p) - k ζ * f v) (I.const_mul (N * M * ‖p‖ / (1 + ‖v‖) ^ 4)) (.of_forall fun ζ => ?_)).trans_eq
    (by rw [integral_const_mul]; ring)
  rw [← mul_sub]
  refine (norm_mul_le_of_le (a.le ζ) (b.sub v _)).trans ?_
  calc _ ≤ N / (1 + ‖ζ‖) ^ 8 * (M * (1 + ‖ζ‖ * 1) ^ 4 / (1 + ‖v‖) ^ 4 * ((1 + ‖ζ‖) * ‖p‖)) := by rw [norm_mul]; gcongr; simp
    _ = _ := by field_simp

theorem integral_affine (h : ℂ → ℝ) (v p : ℂ) : ∫ ζ, h (v + ζ * p) = (‖p‖ ^ 2)⁻¹ * ∫ b, h b := by
  let u := Circle.exp p.arg
  have hu : (‖p‖ : ℂ) * u = p := Complex.norm_mul_exp_arg_mul_I _
  symm
  rw [← Complex.finrank_real_complex, ← smul_eq_mul, ← integral_add_left_eq_self _ v, ← Measure.integral_comp_smul_of_nonneg volume (hR := norm_nonneg p),
    ← (rotation u).measurePreserving.integral_comp (rotation u).toHomeomorph.measurableEmbedding]
  congr with ζ
  rw [show ‖p‖ • rotation u ζ = ζ * p by rw [rotation_apply, Complex.real_smul]; linear_combination ζ * hu]

def smear (f : ℂ → ℝ) (v p : ℂ) : ℝ := ∫ ζ, bell ‖ζ‖ * f (v + ζ * p)

theorem exists_smear : ∃ C ≥ 0, ∀ {M f}, Tempered M f → ∀ v p : ℂ, (‖p‖ ≤ 1 → |smear f v p - f v| ≤ C * M * ‖p‖ / (1 + ‖v‖) ^ 4) ∧
    (1 ≤ ‖p‖ → ∫ b, f b = 0 → |smear f v p| ≤ C * M / ‖p‖ ^ 3 / (1 + ‖v‖ / ‖p‖) ^ 4) := by
  obtain ⟨C, pC, mean⟩ := exists_mean_sub
  obtain ⟨N, g⟩ := exists_tempered
  have one : ∫ ζ : ℂ, bell ‖ζ‖ = 1 := (GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos).trans (by simp)
  refine ⟨C * N, mul_nonneg pC g.nonneg, fun {M f} h v p => ⟨fun l => by simpa [one, smear] using mean g h v p l, fun l zero => ?_⟩⟩
  have ne : p ≠ 0 := norm_pos_iff.1 (by linarith)
  have := mean h g (-v / p) p⁻¹ (by simpa using inv_le_one_of_one_le₀ l)
  rw [zero, zero_mul, sub_zero] at this
  have e : smear f v p = _ := .trans (integral_congr_ae (.of_forall fun ζ => by
    dsimp only; rw [mul_comm]; congr 3; field_simp; ring)) (integral_affine (fun b => f b * bell ‖-v / p + b * p⁻¹‖) v p)
  grw [e, abs_mul, this]
  exact le_of_eq (by simp; ring)

theorem lattice_sum {u : Atom 1 → ℝ} {a B : ℝ} (pa : 0 < a) (h : ∀ t, |u t| ≤ B / (1 + a * ‖(t 0 : ℂ)‖) ^ 4) :
    Summable u ∧ |∑' t, u t| ≤ B * (16 * (1 + (a ^ 2)⁻¹)) := by
  have one {s : Atom 1} (ne : s ≠ 0) : 1 ≤ ‖(s 0 : ℂ)‖ := by
    rw [Complex.norm_def, one_le_sqrt, ← GaussianInt.intCast_real_norm]
    exact_mod_cast GaussianInt.norm_pos.2 (by simpa [funext_iff] using ne)
  have pB : 0 ≤ B := by simpa using (abs_nonneg _).trans (h 0)
  have key (s : Finset (Atom 1)) : ∑ t ∈ s, ‖u t‖ ≤ B * (16 * (1 + (a ^ 2)⁻¹)) := by
    have S := Entry.sum_le_of_apart (s := s) (p := fun t => a • (t 0 : ℂ)) (d := 2) 0 Complex.finrank_real_complex.le pa fun t _ t' _ ne => by
      simpa [← mul_sub, abs_of_pos pa, pa] using one (sub_ne_zero.2 ne)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.trans ?_) pB)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => (h t).trans_eq (by rw [sub_zero, norm_smul_of_nonneg pa.le]; rfl)
    · rw [← inv_pow, div_eq_mul_inv]; nlinarith [sq_nonneg (a⁻¹ - 1), sq_nonneg a⁻¹]
  have S := summable_of_sum_le (fun _ => norm_nonneg _) key
  exact ⟨S.of_norm, (norm_tsum_le_tsum_norm S).trans (S.tsum_le_of_sum_le key)⟩

theorem exists_mass : ∃ C ≥ 0, ∀ {M f}, Tempered M f → f 0 = 0 → ∫ b, f b = 0 → ∀ {g p : ℂ} {ρ m s : ℝ}, 0 < ρ → 0 < s → ‖p‖ = s → max ‖g‖ ρ = m →
    let S := ∑' t : Atom 1, bell (ρ / s * ‖(t 0 : ℂ)‖) * smear f (g * t 0) p
    (1 ≤ s → |S| ≤ C * (M * (1 + (m ^ 2)⁻¹)) * s⁻¹) ∧ (s ≤ ρ / m → |S| ≤ C * (M * (1 + (m ^ 2)⁻¹)) * (s / (ρ / m))) ∧
      (ρ / m < s → s ≤ 1 → |S - ∑' t : Atom 1, f (g * t 0)| ≤ C * (M * (1 + (m ^ 2)⁻¹)) * (s + ρ / m / s)) := by
  obtain ⟨A, pA, mean⟩ := exists_smear
  obtain ⟨B, pB, decay⟩ := exists_bell_le
  obtain ⟨C, c₁, c₂, c₃⟩ := ((Filter.eventually_ge_atTop (16 * B * A)).and ((Filter.eventually_ge_atTop (16 * B * (1 + A))).and
    (Filter.eventually_ge_atTop (16 * (A + π))))).exists
  refine ⟨C, le_trans (by positivity) c₁, fun {M f} h at0 zero g p ρ m s pρ ps es em => ?_⟩
  have pM := h.nonneg
  obtain ⟨gm, ρm⟩ := max_le_iff.1 em.le
  have pm := pρ.trans_le ρm
  replace mean v := mean h v p
  rw [es] at mean
  refine ⟨fun l => ?_, fun l => ?_, fun l l' => ?_⟩
  · refine (lattice_sum (a := m / s) (B := B * (A * M / s ^ 3)) (by positivity) fun t => ?_).2.trans ?_
    · rw [abs_mul, abs_of_pos (bell_pos _)]
      refine (mul_le_mul (decay _ (by positivity)) ((mean _).2 l zero) (abs_nonneg _) (by positivity)).trans ?_
      rw [div_mul_div_comm, norm_mul, mul_div_right_comm ‖g‖]
      gcongr _ / ?_
      obtain e | e := max_choice ‖g‖ ρ <;> rw [← em, e]
      · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      · exact (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by norm_num)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    grw [← c₁]
    calc _ ≤ B * (A * M / s ^ 3) * (16 * (s ^ 2 + ((m / s) ^ 2)⁻¹)) := by gcongr; exact one_le_pow₀ l
      _ = _ := by field_simp
  · have a : m ≤ ρ / s := (le_div_comm₀ ps pm).1 l
    have one : ρ / m ≤ 1 := (div_le_one pm).2 ρm
    refine (lattice_sum (a := ρ / s) (B := B * ((1 + A) * M * (s / (ρ / m)))) (by positivity) fun t => ?_).2.trans ?_
    · have gx : ‖g * t 0‖ ≤ m * ‖(t 0 : ℂ)‖ := by grw [norm_mul, gm]
      have g₁ : ‖g * t 0‖ ≤ ρ / s * ‖(t 0 : ℂ)‖ := by grw [gx, a]
      have g₂ : ‖g * t 0‖ ≤ s / (ρ / m) * (1 + ρ / s * ‖(t 0 : ℂ)‖) :=
        gx.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)))
      have px : 0 ≤ ρ / s * ‖(t 0 : ℂ)‖ := by positivity
      have g₃ : s ≤ s / (ρ / m) := le_div_self ps.le (by positivity) one
      clear gx
      generalize ρ / s * ‖(t 0 : ℂ)‖ = x, g * t 0 = v, s / (ρ / m) = r at g₁ g₂ g₃ px
      have pr := ps.trans_le g₃
      have h₁ : |f v| ≤ M * (1 + x) ^ 4 * (r * (1 + x)) := le_trans (b := M * (1 + ‖v‖) ^ 4 * ‖v‖) (by simpa [at0] using h.sub 0 v) (by gcongr)
      have h₂ : |smear f v p - f v| ≤ A * M * r * (1 + x) ^ 5 := ((mean v).1 (l.trans one)).trans <|
        (div_le_self (by positivity) (one_le_pow₀ (by simp))).trans <| le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simpa)))
      rw [abs_mul, abs_of_pos (bell_pos _)]
      exact (mul_le_mul (decay x px) (show _ ≤ (1 + A) * M * r * (1 + x) ^ 5 by linarith [abs_sub_abs_le_abs_sub (smear f v p) (f v)]) (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp)
    grw [← c₂, inv_anti₀ (by positivity) (pow_le_pow_left₀ pm.le a 2)]; exact le_of_eq (by ring)
  obtain rfl : ‖g‖ = m := (max_choice ‖g‖ ρ).elim (·.symm.trans em) fun e => absurd (e.symm.trans em) ((div_lt_one pm).1 (l.trans_le l')).ne
  have S := (lattice_sum (u := fun t => f (g * t 0)) (B := M) pm fun t => (h.le _).trans (by
    rw [norm_mul]; gcongr; exacts [le_add_of_nonneg_right (by positivity), by norm_num])).1
  obtain ⟨T, le⟩ := lattice_sum (u := fun t => bell (ρ / s * ‖(t 0 : ℂ)‖) * smear f (g * t 0) p - f (g * t 0)) (B := A * M * s + π * M * (ρ / ‖g‖ / s)) pm fun t => by
    rw [← norm_mul, show ρ / s * ‖(t 0 : ℂ)‖ = ρ / ‖g‖ / s * ‖g * t 0‖ by rw [norm_mul]; field_simp]
    have pr : 0 < ρ / ‖g‖ / s := by positivity
    generalize g * t 0 = v, ρ / ‖g‖ / s = r at pr
    have h₁ : |bell (r * ‖v‖) - 1| ≤ π * (r * (1 + ‖v‖) ^ 4) := le_trans (b := π * (r * ‖v‖)) (by simpa [bell, abs_of_pos pr] using Patch.bell_sub_le (r * ‖v‖) 0)
      (by gcongr; exact le_trans (by simp) (le_self_pow₀ (by simp) (by simp)))
    rw [show bell (r * ‖v‖) * smear f v p - f v = bell (r * ‖v‖) * (smear f v p - f v) + (bell (r * ‖v‖) - 1) * f v by ring]
    exact (norm_add_le_of_le (E := ℝ) (norm_mul_le_of_le ((abs_of_pos (bell_pos _)).trans_le (bell_le_one _)) ((mean v).1 l')) (norm_mul_le_of_le h₁ (h.le v))).trans_eq (by field_simp)
  rw [← Summable.tsum_sub (by simpa using T.add S) S]
  grw [le, ← c₃]
  linarith [show 0 ≤ M * (1 + (‖g‖ ^ 2)⁻¹) * (A * (ρ / ‖g‖ / s) + π * s) by positivity]

end FormsAsCovers.Infinity.Pole
