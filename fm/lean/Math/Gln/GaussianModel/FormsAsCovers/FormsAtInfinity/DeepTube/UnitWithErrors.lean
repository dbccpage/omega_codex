import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.EntryExitFunction

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Limit Tests.Flat Set Metric Filter Topology MeasureTheory Real

variable {n : ℕ} {P : Type} {w σ : ℝ} {t l : Fin n → ℤ} {h : Label n} {y : (Fin n → ℤ) → ℝ}

theorem isolate_add {Q Q' : (Fin n → ℝ) → ℝ} (a : Continuous Q) (b : Continuous Q') (r : ℝ) :
    isolate l σ (fun s => Q s + r * Q' s) = isolate l σ Q + r * isolate l σ Q' := by
  simp only [isolate, mul_add, mul_left_comm _ r]
  rw [integral_add integrable_cube integrable_cube, integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem isolate_guess (F : Fine w h) (s : σ = 1 ∨ σ = -1) (ht : t ≠ 0) (hl : l ≠ 0) {T} (cT : Continuous T) (z : y 0 = 0) :
    isolate l σ (guess 0 w h T y) = isolate l σ (guess t w h T y) + y t * (σ * 2 * coef w h l) := by
  obtain ⟨K, L⟩ := lipschitz_β n F.pos
  obtain ⟨T', cT', E, -⟩ := F.exists_expands (y := 0) (b := 1) (τ := 1) (Q := 0) rfl (by simp) (by simp) continuous_zero le_rfl (by simp)
  obtain ⟨x, -, e, k⟩ := E.isolate cT' s L ht hl F.near (by simp)
  have k : isolate l σ (guess t w h T' 0) = σ * 2 * coef w h l := by simpa [e rfl, sub_eq_zero, one_add_one_eq_two] using k
  rw [← k, ← isolate_add (by unfold guess; fun_prop) (by unfold guess; fun_prop), ← sub_eq_zero, ← abs_nonpos_iff]
  refine (isolate_sub (e := 0) s (by unfold guess; fun_prop) (by unfold guess; fun_prop) fun s m => ?_).trans (by simp)
  have a := E.rest_short 1 (v := comb h s) (by linarith [(norm_comb F.near s).2])
  rw [← (E.hasSum 1 s).tsum_eq] at a
  simp only [Pi.one_apply, Pi.zero_apply, sub_self, zero_mul, tsum_zero, sub_zero, one_mul] at a
  simp only [guess, z, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, abs_nonpos_iff]
  linear_combination y t * a

variable [Divisors P] {c : P → Chain n}

theorem between_exit (U : IsUnits c) (hl : l ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ D : Tubes c ε, ∀ S ⊆ D.Z, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ u : P → ℝ, ∀ C ≥ (0 : ℝ),
    (∀ p ∈ S, σ * D.b p l ≤ σ * u p ∧ ∀ t ∈ Finset.Icc (-1) 1, t ≠ 0 → |u p - D.τ p| ≤ C * (D.τ p - D.y p t)) →
    Between S D.θ (σ * D.b · l) (σ * u ·) := by
  obtain ⟨w, hw, narrow, K', N, mN, L, co⟩ := exists_coef l
  obtain ⟨K, Lβ⟩ := lipschitz_β n hw
  let s := (Finset.Icc (-1 : Fin n → ℤ) 1).erase 0
  have single i : Pi.single i 1 ∈ s := by simp [s, Pi.le_def, Pi.single_apply, apply_ite (-1 ≤ ·), apply_ite (· ≤ (1 : ℤ))]
  filter_upwards [convex_label U s fun _ => Finset.ne_of_mem_erase, eventually_near mN, (eventually_all_finset (.Icc (-1) 1)).2 fun t _ => flat_entry U t,
    eventually_fine (n := n), eventually_near (eventually_dist (n := n) (4 * n * ‖int l‖) (r := 4⁻¹))] with ε H near flat d d' D S sub σ sgn u C c₀ le
  have G : FlatsTo S D.θ fun (x : Label n × _) p => guess 0 w x.1 (T (c p) w) (D.y p) x.2 := by
    have Y t (m : t ∈ Finset.Icc (-1) 1) := FlatsTo.const (α := Label n × (Fin n → ℝ)) ((flat t m D).mono sub)
    have Y₀ := Y 0 (by simp)
    exact (((FlatsTo.of (U.fam_T w S)).comp (by fun_prop)).sub Y₀).add (.sum _ fun t m => (Y₀.sub (Y t m)).mul (by fun_prop) fun _ => (Entry.isBump_round hw).abs_le _)
  have I := (FlatsTo.integral (κ := Fin n ⊕ Fin n) (f := fun h s p => cos (2 * π * two s ⬝ᵥ int l) * guess 0 w h (T (c p) w) (D.y p) (two s))
    ((G.comp (k := fun x : Label n × _ => (x.1, two x.2)) (by fun_prop)).mul (by fun_prop) fun _ => abs_cos_le_one _)).mul (k := fun _ => -σ) continuous_const
    fun _ => by obtain rfl | rfl := sgn <;> simp
  have J : FamTo S D.θ fun h p => isolate l σ (guess 0 w h (T (c p) w) (D.y p)) :=
    ((I.add I).sub (.sum .univ fun i _ => G.comp (.prodMk_left (Pi.single i 1)))).1.congr fun _ _ => by unfold isolate; ring
  have ck : Continuous fun h : closedBall (std (n := n)) ε => (2 * coef w h l)⁻¹ := L.continuousOn.comp_continuous continuous_subtype_val fun h => near h.2
  obtain ⟨B, hB⟩ := (isCompact_range ck).bddAbove
  have mem (h : closedBall (std (n := n)) ε) : (2 * coef w h l)⁻¹ ∈ Icc 0 |B| :=
    ⟨by have := (co _ (near h.2)).1; positivity, (hB ⟨h, rfl⟩).trans (le_abs_self _)⟩
  refine H D S sub _ _ _ ((J.comp continuous_subtype_val).mul ck _ mem) (|B| * ((2 + n) * (3 / √w))) (|B| * ((2 + n) * K) + K' * (2 * |coef w std l + 1| * (C + 1)))
    (by positivity) fun p m h => ?_
  have F := D.fits (sub m)
  obtain ⟨t, mt, top⟩ := s.exists_max_image (D.y p) ⟨_, single (Function.ne_iff.1 hl).choose⟩
  have ht := Finset.ne_of_mem_erase mt
  have age := sub_pos.2 (F.early ht)
  obtain ⟨T', cT', E, e⟩ := F.near hw narrow
  have cT := (U.fam_T w S).1.continuous m
  have close := isolate_sub (l := l) (Q := guess t w h (T (c p) w) (D.y p)) (Q' := guess t w h T' (D.y p)) (e := 3 / √w * |D.θ p|) sgn
    (by unfold guess; fun_prop) (by unfold guess; fun_prop) fun s k => by
      simp only [guess, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
      grw [e]; gcongr; linarith [(norm_comb (d h.2) s).2]
  obtain ⟨x, lx, ex, err⟩ := E.isolate cT' sgn Lβ ht hl (d h.2) (by grw [dist_triangle_right _ _ std]; linarith [d' h.2, d' (D.dist_le (sub m))])
  rw [F.even] at lx ex
  obtain ⟨pg, lg⟩ := co _ (near (D.dist_le (sub m)))
  have ph := (co _ (near h.2)).1
  obtain ⟨k₀, k₁⟩ := mem h
  have inv : (2 * coef w h l)⁻¹ * (2 * coef w h l) = 1 := inv_mul_cancel₀ (by positivity)
  have close : |(2 * coef w h l)⁻¹ * _| ≤ |B| * _ := (abs_mul ..).trans_le (mul_le_mul ((abs_of_nonneg k₀).trans_le k₁) close (abs_nonneg _) (abs_nonneg _))
  rw [isolate_guess ⟨hw, narrow, d h.2⟩ sgn ht hl cT E.zero]
  refine ⟨fun k => ?_, ?_⟩
  · have : isolate l σ (guess t w h T' (D.y p)) = x := by simpa [k, sub_eq_zero] using err
    rw [this, ex k, ← k] at close
    linear_combination (abs_le.1 close).1 - σ * D.b p l * inv
  obtain ⟨Ψ, eΨ⟩ : ∃ Ψ, Ψ = ∑ t ∈ s, (D.τ p - D.y p t) * dist (comb h.1 (int t)) (comb (D.g p) (int t)) := ⟨_, rfl⟩
  have nn k (m : k ∈ s) : 0 ≤ (D.τ p - D.y p k) * dist (comb h.1 (int k)) (comb (D.g p) (int k)) := mul_nonneg (by linarith [top k m]) dist_nonneg
  have Ψ₀ : 0 ≤ Ψ := eΨ ▸ Finset.sum_nonneg nn
  have p₁ : isolate l σ (guess t w h T' (D.y p)) - x ≤ (2 + n) * (K * Ψ) := by
    grw [(abs_le.1 err).2, ← Finset.sum_erase (a := 0) _ (by simp), eΨ, Finset.mul_sum s _ (K : ℝ)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k m => ?_) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.2 (top k m)), mul_assoc, mul_comm (dist _ _)]
    gcongr; linarith
  have p₂ : dist h.1 (D.g p) ≤ Ψ / (D.τ p - D.y p t) := (dist_pi_le_iff (by positivity)).2 fun i => by
    rw [le_div_iff₀' age, eΨ]
    refine le_trans ?_ (Finset.single_le_sum nn (single i))
    simp only [int_single, comb_single]; gcongr; exact top _ (single i)
  have p₃ : ((2 * coef w h l)⁻¹ - (2 * coef w (D.g p) l)⁻¹) * (σ * (2 * coef w (D.g p) l * (u p - D.y p t))) ≤
      K' * (Ψ / (D.τ p - D.y p t)) * (2 * |coef w std l + 1| * ((C + 1) * (D.τ p - D.y p t))) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← Real.dist_eq, abs_mul, show |σ| = 1 by obtain rfl | rfl := sgn <;> simp, one_mul, abs_mul, abs_of_nonneg (by positivity)]
    grw [L.dist_le_mul _ (near h.2) _ (near (D.dist_le (sub m))), p₂]
    gcongr
    · exact lg.le.trans (le_abs_self _)
    · linarith [(le p m).2 t (Finset.mem_of_mem_erase mt) ht, abs_sub_le (u p) (D.τ p) (D.y p t), abs_of_pos age]
  have p₃ := p₃.trans_eq (c := K' * Ψ * (2 * |coef w std l + 1| * (C + 1))) (by field_simp)
  have inv' : (2 * coef w (D.g p) l)⁻¹ * (2 * coef w (D.g p) l) = 1 := inv_mul_cancel₀ (by positivity)
  have p₁ := (mul_le_mul_of_nonneg_left p₁ k₀).trans (mul_le_mul_of_nonneg_right k₁ (by positivity))
  have lx : x ≤ σ * (2 * (u p - D.y p t)) * coef w (D.g p) l := by linarith [mul_le_mul_of_nonneg_right (le p m).1 pg.le]
  rw [← eΨ]
  linear_combination (abs_le.1 close).2 + p₁ + mul_le_mul_of_nonneg_left lx k₀ + p₃ + σ * D.y p t * inv + σ * (u p - D.y p t) * inv'

end FormsAsCovers.Infinity.Deep
