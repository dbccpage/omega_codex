import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PatchDivisor
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.PatchesAnyRank

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand Grand.𝔸 Grand.Limit Grand.Entry Set Filter Topology Metric WithLp Real
open FormsAsCovers.Tests.Flat hiding Clear

variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n}

theorem exists_least {α : Type} [TopologicalSpace α] {f : α → P → ℝ} (h : FlatFam univ f) {K : Set α} (k : IsCompact K) (ne : K.Nonempty) :
    ∃ X : P → ℝ, IsConvex (fun p => -X p) ∧ ∀ p, (∃ a ∈ K, X p = f a p) ∧ ∀ a ∈ K, X p ≤ f a p := by
  obtain ⟨X, a, e⟩ := h.2.exists_sup k ne
  exact ⟨-X, by simpa, fun p => ⟨(e p trivial).1.imp fun _ m => ⟨m.1, neg_eq_iff_eq_neg.2 m.2.symm⟩,
    fun a m => neg_le.1 ((e p trivial).2 ⟨a, m, rfl⟩)⟩⟩

theorem exists_deep (n : ℕ) [NeZero n] {ε : ℝ} (pε : 0 < ε) : ∃ δ > 0, ∀ {P : Type} [Divisors P] {c : P → Chain n}, IsUnits c →
    ∃ (D H : P → ℝ) (C : ℝ), Dominates H D ∧
    (∀ p b, InPatch (c p) δ b → -((c p).z * log (rho b)) - C * (c p).z ≤ D p) ∧
    ∀ p, (c p).z = 0 → 0 < D p → ∃ g, dist g std ≤ ε ∧ Tube.Stays (seen (c p) g) ∧ D p ≤ 2 * Tube.duration (seen (c p) g) := by
  obtain ⟨r, pr, tiny⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
    (Continuous.tendsto' (f := fun v : Fin n → ℝ => ‖toLp 2 v‖) (by fun_prop) 0 0 (by simp)).eventually_le_const (show (0 : ℝ) < 24⁻¹ by simp)
  obtain ⟨w, (hw : 0 < w), l₁, l₂, l₃, l₄⟩ := (eventually_mem_nhdsWithin.and ((eventually_small 1 pr).and ((eventually_small 2 pε).and
    ((eventually_small 1 (r := 24⁻¹ / 12)).and (eventually_small n (r := 32⁻¹)))))).exists
  refine ⟨w, hw, fun {P} _ c U => ?_⟩
  have p24 : (0 : ℝ) < 24⁻¹ := by simp
  let L := thickening 4⁻¹ (int '' (univ : Set (Fin n → ℤ)))
  have out {v} (m : v ∉ L) (k) : 4⁻¹ ≤ dist v (int k) := not_lt.1 fun l => m (mem_thickening_iff.2 ⟨_, ⟨k, trivial, rfl⟩, l⟩)
  obtain ⟨X₁, c₁, h₁⟩ := exists_least (U.fam_entry (.of 6 1) (24⁻¹ / 12) univ) (isCompact_shell 24⁻¹) (nonempty_shell (c (Divisors.nonempty P).some) p24.le)
  obtain ⟨X₂, c₂, h₂⟩ := exists_least (U.fam_T w univ) ((isCompact_closedBall 0 1).diff isOpen_thickening (t := L))
    ⟨fun _ => 2⁻¹, by norm_num, fun m => by
      obtain ⟨_, ⟨k, -, rfl⟩, d⟩ := mem_thickening_iff.1 m
      have d : |2⁻¹ - (k 0 : ℝ)| < 4⁻¹ := (dist_le_pi_dist _ _ 0).trans_lt d
      rw [abs_lt] at d
      have : (0 : ℝ) < k 0 ∧ (k 0 : ℝ) < 1 := by constructor <;> linarith
      norm_cast at this; omega⟩
  choose Y cY hY using fun i : Fin n => exists_least (U.fam_T w univ) (isCompact_closedBall (std i) w) (nonempty_closedBall.2 hw.le)
  obtain ⟨H, dom⟩ := Finset.sup'_induction (p := fun u => ∃ H, Dominates H u) Finset.univ_nonempty Y (fun _ a _ => dominated_max a)
    fun i _ => ⟨_, by simpa using (cY i).dominates.neg⟩
  obtain ⟨C₁, -, lower⟩ := exists_le_G_round n
  obtain ⟨C₂, upper⟩ := exists_entry_le_patch n
  refine ⟨fun p => min (X₁ p) (X₂ p) - Finset.univ.sup' Finset.univ_nonempty Y p, _, C₁ + C₂ - log w,
    ((c₁.max c₂).dominates.neg.sub dom).congr (fun _ => rfl) (by simp [neg_sup]), fun p b h => ?_, fun p s pos => ?_⟩
  · have z := h.1.z_pos
    have l : n * w ≤ 2⁻¹ := by linarith
    have r := rho_pos h.1
    obtain ⟨τ, e⟩ : ∃ τ, exp (τ / (c p).z) = √b.q.trace :=
      ⟨(c p).z * log _, by rw [mul_div_cancel_left₀ _ z.ne', exp_log (sqrt_pos.2 (trace_pos h.1))]⟩
    have sp : spread (c p) τ = rho b := by rw [spread_of h.1, e, rho]
    have sp' : spread (c p) (τ + (c p).z * log (w / rho b)) = w := by rw [spread_add z (by positivity), sp, div_mul_cancel₀ _ r.ne']
    have eT (v) : T (c p) w v = (c p).G (gap (round _ w) 1 (vec (toLp 2 v) 0)) := by rw [T, entry_one]; simp [Window.point]
    have a₁ : τ + (c p).z * log (w / rho b) - C₁ * (c p).z ≤ X₁ p := by
      obtain ⟨x, m, e⟩ := (h₁ p).1
      rw [e, entry_one]
      refine lower (toBlurred h.1) (by simp) (by linarith) (((h.free l _).mono le_rfl (by norm_num)).apart _) fun t cell => .inr ?_
      replace cell : b.fin t - (Window.of 6 1).lift x.2 ∈ lattice (Fin n) 1 := cell
      change _ ≤ ‖_ - x.1‖
      obtain rfl | ne := eq_or_ne t 0
      · have : x.2 = 0 := Window.InCell.unique (y := 0) (by simpa [Window.InCell] using cell) (by simp [Window.InCell])
        have := (m.resolve_right (by simp [this])).2.1
        rw [map_zero, map_zero, zero_sub, norm_neg]; linarith
      have := (Free.far (τ := 0) (K := (toBlurred h.1).size 0 (6 • t) + 1) (h.free l _) (t := 6 • t) (smul_ne_zero (by simp) ne) (by
        rw [finite_atom, map_nsmul, ← sub_add_cancel (b.fin t) ((Window.of 6 1).lift x.2), smul_add]
        refine add_mem (nsmul_mem cell 6) ?_
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (by simp), mul_one]; exact ((Window.of 6 1).inCell_lift x.2).mem)).resolve_left (by simp)
      rw [map_nsmul, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul, Nat.cast_ofNat] at this
      linarith [norm_sub_norm_le (real ((toBlurred h.1).atom t)) x.1, norm_le_of_shell m]
    have a₂ : τ + (c p).z * log (w / rho b) - C₁ * (c p).z ≤ X₂ p := by
      obtain ⟨v, m, e⟩ := (h₂ p).1
      rw [e, eT]
      refine lower (toBlurred h.1) hw sp'.le (((h.free l _).mono le_rfl (by linarith)).apart _) fun t cell => .inr ?_
      obtain ⟨k, e⟩ := b.fin_mem_lattice.1 (sub_zero (b.fin t) ▸ cell)
      grw [← norm_ofLp_le, real_atom]
      have d := dist_comb (fun i j => b.g j i) std (int k)
      have near : dist (fun i j => b.g j i) std ≤ w := (dist_pi_le_iff hw.le).2 fun i =>
        le_of_eq_of_le (by simp [dist_eq_norm, BallForms.pos_apply]; rfl) ((norm_ofLp_le _).trans (h.near i))
      rw [show ((b.pos fun i => t i) - real (vec (toLp 2 v) 0)).ofLp = comb (fun i j => b.g j i) (int k) - v by
        ext; simp [e, BallForms.pos_apply, comb_apply, Matrix.mulVec, dotProduct, mul_comm, show ∀ i, int k i = k i from fun _ => rfl],
        ← dist_eq_norm]
      grw [comb_std, near, l₄] at d
      linarith [out m.2 k, dist_triangle_left v (int k) (comb (fun i j => b.g j i) (int k)), mem_closedBall_zero_iff.1 m.1,
        norm_le_insert v (int k), dist_eq_norm v (int k)]
    have a₃ : Finset.univ.sup' Finset.univ_nonempty Y p ≤ τ + C₂ * (c p).z := by
      refine (Finset.sup'_apply ..).trans_le (Finset.sup'_le _ _ fun i _ => ?_)
      refine ((hY i p).2 (b.pos (Pi.single i 1)) (mem_closedBall_iff_norm.2 ((norm_ofLp_le _).trans (h.near i)))).trans
        (le_of_eq_of_le ?_ (upper (M := 1) h l hw (by linarith) (sp.trans_le h.small) e i))
      rw [eT, ← vec_real_finite ((toBlurred h.1).atom _), real_atom, cast_single]
      exact congrArg _ (gap_congr _ (by rw [sub_zero]; exact b.fin_mem_lattice.2 ⟨Pi.single i 1, by ext; simp [Pi.single_apply]⟩)).symm
    rw [log_div hw.ne' r.ne'] at a₁ a₂
    linarith [le_min a₁ a₂]
  dsimp only at pos ⊢
  have le (i) := Finset.univ.le_sup' Y (Finset.mem_univ i) p
  have m₁ := min_le_left (X₁ p) (X₂ p)
  have m₂ := min_le_right (X₁ p) (X₂ p)
  generalize min (X₁ p) (X₂ p) = x at pos m₁ m₂
  obtain ⟨y, hy⟩ : ∃ y, Finset.univ.sup' Finset.univ_nonempty Y p = 2 * y - x := ⟨_, (by ring : _ = 2 * ((Finset.univ.sup' Finset.univ_nonempty Y p + x) / 2) - x)⟩
  have lt : y < x := by linarith
  obtain ⟨A⟩ : Nonempty (Atoms (c p) (.of 6 1)) := inferInstance
  have C₀ := ((le_stop_iff A s p24).1 ((exists_le_stop A s p24).elim fun _ m => ((h₁ p).2 _ m.1).trans m.2)).mono tiny m₁
  have C₁ : Tests.Flat.Clear (c p) (closedBall 0 1 \ L) x := fun t q => ⟨(C₀ t q).1, fun v m i => by
    linarith [T_le s hw (lt_of_lt_of_le (b := 4⁻¹) (by linarith) (by simpa using out i.2 0)) 
      (C₀.mono (closedBall_subset_closedBall (by linarith)) q.le) m, (h₂ p).2 v i]⟩
  have C₂ := C₁.tiny le_rfl
  have (i : Fin n) : ∃ v ∈ pts (c p) y, dist v (std i) ≤ 2 * w := by
    obtain ⟨u, m, e⟩ := (hY i p).1
    by_contra! no
    rw [mem_closedBall] at m
    linarith [(le i).trans hy.le, le_T (b := y) s hw (show w < ‖u‖ by linarith [norm_le_insert u (std i), dist_eq_norm u (std i), norm_std (i := i)])
      fun t q => ⟨(C₂ t (q.trans lt)).1, fun v k d => by linarith [no v (pts_mono q.le k), dist_triangle v u (std i), mem_closedBall.1 d]⟩]
  choose g mem near using this
  replace near := (dist_pi_le_iff (by positivity)).2 near
  suffices S : Spans (c p) .univ 1 g y x by
    obtain ⟨a, b⟩ := S.stays s le_rfl (by grw [near]; linarith)
    exact ⟨g, near.trans l₂, a, by linarith⟩
  have S : Spans (c p) .univ (-1) g y x := ⟨lt, fun _ => mem _, by simp, fun k => (C₂ _ k).1, fun {_ v} _ _ _ => by linarith [norm_nonneg v]⟩
  refine { S with span := fun {t v} k q r => ?_ }
  by_cases th : v ∈ L
  swap
  · exact ⟨0, fun _ _ => rfl, by simp [(C₁ t k).2 v q ⟨by simpa, th⟩]⟩
  obtain ⟨-, ⟨j, -, rfl⟩, d⟩ := mem_thickening_iff.1 th
  have e := dist_comb g std (int j)
  grw [comb_std, near, show ‖int j‖ ≤ 2 by linarith [norm_le_insert v (int j), dist_eq_norm v (int j)]] at e
  exact ⟨j, by simp, C₂.eq (S.comb_mem (by simp)) q lt k (by linarith [dist_triangle_right (comb g (int j)) v (int j)])⟩

end FormsAsCovers.Infinity.Patch
