import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main

namespace FormsAsCovers.Infinity.True.Single

open Grand.Limit hiding Tame
open Filter Topology Set Polar
open FormsAsCovers.Infinity.Unit (slideMap periodMap)
open FormsAsCovers.Infinity.Norm (Size by₁ lower)
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ} {x : Point n} {P : Type} [Divisors P]

noncomputable def share (t : Vec n) (x : Point n) : ℝ := (‖x.2.1 ⬝ᵥ t‖ / len x.2.1) ^ 2

theorem phase_invariant_share (t : Vec n) : IsUnitScalingInvariant (share t) := fun c d e x => by
  simp only [share, rescale, smul_dotProduct, norm_smul, len_mul, mul_div_mul_left _ _ (show ‖c‖ ≠ 0 from fun z => by simp [z] at e)]

theorem share_le (j) : |share (atomVec (probe n j)) x| ≤ 4 := by
  have le i := (norm_le_pi_norm x.2.1 i).trans (norm_le_len' _)
  have : x.2.1 ⬝ᵥ atomVec (probe n j) = x.2.1 j.1 + x.2.1 j.2.1 * if j.2.2 then 1 else .I := by
    obtain ⟨i, k, _ | _⟩ := j <;>
      simp [dotProduct, atomVec, probe, Pi.single_apply, mul_add, Finset.sum_add_distrib, apply_ite GaussianInt.toComplex, GaussianInt.toComplex_def']
  have p : 0 ≤ len x.2.1 := Real.sqrt_nonneg _
  rw [share, abs_sq, show (4 : ℝ) = 2 ^ 2 by norm_num, this]; gcongr
  exact div_le_of_le_mul₀ p two_pos.le ((norm_add_le_of_le (le _) (by split_ifs <;> simpa using le _)).trans (two_mul _).ge)

theorem fderiv_share (F : Frame n) (ne : (F.map x).2.1 ≠ 0) : ∃ μ : Vec n, ∀ t, ContDiffAt ℝ 2 (fun x => share t (F.map x)) x ∧ ∀ v,
    fderiv ℝ (fun x => share t (F.map x)) x v =
      2 / len (F.map x).2.1 ^ 2 * (conj ((F.map x).2.1 ⬝ᵥ t) * (F.h *ᵥ v.2.1 - (μ ⬝ᵥ F.h *ᵥ v.2.1) • (F.map x).2.1) ⬝ᵥ t).re := by
  have pos := pow_pos (len_pos' ne) 2
  refine ⟨(len (F.map x).2.1 ^ 2)⁻¹ • fun i => conj ((F.map x).2.1 i), fun t => ?_⟩
  simp only [share, div_pow, len_sq'] at pos ⊢
  have s i : ContDiff ℝ 2 fun x => (F.map x).2.1 i := contDiff_pi.1 ((moveContinuousLinearMap₂ F.h (complex F.γ)).restrictScalars ℝ).contDiff.snd.fst i
  have s := ((ContDiff.sum (s := .univ) fun i _ => (s i).mul (contDiff_const (c := t i))).norm_sq ℝ).contDiffAt.fun_div
    (ContDiff.sum fun i _ => (s i).norm_sq ℝ).contDiffAt pos.ne'
  refine ⟨s, fun v => ?_⟩
  have d i : HasDerivAt (fun s : ℝ => (F.map (x + s • v)).2.1 i) ((F.h *ᵥ v.2.1) i) 0 := by
    simpa [Frame.map, move, Matrix.mulVec_add, Matrix.mulVec_smul] using (hasDerivAt_id (0 : ℝ)).smul_const ((F.h *ᵥ v.2.1) i)
  refine (((s.differentiableAt two_ne_zero).hasFDerivAt.hasLineDerivAt v).unique ((HasDerivAt.fun_sum fun i _ => (d i).mul_const (t i)).norm_sq.fun_div
    (HasDerivAt.fun_sum fun i _ => (d i).norm_sq) (by simpa using pos.ne'))).trans ?_
  simp only [zero_smul, add_zero, ← Finset.mul_sum, sub_dotProduct, smul_dotProduct, Complex.inner, ← Complex.re_sum, mul_comm _ (conj _)]
  simp only [dotProduct]
  generalize ∑ i, ‖(F.map x).2.1 i‖ ^ 2 = l at pos
  generalize ∑ i, (F.map x).2.1 i * t i = a
  generalize ∑ i, (F.h *ᵥ v.2.1) i * t i = b
  generalize ∑ i, conj ((F.map x).2.1 i) * (F.h *ᵥ v.2.1) i = c
  simp [Complex.sq_norm, Complex.normSq_apply]; field_simp; ring

variable (L : Labels n P) [NeZero n]

theorem exists_shares : ∃ δ > 0, ∃ C : ℕ, ∀ R ≥ 2, ∀ F : Frame n, F.EntriesBoundedBy₄ R → ∃ H, IsConvex H ∧ SizeLE H (R ^ C) ∧ ∃ M ≠ 0, ∀ j κ X, |X| ≤ 8 →
    ∃ v, IsConvex v ∧ ∀ p x, L.HasLabelModulo M κ p x → Close δ (F.map x) → v p = H p - L.z p * ((share (atomVec (probe n j)) (F.map x) - X) / 4) ^ 2 := by
  classical
  obtain ⟨ρ, K, M₀, h⟩ := exists_polarises n 2
  obtain ⟨δ, δ0, close⟩ := exists_close n h.pos
  choose C₂ h₂ using fun t : Vec n => show ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame n) κ, F.EntriesBoundedBy₄ R → ∃ v, DominatedSizeLE v (R ^ C) ∧ ∀ p x, L.HasLabelModulo ((M₀ + 1) * F.d) κ p x →
      Inside (leafPatch n 2 ρ) (F.map x) → v p = L.z p * share t (F.map x) by
    obtain ⟨A, -, d⟩ := h.smooth _ (Complex.reCLM.contDiff.comp (f := fun c => ∑ a, ∑ b, c.2.1 a b * (t a * conj (t b))) (by fun_prop))
    refine L.exists_divisor (f := share t) (w := A * K) M₀.succ_ne_zero (dominates_congr (d _ M₀.le_succ) fun x _ => .trans (congrArg Complex.re ?_) (Complex.ofReal_re _))
      (by simpa using weight_comb (weight_polar (n := n) K) (weight_polar K) A 0) (weight_zero (phase_invariant_share t))
    rw [share]; push_cast; rw [div_pow, ← Complex.mul_conj']
    simp only [coords, dotProduct, map_sum, map_mul, Finset.sum_mul_sum, Finset.sum_div, Complex.star_def]; congr! 2; ring
  obtain ⟨D, hD⟩ := (eventually_all.2 fun j => eventually_ge_atTop (C₂ (atomVec (probe n j)))).exists
  obtain ⟨A, A0, square⟩ := L.exists_square
  obtain ⟨E, cells⟩ := L.exists_cells
  obtain ⟨C, hC⟩ := pol fun R => Fintype.card (Fin n × Fin n × Bool) * (((M₀ + 1) * R) ^ E * (A * (2 * R ^ D + 8)))
  refine ⟨δ, δ0, C, fun R R2 F le => ?_⟩
  have z := mul_ne_zero M₀.succ_ne_zero F.ne
  choose H cH sH all using fun j => cells ((M₀ + 1) * R) (by nlinarith [M₀.cast_nonneg (α := ℝ)]) (A * (2 * R ^ D + 8)) (by positivity) _
    (fun O H => ∀ X, |X| ≤ 8 → ∃ v, IsConvex v ∧ ∀ p x, O p x → Close δ (F.map x) → v p = H p - L.z p * ((share (atomVec (probe n j)) (F.map x) - X) / 4) ^ 2)
    z (by push_cast; gcongr; exact le.d) fun κ => by
      obtain ⟨v, dv, ev⟩ := h₂ (atomVec (probe n j)) R R2 F κ le
      obtain ⟨s, H, t, d⟩ := dv.mono (pow_le_pow_right₀ (by linarith) (hD _))
      refine (square (S := 2 * R ^ D + 8) (μ := 8) d.1 d.2 ((t.add s).mono (by linarith)) ((t.sub s).mono (by linarith))
        (by positivity) (by linarith [s.nonneg])).imp fun G g => ⟨g.1, g.2.1, fun X l => (g.2.2 X l).imp fun w e => ⟨e.1, fun p x on cl => ?_⟩⟩
      rw [e.2 p (H p) _ on.pos ((share_le (x := F.map x) j).trans (by norm_num)) (by rw [ev p x on (close _ cl)]) (by rw [ev p x on (close _ cl)])]; ring
  refine ⟨_, convex_sum (s := .univ) fun j _ => cH j, (SizeLE.sum fun j _ => sH j).mono (by rw [Finset.sum_const, nsmul_eq_mul]; exact hC R R2), _, z, fun j κ X l => ?_⟩
  obtain ⟨H', above, q⟩ := all j κ
  obtain ⟨v, cv, ev⟩ := q X l
  exact ⟨_, (cv.add above).add (convex_sum (s := Finset.univ.erase j) fun j _ => cH j), fun p x a b => by
    rw [ev p x a b, Finset.sum_erase_eq_sub (Finset.mem_univ j)]; ring⟩

theorem eventually_dp : ∃ y₀ > 0, ∃ C : ℕ, ∀ᶠ H in large P, ∀ R ≥ 2, ∀ x : Point n, Within R x → x.2.2 ≠ 0 → ‖yAt x‖ ≤ y₀ → ∀ i, ‖x.2.1 i‖ = ‖x.2.1‖ →
    ∀ e k, Size (L.covectors H x) 1 (by₁ (lower x i (Newton.idx e (.inl k))) exteriorUnit) (R ^ C) := by
  obtain ⟨δ, δ0, _, shares⟩ := exists_shares L
  obtain ⟨y₁, p₁, c, frames⟩ := eventually_frames (half_pos δ0) shares
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  obtain ⟨C, hC⟩ := pol fun R => 4 * Fintype.card (Fin n × Fin n × Bool) * (4 * n ^ 4 * (R ^ c) ^ 2 * R * (2 * R ^ c * 4))
  refine ⟨_, lt_min p₁ p₂, C, ?_⟩
  filter_upwards [frames, flat, eventually_convex] with H frames flat cH R R2 x w hα small i top e k
  obtain ⟨S, (RS : R ≤ S), SR, F, H', le, cl, ⟨M, z, all⟩, above⟩ := frames R R2 x w (small.trans (min_le_left ..))
  have S2 := R2.trans RS
  have hp : (F.map x).2.1 ≠ 0 := fun z => w.ne (by rw [← F.back_map x]; simp [Frame.back, move, z])
  obtain ⟨μ, diff⟩ := fderiv_share F hp
  have size {g : Matrix (Fin n) (Fin n) ℂ} (a : ∀ i j, ‖g i j‖ ≤ S) (v) : ‖g *ᵥ v‖ ≤ n * S * ‖v‖ :=
    (pi_norm_le_iff_of_nonempty _).2 fun i => (Norm.norm_dot (a i) (norm_le_pi_norm v)).trans (by linarith)
  have sq j : L.Squares H' x 4 fun x => share (atomVec (probe n j)) (F.map x) := by
    have near := ((((contDiff_invar (k := 0)).continuous.comp (show Continuous F.map from (moveContinuousLinearMap₂ _ _).continuous)).sub
      continuous_const).norm.continuousAt.eventually_le_const (lt_of_le_of_lt cl (half_lt_self δ0)))
    refine ⟨fun c d e y => by simp only [Frame.map, move_rescale, phase_invariant_share _ c d e], (diff _).1, M, z, _, eventually_saturate (exists_uAt w.ne hα).choose_spec near,
      fun κ => (all j κ _ ((share_le j).trans (by norm_num))).imp fun v q => ⟨q.1, fun p y on m => q.2 p y on ?_⟩⟩
    obtain ⟨c, d, e, m⟩ := m y rfl
    simpa only [Set.mem_ofPred, Pi.sub_apply, Function.comp, Frame.map, move_rescale, phase_invariant_invar c d e] using! m
  refine size_mono ((flat x w.ne hα w.det (small.trans (min_le_right ..))).size hα (B := 4 * n ^ 4 * S ^ 2 * R) four_pos (one_le_pow₀ (by linarith)) (by positivity)
    cH above sq (norm_pos_iff.1 (top ▸ norm_pos_iff.2 w.ne)) (fun a b M a0 _ M0 l => ?_) e) (le_trans (by gcongr) (hC R R2))
  obtain ⟨ν, eν⟩ : ∃ ν, μ ⬝ᵥ F.h *ᵥ a.1 = ν := ⟨_, rfl⟩
  have one : ‖F.h *ᵥ a.1 - ν • (F.map x).2.1‖ ≤ 2 * (M * n ^ 2 * ‖(F.map x).2.1‖) := norm_le_of_dotProduct_atomVec_le (F.map x).2.1 fun j big => by
    obtain ⟨c, c1, e⟩ := Complex.exists_norm_eq_mul_self (conj ((F.map x).2.1 ⬝ᵥ atomVec (probe n j)) * (F.h *ᵥ a.1 - ν • (F.map x).2.1) ⬝ᵥ atomVec (probe n j))
    replace l := le_of_abs_le (l j (conj c) (by simpa)).1
    rw [(diff _).2, show (periodMap n (conj (conj c) • a) + slideMap x (conj c • b)).2.1 = c • a.1 by simp [Unit.periodMap_apply, Unit.slideMap_apply],
      Matrix.mulVec_smul, dotProduct_smul, eν, smul_assoc, ← smul_sub, smul_dotProduct, smul_eq_mul, mul_left_comm, ← e, Complex.ofReal_re, norm_mul, Complex.norm_conj,
      div_mul_eq_mul_div, div_le_iff₀ (pow_pos (len_pos' hp) 2), ← mul_assoc] at l
    have := len_pos' hp
    grw [← big, len_le'] at l
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.2 hp)
  have two := (size le.h' _).trans (mul_le_mul_of_nonneg_left one (by positivity))
  rw [show (F.map x).2.1 = F.h *ᵥ x.2.1 from rfl, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, F.left, Matrix.one_mulVec] at two
  grw [size le.h, (norm_point x).2.1.trans w.le] at two
  have p := (norm_le_pi_norm _ i).trans two; have q := (norm_le_pi_norm _ k).trans two
  simp only [Pi.sub_apply, Pi.smul_apply, a0, zero_sub, norm_neg, norm_smul, top] at p q
  grw [Sum.elim_inl, norm_le_insert' (a.1 k) (ν • x.2.1 k), q, norm_smul, norm_le_pi_norm x.2.1, p]; linarith

def Uniform (S : Set (Idx n → ℂ)) (x : Point n) (K : ℝ) : Prop := ∃ i, x.2.1 i ≠ 0 ∧ ∀ a, Size S 1 (by₁ (lower x i a) exteriorUnit) K

def IsUniform {Y : Tests.Space P} {F : Norm.Fibre Y} (A : Norm.Atlas n F) : Prop := ∃ C : ℕ, ∀ R ≥ 2, ∀ x ∈ A.Ω, Within R x → Uniform (A.short x) x (R ^ C)

theorem eventually_isUniform : ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Norm.Fibre Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = L.z → F.H = H →
    ∀ {A : Norm.Atlas n F} {N κ}, L.IsAtlas A N κ y₀ → IsUniform A := by
  obtain ⟨y₁, p₁, lifts⟩ := L.eventually_lifts
  obtain ⟨y₂, p₂, c, crude⟩ := L.eventually_frame_covectors_pow
  obtain ⟨y₃, p₃, d, dp⟩ := eventually_dp L
  obtain ⟨C, hC⟩ := pol fun R => R ^ d + R ^ c * c.factorial * Real.exp 1 * R
  filter_upwards [Ioc_mem_nhdsGT p₁, Ioc_mem_nhdsGT p₂, Ioc_mem_nhdsGT p₃] with y₀ l₁ l₂ l₃
  filter_upwards [lifts, crude, dp] with H lifts crude dp Y F hY ez eH A N κ atlas
  refine ⟨C, fun R R2 x mem w => ?_⟩
  obtain ⟨hp, hα, ne, small⟩ : x ∈ domain n y₀ := atlas.domain ▸ mem
  have short : L.covectors H x ⊆ A.short x := fun _ ⟨s, f, loc, e⟩ => ⟨s, f, atlas.labels ▸ Labels.Loc.cover hY (lifts F hY ez eH x hp ne (small.le.trans l₁.2)) hp hα ne
    (fun _ c d e y => by simp only [f.2.2 c d e y]) (loc.congr fun _ _ => by rw [ez, eH]; ring), e⟩
  obtain ⟨i, top⟩ := exists_norm_eq x.2.1
  refine ⟨i, norm_pos_iff.1 (top ▸ norm_pos_iff.2 hp), fun a => .mono ?_ short⟩
  obtain ⟨e, k | k, rfl⟩ : ∃ e j, a = Newton.idx e j := by cases a; exacts [⟨false, _, rfl⟩, ⟨true, _, rfl⟩]
  · exact size_mono (dp R R2 x w hα (small.le.trans l₃.2) i top e k) ((le_add_of_nonneg_right (by positivity)).trans (hC R R2))
  have α := norm_pos_iff.2 hα
  obtain ⟨s, ps, es⟩ : ∃ s ≥ 0, Real.exp s = R / ‖x.2.2‖ := ⟨_, Real.log_nonneg ((one_le_div α).2 ((norm_point x).2.2.trans w.le)), Real.exp_log (by positivity)⟩
  refine size_mono ((crude (R * (1 + s)) (by nlinarith) x (w.mono (by nlinarith)) ?_ (small.le.trans l₂.2) i top).size _)
    (le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hC R R2))
  · grw [show -(R * (1 + s)) ≤ -s by nlinarith, Real.exp_neg, es, inv_div]; exact div_le_self α.le (by linarith)
  grw [mul_pow, (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + s) (by positivity) c), Real.exp_add, es]
  · rw [show Norm.unitOf x _ = ‖x.2.2‖ by cases e <;> rfl]; apply le_of_eq; field_simp
  exact Norm.unitOf_nonneg _

end FormsAsCovers.Infinity.True.Single
