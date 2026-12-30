import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.PolynomialGrowth
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Weights
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Atlas

namespace FormsAsCovers.Infinity.True.Base

open Grand.Limit hiding Tame
open Filter Topology Set Polar
open FormsAsCovers.Graph (IsDivisor)
open Near.Copy (isDivisor_of_domLE eventually_domLE)

variable {Q : Type} [Divisors Q] {z v : Q → ℝ} {x : Point 1} {g : ℂ} {δ : ℝ}

theorem exists_exp (n : ∀ q, 0 ≤ z q) (dz : IsDivisor z) (d : IsDivisor v) :
    ∃ w, IsDivisor w ∧ ∀ q t, 0 < z q → t ≤ 0 → v q = z q * t → w q = z q * Real.exp t := by
  let S : Near.Copy.Sample _root_.Unit Q {a : Q × ℝ // 0 < z a.1 ∧ a.2 ≤ 0 ∧ v a.1 = z a.1 * a.2} :=
    ⟨z, fun _ => 2, fun _ => (), (·.1.1), fun _ => le_rfl, n, dz, (·.2.1)⟩
  have has : S.Has (·.1.2) := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_domLE d)).mono fun _ d _ => ⟨v, d, fun t _ => t.2.2.2⟩
  obtain ⟨_, h⟩ := Eventually.exists (has.exp (·.2.2.1))
  exact (h ()).imp fun w e => ⟨isDivisor_of_domLE e.1, fun q t a b c => e.2 ⟨(q, t), a, b, c⟩ rfl⟩

noncomputable def scalar (ne : g ≠ 0) : Frame 1 := ⟨g⁻¹ • 1, g • 1, 1, 1, 1, one_ne_zero, by simp [ne], by simp⟩

theorem scalar_map (ne : g ≠ 0) : (scalar ne).map x = (g⁻¹ • x.1, g⁻¹ • x.2.1, x.2.2) := by
  ext <;> simp [Frame.map, scalar, move, Matrix.smul_mulVec]

theorem scalar_le (ne : g ≠ 0) : (scalar ne).EntriesBoundedBy₄ (2 + (‖g‖ + ‖g‖⁻¹)) := by
  have := norm_nonneg g; have := inv_nonneg.2 this
  constructor <;> simp [scalar] <;> linarith

theorem close_one (a : ‖x.1 0 0 - 1‖ ≤ δ) (b : ‖x.2.1 0 * x.2.2 0‖ ^ 2 ≤ δ) : Close δ x := by
  have p := (norm_nonneg _).trans a
  refine max_le ((pi_norm_le_iff_of_nonneg p).2 ?_) ((pi_norm_le_iff_of_nonneg p).2 fun i => (pi_norm_le_iff_of_nonneg p).2 ?_)
  · simpa [invar] using a
  revert i; simpa [invar, outerProductEntry, sq] using b

variable (L : Labels 1 Q)

def HasModulus (q : Q) (s : ℝ) : Prop := s ∈ Ioc 0 1 ∧ ∀ κ x, L.At κ q x → ‖x.2.1 0 * x.2.2 0‖ = s

def Reaches (S : Set Q) : Prop := ∃ u, IsDivisor u ∧ ∀ q s, HasModulus L q s →
  u q ≤ L.z q * (s.log / 8).exp ∧ (q ∈ S → L.z q * (s.log / 8).exp ≤ u q)

variable {L} {S T : Set Q}

theorem reaches_empty : Reaches L ∅ := ⟨_, .zero, fun q _ _ => ⟨mul_nonneg (L.z_nonneg q) (Real.exp_nonneg _), nofun⟩⟩

theorem Reaches.mono (h : Reaches L T) (l : S ⊆ T) : Reaches L S := h.imp fun _ => .imp_right fun h q s m => (h q s m).imp_right (· ∘ @l q)

theorem Reaches.union : Reaches L S → Reaches L T → Reaches L (S ∪ T)
  | ⟨_, d, h⟩, ⟨_, e, k⟩ => ⟨_, d.max e, fun q s m => ⟨max_le (h q s m).1 (k q s m).1, fun o => le_max_iff.2 (o.imp (h q s m).2 (k q s m).2)⟩⟩

variable (L)

theorem exists_reaches : ∃ δ > 0, ∀ {g : ℂ} (ne : g ≠ 0), Reaches L {q | ∃ κ x, L.At κ q x ∧ Close δ ((scalar ne).map x)} := by
  obtain ⟨ρ, K, M, h⟩ := exists_polarises 1 2
  obtain ⟨ε, pε, close⟩ := exists_close 1 h.pos
  obtain ⟨δ, pδ, _, tent⟩ := L.tent ε pε
  obtain ⟨A, _, d⟩ := h.atom (0, 0, true) (fun _ => 1) contDiff_const
  obtain ⟨_, logs⟩ := L.exists_divisor (f := logAtom (probe 1 (0, 0, true))) (w := A * K) M.succ_ne_zero (dominates_congr (d _ M.le_succ) fun _ _ => mul_one _)
    (by simpa using weight_comb (weight_polar (n := 1) K) (weight_polar K) A 0) (weight_zero (phase_invariant_logAtom _))
  obtain ⟨cells, classes⟩ := L.exists_classes M.succ_ne_zero
  refine ⟨δ, pδ, fun {g} ne => (cells.sup_induction (p := Reaches L) (f := fun κ => {q | ∃ x, L.HasLabelModulo (M + 1) κ q x ∧ Close δ ((scalar ne).map x)}) reaches_empty
    (fun _ a _ => a.union) fun κ _ => ?_).mono fun q ⟨κ, x, a, c⟩ => let ⟨ν, m, e⟩ := classes κ; Finset.le_sup (α := Set Q) m ⟨x, ⟨κ, a, e⟩, c⟩⟩
  obtain ⟨R, R2, RM, Rg⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((eventually_ge_atTop ((M + 1 : ℕ) : ℝ)).and (eventually_ge_atTop (2 + (‖g‖ + ‖g‖⁻¹))))).exists
  obtain ⟨v, dv, ev⟩ := logs R R2 _ κ ((scalar_le ne).mono Rg)
  obtain ⟨D, dD, -, big, on⟩ := tent R R2 _ (M + 1) (L.key (M + 1) κ) ((scalar_le ne).mono Rg) M.succ_ne_zero RM
  obtain ⟨w, dw, ew⟩ := exists_exp L.z_nonneg L.convex_z.isDivisor (((isDivisor_of_domLE dv).sub (L.convex_z.isDivisor.const_mul (2 / ‖g‖).log)).const_mul 8⁻¹)
  refine ⟨_, dw.min (isDivisor_of_domLE dD), fun q s m => ?_⟩
  have neg : s.log / 8 ≤ 0 := by linarith [Real.log_nonpos m.1.1.le m.1.2]
  have eq (pos : 0 < D q) : w q = L.z q * (s.log / 8).exp := by
    obtain ⟨ν, x, a, key, c⟩ := on q pos
    have : ‖alphaAt ((scalar ne).map x) (probe 1 (0, 0, true))‖ * len ((scalar ne).map x).2.1 = 2 / ‖g‖ * s := by
      rw [← m.2 ν x a, le_antisymm (by simpa using len_le' ((scalar ne).map x).2.1) (norm_le_len' ((scalar ne).map x).2.1)]
      simp [scalar_map, alphaAt, dotProduct, atomVec, probe, Pi.norm_def, one_add_one_eq_two, map_ofNat]; ring
    refine ew q _ (L.tame a).1 neg ?_
    rw [ev q x ⟨ν, a, by simpa [scalar] using key⟩ (close _ c), logAtom, this, Real.log_mul (by positivity) m.1.1.ne']; ring
  refine ⟨(le_or_gt (D q) 0).elim (fun l => min_le_of_right_le (l.trans (mul_nonneg (L.z_nonneg q) (Real.exp_nonneg _)))) fun p => min_le_of_left_le (eq p).le, ?_⟩
  rintro ⟨x, ⟨ν, a, key⟩, c⟩
  have le := big ν q x a key c
  exact le_min (eq ((L.tame a).1.trans_le le)).ge ((mul_le_of_le_one_right (L.z_nonneg q) (Real.exp_le_one_iff.2 neg)).trans le)

theorem exists_modulus : ∃ δ > 0, ∃ u, IsDivisor u ∧ ∀ κ q x s, L.At κ q x → x.1 0 0 ≠ 0 → |‖x.1 0 0‖.log| ≤ 2 → HasModulus L q s → s ≤ δ →
    u q = L.z q * (s.log / 8).exp := by
  obtain ⟨δ, pδ, h⟩ := exists_reaches L
  have compact : IsCompact {g : ℂ | Real.exp (-2) ≤ ‖g‖ ∧ ‖g‖ ≤ Real.exp 2} :=
    (isCompact_closedBall 0 (Real.exp 2)).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ m => by simpa using m.2
  obtain ⟨u, d, e⟩ := compact.induction_on (p := fun K => Reaches L {q | ∃ κ x, L.At κ q x ∧ x.1 0 0 ∈ K ∧ ‖x.2.1 0 * x.2.2 0‖ ≤ Real.exp (-2) * √δ})
    (by simpa using reaches_empty) (fun _ _ l r => r.mono fun _ ⟨κ, x, a, b, c⟩ => ⟨κ, x, a, l b, c⟩)
    (fun _ _ r s => (r.union s).mono fun _ ⟨κ, x, a, b, c⟩ => b.imp (⟨κ, x, a, ·, c⟩) (⟨κ, x, a, ·, c⟩)) fun g m => by
      have pos := (Real.exp_pos _).trans_le m.1; have ne := norm_pos_iff.1 pos
      refine ⟨_, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds g (mul_pos pos pδ)), (h ne).mono fun _ ⟨κ, x, a, b, c⟩ => ⟨κ, x, a, ?_⟩⟩
      refine close_one ?_ ((Real.le_sqrt (norm_nonneg _) pδ.le).1 ?_) <;> simp only [scalar_map, Pi.smul_apply, smul_eq_mul]
      · rwa [← inv_mul_cancel₀ ne, ← mul_sub, norm_mul, norm_inv, inv_mul_le_iff₀ pos, ← dist_eq_norm]
      grw [mul_assoc, norm_mul, norm_inv, inv_mul_le_iff₀ pos, c, m.1]
  refine ⟨Real.exp (-2) * √δ, by positivity, u, d, fun κ q x s a ne l m le => (e q s m).1.antisymm ((e q s m).2 ⟨κ, x, a, ?_, (m.2 κ x a).trans_le le⟩)⟩
  exact (abs_le.1 l).imp (Real.le_log_iff_exp_le (by positivity)).1 (Real.log_le_iff_le_exp (by positivity)).1

end FormsAsCovers.Infinity.True.Base
