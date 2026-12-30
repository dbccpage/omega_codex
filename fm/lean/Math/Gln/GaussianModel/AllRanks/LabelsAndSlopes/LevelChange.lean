import Gln.GaussianModel.AllRanks.Chart.Linear
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.DualLattices

namespace Grand.Label
open MeasureTheory Set Tube Limit Chain
variable {n d M M' : ℕ} [NeZero M] [NeZero M'] {N N' : Window} {U : Chart n N} {U' : Chart n N'} {c : Chain n} {k : ℤ} {φ : Test (Fin n) ℝ} {θ : ℝ}
  {ψ : Euc (Fin n) → ℝ}

theorem mass_sheet (h : U'.IsSheet U) (s : U'.IsSharp c) (f : N.Fits φ) : (U.ball c).mass φ = (U'.ball c).mass φ := by
  obtain ⟨a, b⟩ := h.enter_leave s
  rw [← mass_eq (h.isSharp s) f ⟨a, s.enter_lt.trans_le b⟩, ← mass_eq s (f.mono h.divides.den h.divides.mod) ⟨le_rfl, s.enter_lt⟩]
  exact Free.mass_eq (atoms_enter s ▸ free_lattice s h.clean.1) s.z_eq (enter_mem s) h.divides.mod φ

theorem half_sheet (h : U'.IsSheet U) (A : U.Adapted k) (m : c ∈ U'.patch) (f : N.Fits φ) (e : U'.IsSharp c → θ = (U'.ball c).mass φ) (one : ψ 0 = 1) (a) :
    half (exactCut N' k a) φ c - half (exactCut N k a) φ c = θ * (hodge (exactCut N' k a) ψ c - hodge (exactCut N k a) ψ c) := by
  have f' := f.mono h.divides.den h.divides.mod
  obtain s | s := c.z_nonneg.lt_or_eq'
  · rw [half_level s f f', hodge_level s N N', sub_self, sub_self, mul_zero]
  replace s : U'.IsSharp c := ⟨m, s⟩
  have s₀ := h.isSharp s
  obtain ⟨l, l'⟩ := h.enter_leave s
  rw [s.half_eq (h.adapted A) a f', s₀.half_eq A a f, s.hodge_eq (h.adapted A), s₀.hodge_eq A, s.before_eq f' (s.cutTime_mem k), s₀.before_eq f (s₀.cutTime_mem k),
    h.before s.meets_enter le_rfl, s₀.before_eq f ⟨l, s.enter_lt.le.trans l'⟩, mass_sheet h s f, e s, one]
  ring

theorem hodge'_sheet {U : Chart n (.sym M)} {U' : Chart n (.sym M')} (h : U'.IsSheet U) (A : U.Adapted k) (m : c ∈ U'.patch)
    (e : U'.IsSharp c → θ = (U'.ball c).density) (one : ψ 0 = 1) (φ) :
    hodge' (.sym M') k φ c - hodge' (.sym M) k φ c = -(φ 0 * θ) * (hodge (exactCut (.sym M') k 0) ψ c - hodge (exactCut (.sym M) k 0) ψ c) := by
  obtain s | s := c.z_nonneg.lt_or_eq'
  · rw [hodge'_level (Chart.inTube m) s (.sym M) (.sym M'), hodge_level s (.sym M) (.sym M'), sub_self, sub_self, mul_zero]
  replace s : U'.IsSharp c := ⟨m, s⟩
  obtain ⟨ρ, hρ, b⟩ := narrow_of_clean h.clean_base
  obtain ⟨ρ', hρ', b'⟩ := narrow_of_clean h.clean
  have r := lt_min hρ hρ'
  replace b := b c _ (h.isSharp s) (by simp) (cell_round_zero r one_ne_zero) fun x z => (lt_min_iff.1 (lt_of_cell_ne r one_ne_zero z).2).1
  replace b' := b' c _ s (by simp) (cell_round_zero r one_ne_zero) fun x z => (lt_min_iff.1 (lt_of_cell_ne r one_ne_zero z).2).2
  rw [b.hodge'_eq (h.isSharp s) A, b'.hodge'_eq s (h.adapted A)]
  linear_combination -φ 0 * half_sheet h A m (fits_mirror b.level) (fun _ => (e s).trans (b'.spec s).1.symm) one 0

theorem half_moved {P : Type} [Places n P] {p : P} (cl : U.datum.Clean) (A : U.Adapted k) (m : chain p ∈ U.patch) (dv : d ∣ N.mod) (f : N.Fits φ)
    (f' : N.Fits (shrink d φ)) (e : U.IsSharp (chain p) → θ = (U.ball (chain p)).mass φ) :
    half (exactCut N k (Real.log d)) (shrink d φ) (chain p) = half (exactCut N k 0) φ (chain p) + φ 0 * (chain p).anomaly d - θ * (chain p).zp d := by
  have conv := converges_exact (Chart.inTube m) k 0 f
  generalize chain p = c at *
  have hd := ne_zero_of_dvd_ne_zero (NeZero.ne _) dv
  obtain s | s := c.z_nonneg.eq_or_lt'
  · rw [half_shrink ⟨m, s⟩ cl A dv f f' 0, e ⟨m, s⟩, anomaly_of_sharp s hd]; ring
  have mass (t) : (c.ball N t).mass (shrink d φ) = (c.ball N (t - c.anomaly d)).mass φ := by
    obtain ⟨_, _, b⟩ := c.exists_isBlurred s
    rw [← c.mass_eq_ball N (mem_times_of_pos s _ _) f, ← c.mass_eq_ball N (mem_times_of_pos s _ _) f']
    simpa only [sub_add_cancel, mass_apply, b.measure_eq] using (c.mass_mul N.mod hd (t - c.anomaly d) φ).symm
  have zp := (mul_eq_zero.1 (c.z_mul_fibreWeight d)).resolve_left s.ne'
  have cut (t) : exactCut N k (Real.log d) (c.ball N t) = exactCut N k 0 (c.ball N (t - c.anomaly d)) := by
    rw [exactCut_zero, exactCut, move_ball_eq, c.anomaly_nat hd, zp, zero_sub, sub_neg_eq_add]
  have ind (t) : (Iic 0).indicator (fun _ => φ 0) (t - c.anomaly d) = (Iic (c.anomaly d)).indicator (fun _ => φ 0) t := by simp [indicator_apply]
  simp only [Ample.Converges, half, total, c.times_of_z_pos _ s, indicator_univ, mass, cut, exactCut_origin c.dim_ne_zero, mass_zero, one_mul,
    shrink_apply (Nat.cast_ne_zero.2 hd), smul_zero, zp, mul_zero, sub_zero] at conv ⊢
  rw [← integral_sub_right_eq_self (fun t => exactCut N k 0 (c.ball N t) * _ - _) (c.anomaly d)]
  replace conv := conv.comp_sub_right (c.anomaly d)
  simp only [ind] at conv ⊢
  rw [(integral_origin conv).2, add_comm]

end Grand.Label
