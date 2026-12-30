import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CentralMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.LowFamiliesEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part09
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Existence
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.EndpointAtPrime

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Es
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx
open JetTheory (nm)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {e e' : BoxSides c.b c.V} {m : ℕ → ℕ}

theorem ex_up (ι : ExponentialSizeIndexSets c.b) (h : ∀ᶠ j in c.UU, ∀ u, e'.e j u ≤ c.Q j ^ (2 * k) ∧ (e.e j u * c.τ j ≤ e'.e j u ∨ e.e j u ∣ e'.e j u)) :
    ∃ r, c.S.AsymptoticMatrixCondition (upM ι e' e (JetModuleSystems.blk (fun _ => K) e r)) := by
  obtain ⟨r, d⟩ := Ca.mk_sd (c := c) (fun j u => e'.e j u / e.e j u) (by
    filter_upwards [h, c.τ_pos] with j a p u
    exact ⟨Nat.div_pos ((a u).2.elim (Nat.le_mul_of_pos_right _ p).trans (Nat.le_of_dvd (e'.pos j u))) (e.pos j u), (Nat.div_le_self _ _).trans (a u).1⟩)
  refine ⟨r, Ca.quasiIsometry_of_exponent_quotient d fun u => tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ).comp c.τ_top)).const_sub 1) tendsto_const_nhds (g := fun j => 1 - (c.τ j : ℝ)⁻¹) ?_
      (d.mono fun j d => div_le_one_of_le₀ (Nat.cast_le.2 (d u ▸ Nat.mul_div_le _ _)) (Nat.cast_nonneg _))⟩
  filter_upwards [h, c.τ_pos, d] with j a p d
  rw [d]
  rcases (a u).2 with a | a
  · have x : (e'.e j u : ℝ) ≤ (e.e j u * (e'.e j u / e.e j u) : ℕ) + e.e j u := by exact_mod_cast (Nat.lt_mul_div_succ _ (e.pos j u)).le
    have y : (e.e j u : ℝ) ≤ (c.τ j : ℝ)⁻¹ * e'.e j u := by rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 p)]; exact_mod_cast a
    rw [le_div_iff₀ (Nat.cast_pos.2 (e'.pos j u))]; linarith
  · rw [Nat.mul_div_cancel' a, div_self (Nat.cast_pos.2 (e'.pos j u)).ne']; simp
theorem up_ex {ι : ExponentialSizeIndexSets c.b} (h : ∀ᶠ j in c.UU, ∀ u, e'.e j u ≤ c.Q j ^ (2 * k) ∧ (e.e j u * c.τ j ≤ e'.e j u ∨ e.e j u ∣ e'.e j u)) {u} (f : Fam (ι := ι) e u) :
    ∃ u' : c.S.X ((ι.mul c.β).mul e'.ix), Cx.Up u u' := let ⟨r, q⟩ := ex_up (ι.mul c.β) h; ⟨_, f, r, q, rfl⟩
theorem widen_mem₂ {M : ExponentialSizeIndexSets c.b} {H} {y : c.S.X (M.mul e.ix)} (a : y ∈ c.BoundedElements₂ H _) : wid c.S e y ∈ c.BoundedElements₂ H _ :=
  (c.g.toGlobalLocalConeSystem.indexEmbedding_matrix_mem (ι := (c.Fx.mul (M.mul e.ix)).mul c.β) (κ := c.SideAuxiliaryType M e) (c.heightBound_admissible _) (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := c.S) (ι := (c.Fx.mul (M.mul e.ix)).mul c.β) (κ := c.SideAuxiliaryType M e) fun _ =>
    ⟨fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2), fun x => ((x.1.1.1, x.1.1.2, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩) _).2 (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) _
      ((c.g.toGlobalLocalConeSystem.indexEmbedding_matrix_mem (c.heightBound_admissible _) Ca.swap_matrix_quasiIsometry _).2 (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) y a)))
theorem thin_carrier_levelMap_of_disjoint {I} (d : c.DisjointNames I (Base (c := c))) (N : ℕ → ℕ) : c.Fr I (fun j ω α => letterCount₂ (c := c) N (Uz δ) j α ω) ∧
    ∃ C : ℝ, ∀ᶠ j in c.UU, JetTheory.H (fun ω α => letterCount₂ (c := c) N (Uz δ) j α ω) ≤ C * c.lg j := by
  refine ⟨d.mono fun j d => ⟨_, fun ω ω' a => funext fun α => ?_, d.symm⟩, card ((Uz δ).σ g δ) * (3 * c.lam : ℕ), c.ν_eq.mono fun j a => ?_⟩
  · have : c.LetterResidueMap j ((Uz δ).at _ α) ω = c.LetterResidueMap j ((Uz δ).at _ α) ω' := JetTheory.Vars.dependsOn_coord _ _ fun x b => a x (by
      rw [Finset.mem_singleton.1 b]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    simp only [letterCount₂, this]
  · have L : JetTheory.Loc fun ω α => c.LetterResidueMap j ((Uz δ).at _ α) ω := JetTheory.Loc.pi fun _ => ⟨_, JetTheory.Vars.dependsOn_coord _ _⟩
    have f : JetTheory.FunOf (fun ω α => letterCount₂ (c := c) N (Uz δ) j α ω) fun ω α => c.LetterResidueMap j ((Uz δ).at _ α) ω := fun _ _ e => funext fun α => by simp only [letterCount₂, congrFun e α]
    refine (JetTheory.H_mono L f).trans ((JetModuleSystems.U.Sh.H_card L).trans ?_)
    have := Real.log_le_log (Nat.cast_pos.2 (pow_pos c.std.1.pos _)) (Nat.cast_le.2 a.2.1)
    rw [Nat.cast_pow (c.Q j), Real.log_pow] at this
    rw [card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

def cp (l x : ℕ) : ℕ := l ^ Nat.clog l x
theorem le_ceilPow_and_ceilPow_le_mul (h : 1 < l) {x : ℕ} (p : 0 < x) : x ≤ cp l x ∧ cp l x ≤ l * x := by
  refine ⟨Nat.le_pow_clog h x, ?_⟩
  rcases Nat.lt_or_ge 1 x with a | a
  · have := Nat.pow_pred_clog_lt_self h a
    rw [cp, ← Nat.succ_pred_eq_of_pos (Nat.clog_pos h a), pow_succ']
    exact Nat.mul_le_mul_left _ this.le
  · rw [cp, Nat.clog_of_right_le_one a, pow_zero]; exact Nat.mul_pos (by omega) p
theorem pow_dvd_pow_of_pow_le (h : 1 < l) {a b : ℕ} (p : l ^ a ≤ l ^ b) : l ^ a ∣ l ^ b := pow_dvd_pow _ ((Nat.pow_le_pow_iff_right h).1 p)
theorem ex_N (h : ∀ᶠ j in c.UU, c.μ () j ∣ l ^ c.ν j ∧ c.μ () j ≤ c.Q j ^ (2 * c.lam) * c.τ j) : ∃ a : ℕ → ℕ, ∀ᶠ j in c.UU,
    (l ^ a j ∣ c.μ () j ∧ l ^ a j * c.τ j ≤ c.μ () j ∧ c.μ () j ≤ l ^ a j * c.τ j ^ 2) ∧ l ^ a j ≤ c.Q j ^ (2 * c.lam) ∧ c.Q j ^ (2 * c.lam) ≤ l ^ c.ν j := by
  have P := c.std.1
  refine ⟨fun j => Nat.log l (c.μ () j) - Nat.clog l (c.τ j), ?_⟩
  filter_upwards [h, c.num, (c.τ_Q 1).lt, c.τ_top.eventually_ge_atTop l, c.τ_pos] with j h b q t p
  have b := (b.2.2.2.2.2 ()).1
  obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow P).1 h.1
  have u : Nat.clog l (c.τ j) ≤ i := (Nat.clog_le_iff_le_pow P.one_lt).2 (e ▸ ((pow_one _).ge.trans q.le).trans
    ((Nat.le_self_pow (by have := c.lam_ge; omega) _).trans b))
  have w := le_ceilPow_and_ceilPow_le_mul P.one_lt p
  have z : c.μ () j = l ^ (Nat.log l (c.μ () j) - Nat.clog l (c.τ j)) * cp l (c.τ j) := by rw [e, Nat.log_pow P.one_lt, cp, ← pow_add, Nat.sub_add_cancel u]
  have y := (Nat.mul_le_mul_left _ w.1).trans z.ge
  exact ⟨⟨⟨_, z⟩, y, z.trans_le (Nat.mul_le_mul_left _ (w.2.trans (by rw [sq]; exact Nat.mul_le_mul_right _ t)))⟩,
    Nat.le_of_mul_le_mul_right (y.trans h.2) p, b.trans (Nat.le_of_dvd (pow_pos P.pos _) h.1)⟩
theorem num {p t D m s Z X C u M R R' : ℕ} (h : 1 < l) (hp : 0 < p) (tl : 2 * l ≤ t) (hs : 0 < s) (a : s * t ^ (X + 4) ≤ D) (b : t ^ 12 ≤ D) (d : D ^ 3 ≤ m)
    (z : p * m * t ^ (13 + C) ≤ Z) (eu : u = p * (D / t ^ 4)) (eM : M = p * D * t ^ 4) (eR : R = cp l (M * t ^ 2)) (eR' : R' = cp l (p * m * t ^ 12)) :
    (0 < u ∧ p * s * t ^ X ≤ u ∧ u * t ^ 4 ≤ p * D ∧ u * t ^ 8 ≤ M ∧ u * t ^ 4 ≤ p * m ∧ M * t ^ 8 ≤ p * m) ∧ (M * t ^ 2 ≤ R ∧ R ≤ u * t ^ 12 ∧ R ≤ R') ∧
      (p * m * t ^ 12 ≤ R' ∧ R' ≤ p * m * t ^ 14 ∧ R' * t ^ C ≤ Z) ∧ u ≤ M ∧ M ≤ R := by
  have t0 : 0 < t := by omega
  have tp := fun i => pow_pos t0 i
  have D0 : 0 < D := (tp _).trans_le b
  have Dm : D * D ≤ m := (sq D).ge.trans ((Nat.pow_le_pow_right D0 (by omega)).trans d)
  have m0 : 0 < m := (Nat.mul_pos D0 D0).trans_le Dm
  have w1 : s * t ^ X ≤ D / t ^ 4 := (Nat.le_div_iff_mul_le (tp _)).2 (by rwa [mul_assoc, ← pow_add])
  have w0 : 0 < D / t ^ 4 := (Nat.mul_pos hs (tp _)).trans_le w1
  have w2 : D / t ^ 4 * t ^ 4 ≤ D := Nat.div_mul_le_self _ _
  have w3 : D ≤ t ^ 4 * (2 * (D / t ^ 4)) := (Nat.lt_mul_div_succ D (tp 4)).le.trans (Nat.mul_le_mul_left _ (by omega))
  generalize D / t ^ 4 = w at *
  have r := le_ceilPow_and_ceilPow_le_mul h (x := M * t ^ 2) (by rw [eM]; positivity)
  have r' := le_ceilPow_and_ceilPow_le_mul h (x := p * m * t ^ 12) (by positivity)
  rw [← eR] at r; rw [← eR'] at r'
  have u4 : u * t ^ 4 ≤ p * D := by rw [eu, mul_assoc]; gcongr
  have u8 : u * t ^ 8 ≤ M := by rw [eM, show u * t ^ 8 = u * t ^ 4 * t ^ 4 by ring]; gcongr
  have M8 : M * t ^ 8 ≤ p * m := by
    rw [eM, show p * D * t ^ 4 * t ^ 8 = p * (D * t ^ 12) by ring]; exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ b).trans Dm)
  have lt : l ≤ t := by omega
  have R13 : R' ≤ p * m * t ^ 13 := r'.2.trans (by rw [show p * m * t ^ 13 = t * (p * m * t ^ 12) by ring]; gcongr)
  refine ⟨⟨by rw [eu]; positivity, by rw [eu, mul_assoc]; gcongr, u4, u8, u4.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_self D).trans Dm)), M8⟩, ⟨r.1, r.2.trans ?_, r.2.trans ?_⟩,
    ⟨r'.1, R13.trans (by gcongr <;> omega), (Nat.mul_le_mul_right _ R13).trans (by rwa [mul_assoc, ← pow_add])⟩,
    (Nat.le_mul_of_pos_right _ (tp _)).trans u8, (Nat.le_mul_of_pos_right _ (tp _)).trans r.1⟩
  · calc l * (M * t ^ 2) ≤ l * (p * (t ^ 4 * (2 * w)) * t ^ 4 * t ^ 2) := by rw [eM]; gcongr
      _ = 2 * l * (u * t ^ 10) := by rw [eu]; ring
      _ ≤ t ^ 2 * (u * t ^ 10) := Nat.mul_le_mul_right _ (tl.trans (Nat.le_self_pow two_ne_zero _))
      _ = _ := by ring
  · calc l * (M * t ^ 2) ≤ t ^ 6 * (M * t ^ 2) := Nat.mul_le_mul_right _ (lt.trans (Nat.le_self_pow (by omega) _))
      _ = M * t ^ 8 := by ring
      _ ≤ _ := M8.trans ((Nat.le_mul_of_pos_right _ (tp _)).trans r'.1)
theorem le' {i : ℕ} {f f' : ℕ → ℕ} (h : ∀ᶠ j in c.UU, f j * c.τ j ^ i ≤ f' j) : Le' (c := c) i (f ·) (f' ·) := h.mono fun _ h => by beta_reduce; exact_mod_cast h
theorem leQ {i r : ℕ} {f : ℕ → ℕ} (h : ∀ᶠ j in c.UU, f j * c.τ j ^ i ≤ c.Q j ^ r) : Le' (c := c) i (f ·) (c.Q · ^ r) := h.mono fun _ h => by beta_reduce; exact_mod_cast h
theorem τ_Q₀ (a i : ℕ) : ∀ᶠ j in c.UU, a * c.τ j ^ i ≤ c.Q₀ j := by
  simpa using (c.κτ_Q₀ i (r := 0) (by have := c.E_pos; omega)).le a
variable (hm : ∀ᶠ j in c.UU, c.Q₀ j ^ 3 ≤ m j ∧ m j ^ 5 ≤ c.Q j)
include hm
theorem m_Q (a i : ℕ) : ∀ᶠ j in c.UU, a * (m j * c.τ j ^ i) ≤ c.Q j ∧ c.Q₀ j * c.Q₀ j ≤ m j ∧ c.Q₀ j ≤ m j ∧ 0 < c.Q₀ j := by
  filter_upwards [hm, τ_Q₀ (c := c) a i, τ_Q₀ (c := c) 1 0] with j h b p
  have p : 0 < c.Q₀ j := p
  have q := (Nat.le_self_pow three_ne_zero _).trans h.1
  refine ⟨?_, (sq _).ge.trans ((Nat.pow_le_pow_right p (by omega)).trans h.1), q, p⟩
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (b.trans q)).trans ((sq _).ge.trans ((Nat.pow_le_pow_right (p.trans_le q) (by omega)).trans h.2))
theorem eventually_mul_tau_pow_le_pow {v} (I : c.WindowInRange v) (i : ℕ) : ∀ᶠ j in c.UU, qK v j * m j * c.τ j ^ i ≤ c.Q j ^ (2 * k) := by
  filter_upwards [m_Q hm (2 ^ (2 * k - 1)) i, I.eventually_windowPower_bounds₂ (2 * k - 1)] with j a b
  have := c.pos
  calc _ ≤ 2 ^ (2 * k - 1) * c.Q j ^ (2 * k - 1) * m j * c.τ j ^ i := by gcongr; exact b.2.1
    _ = c.Q j ^ (2 * k - 1) * (2 ^ (2 * k - 1) * (m j * c.τ j ^ i)) := by ring
    _ ≤ c.Q j ^ (2 * k - 1) * c.Q j := Nat.mul_le_mul_left _ a.1
    _ = _ := by rw [← pow_succ]; congr 1; omega
theorem eventually_side_bounds {a : BoxSides c.b c.V} {m₀} (s : Sid a m₀) (h : ∀ᶠ j in c.UU, c.Q₀ j ≤ m₀ j ∧ m₀ j ≤ m j) : ∀ᶠ j in c.UU,
    (∀ u, c.sc 1 j ≤ a.e j u ∧ a.e j u ≤ m₀ j ∧ a.e j u ≤ m j ∧ a.e j u * c.τ j ≤ c.Q j) ∧ ∀ i, c.Q₀ j ≤ a.e j (.inl i) := by
  filter_upwards [s, h, m_Q hm 1 1] with j s h q
  have b : c.sc 1 j ≤ m₀ j := (Nat.div_le_self _ _).trans h.1
  have d : ∀ u, c.sc 1 j ≤ a.e j u ∧ a.e j u ≤ m₀ j := fun u => by rw [s u]; cases u; exacts [⟨b, le_rfl⟩, ⟨le_rfl, b⟩]
  exact ⟨fun u => ⟨(d u).1, (d u).2, (d u).2.trans h.2, (Nat.mul_le_mul_right _ ((d u).2.trans h.2)).trans (by simpa using q.1)⟩, fun i => h.1.trans_eq (s (.inl i)).symm⟩
variable [Fact l.Prime]
theorem car {C} (Mp : Map (c := c) C) (hl : 2 * k * (8 * δ + 8) ≤ c.lam) {a : ℕ → ℕ} (ha : ∀ᶠ j in c.UU,
    c.μ () j ≤ l ^ a j * c.τ j ^ 2 ∧ l ^ a j ≤ c.Q j ^ (2 * c.lam) ∧ c.Q j ^ (2 * c.lam) ≤ l ^ c.ν j) {v} (I : c.WindowInRange v) :
    ∃ κ : ThinCarrierChartShear (c := c) (l ^ a ·) v, (∀ s : c.NodeClassWithJet, s.Thn v κ.x (qK v * c.Q₀) 0 ∧ s.Thn v κ.x (qK v * m) √(C * (δ + 1))) ∧
      ∀ a₀ m₀, Sid a₀ m₀ → (∀ᶠ j in c.UU, c.Q₀ j ≤ m₀ j ∧ m₀ j ≤ m j) → ∃ (a q : _) (x : c.S.X (c.SideAuxiliaryType (P v) a)), IsPowerMultipleOfSide v a a₀ q ∧ Cx.Up κ.x x := by
  have L := c.std.1.one_lt
  have q0 : ∀ j, 0 < qK v j := fun j => pow_pos (v j).p.2.pos _
  obtain ⟨u, eu⟩ : ∃ u : ℕ → ℕ, ∀ j, u j = qK v j * (c.Q₀ j / c.τ j ^ 4) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : ℕ → ℕ, ∀ j, M j = qK v j * c.Q₀ j * c.τ j ^ 4 := ⟨_, fun _ => rfl⟩
  obtain ⟨R, eR⟩ : ∃ R : ℕ → ℕ, ∀ j, R j = cp l (M j * c.τ j ^ 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨R', eR'⟩ : ∃ R : ℕ → ℕ, ∀ j, R j = cp l (qK v j * m j * c.τ j ^ 12) := ⟨_, fun _ => rfl⟩
  have h := fun X => ((((c.τ_top.eventually_ge_atTop (2 * l)).and ((c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0)).and
    (((c.sc_Q₀ (X + 4) (r := 0) (i := 2) (by omega) (by have := c.E_pos; omega)).lt.and (τ_Q₀ (c := c) 1 12)).and (hm.and (eventually_mul_tau_pow_le_pow hm I (13 + c.C))))).mono fun j b =>
      num L (q0 j) b.1.1 b.1.2 (by simpa using b.2.1.1.le) (by simpa using b.2.1.2) b.2.2.1.1 b.2.2.2 (eu j) (eM j) (eR j) (eR' j))
  have wt := fun X => le' (c := c) (f := c.wt (pw v 1)) (((h X).and I.wt).mono fun j b => b.2.1 ▸ b.1.1.2.1)
  have h := h 0
  have hQ : ∀ᶠ j in c.UU, R' j ≤ c.Q j ^ (2 * k) ∧ c.Q j ^ (2 * k) ≤ c.Q j ^ c.lam ∧ c.Q j ^ c.lam ≤ l ^ c.ν j ∧ R' j ^ (8 * δ + 8) ≤ c.Q j ^ c.lam := by
    filter_upwards [h, ha, c.τ_pos, c.Q_top.eventually_gt_atTop 0] with j b d p q
    have := (Nat.le_mul_of_pos_right _ (pow_pos p _)).trans b.2.2.1.2.2
    exact ⟨this, Nat.pow_le_pow_right q (by have := c.lam_ge; omega), (Nat.pow_le_pow_right q (by omega)).trans d.2.2,
      (Nat.pow_le_pow_left this _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right q hl)⟩
  have H := h.and hQ
  obtain ⟨e, se⟩ := Ca.mk_sd (c := c) (V := c.V) (fun j x => (Sum.elim (fun _ => u) 1 x : ℕ → ℕ) j) (H.mono fun j b x => by
    have := (b.1.2.2.2.1.trans b.1.2.2.2.2).trans (b.1.2.1.2.2.trans b.2.1)
    cases x; exacts [⟨b.1.1.1, this⟩, ⟨one_pos, b.1.1.1.trans_le this⟩])
  have T : Thin v e u := ⟨se, wt _, leQ (h.mono fun j b => (Nat.mul_le_mul_right _ ((b.2.2.2.1.trans b.2.2.2.2).trans b.2.1.2.2)).trans b.2.2.1.2.2)⟩
  have u8 := le' (c := c) (h.mono fun j b => b.1.2.2.2.1)
  obtain ⟨⟨x, hx⟩, t⟩ := Mp v e u M R R' (l ^ a ·) I ⟨T, wt _, u8, le' (h.mono fun j b => b.2.1.1),
    H.mono fun j b => by
      have := b.1.2.1.2.2.trans (b.2.1.trans (b.2.2.1.trans b.2.2.2.1))
      rw [eR] at this ⊢; exact pow_dvd_pow_of_pow_le L this,
    H.mono fun j b => by
      have := b.2.1.trans (b.2.2.1.trans b.2.2.2.1)
      rw [eR'] at this ⊢; exact pow_dvd_pow_of_pow_le L this,
    12, H.mono fun j b => ⟨b.1.2.1.2.1, b.1.2.1.2.2, b.2.1, b.2.2.2.2⟩⟩ (by
    filter_upwards [hQ, ha, c.ν_eq] with j b d f
    refine ⟨Nat.dvd_div_of_mul_dvd ?_, d.1⟩
    have p : 0 < R' j := by rw [eR']; exact pow_pos (by omega) _
    have : (R' j ^ (2 * (2 * δ)) * l ^ a j) ^ 2 ≤ (l ^ c.ν j) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul l (c.ν j), mul_comm (c.ν j)]
      refine (Nat.mul_le_mul ((Nat.pow_le_pow_right p (by omega)).trans b.2.2.2) (Nat.pow_le_pow_left d.2.1 2)).trans (le_trans (le_of_eq ?_) f.1)
      ring
    have := (Nat.pow_le_pow_iff_left two_ne_zero).1 this
    rw [eR', cp, ← pow_mul, ← pow_add] at this ⊢; exact pow_dvd_pow_of_pow_le L this)
  refine ⟨⟨e, u, M, x, 0, 0, T, u8, leQ (H.mono fun j b => by
    rw [pow_zero, mul_one]; exact (b.1.2.2.2.2.trans b.1.2.1.2.2).trans (b.2.1.trans b.2.2.1)), ha.mono fun j b => pow_dvd_pow_of_pow_le L (b.2.1.trans b.2.2), hx⟩, fun s =>
    ⟨(t x _ hx (le' (f' := qK v * c.Q₀) (h.mono fun j b => b.1.2.2.1)) s).1 (le' (.of_forall fun j => (eM j).ge)),
     (t x _ hx (le' (f' := qK v * m) (h.mono fun j b => b.1.2.2.2.2.1)) s).2 (le' (h.mono fun j b => b.1.2.2.2.2.2)) (le' (h.mono fun j b => b.2.2.1.1))
      (h.mono fun j b => b.2.2.1.2)⟩, fun a₀ m₀ s d => ?_⟩
  have s := eventually_side_bounds hm s d
  have z : ∀ᶠ j in c.UU, ∀ y, 0 < qK v j * a₀.e j y ∧ qK v j * a₀.e j y ≤ c.Q j ^ (2 * k) := (s.and (eventually_mul_tau_pow_le_pow hm I 0)).mono fun j b y =>
    ⟨Nat.mul_pos (q0 j) (a₀.pos j y), (Nat.mul_le_mul_left _ (b.1.1 y).2.2.1).trans (by simpa using b.2)⟩
  obtain ⟨a, sa⟩ := Ca.mk_sd (c := c) _ z
  obtain ⟨q, sq⟩ := Ca.mk_sd (c := c) (V := c.V) (fun j _ => qK v j) (z.mono fun j b y => ⟨q0 j, (Nat.le_mul_of_pos_right _ (a₀.pos j y)).trans (b y).2⟩)
  obtain ⟨x', U⟩ := up_ex (e' := a) (by
    filter_upwards [z, sa, se, h, s] with j z sa se b s y
    rw [sa, se]
    refine ⟨(z y).2, ?_⟩
    cases y
    · exact .inl (((Nat.mul_le_mul_left _ (Nat.le_self_pow four_ne_zero _)).trans b.1.2.2.1).trans (Nat.mul_le_mul_left _ (s.2 _)))
    · exact .inr (one_dvd _)) hx.1.1
  exact ⟨a, q, x', ((sa.and sq).and s).mono fun j b y => ⟨b.1.2 y, b.1.1 y, (b.2.1 y).1, (b.2.1 y).2.2.2⟩, U⟩
omit hm [Fact l.Prime]

theorem _root_.TranscendenceDegreeOne.E.thin_carrier_of_lift (Lf : NodeLiftStatement) : TieOverFieldFirstPart := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [Lf k A dg 𝒮 𝒮₁, names_shifts_exchanges k A dg 𝒮 𝒮₁, hullPoint_exists k A dg 𝒮 𝒮₁] with C₀ Lf nms hul _ n _ _ K _ l δ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e dg ok se sc C m y G Mp hl hm
  have E3 : 3 ≤ c.E := by
    obtain ⟨j, a, b⟩ := (ok.2.and (c.κ_top.eventually_gt_atTop 1)).exists
    have := (Nat.pow_le_pow_iff_right b).1 (((pow_mul _ _ _).le.trans (Nat.pow_le_pow_left a.1 8)).trans a.2)
    omega
  have mq := m_Q hm 1 5
  have Qk : ∀ j, c.Q j ≤ c.Q j ^ (2 * k) := fun j => Nat.le_self_pow (by have := c.pos; omega) _
  have d₀ : ∀ᶠ j in c.UU, c.Q₀ j ≤ c.Q₀ j ∧ c.Q₀ j ≤ m j := mq.mono fun j b => ⟨le_rfl, b.2.2.1⟩
  have d₁ : ∀ᶠ j in c.UU, c.Q₀ j ≤ m j ∧ m j ≤ m j := mq.mono fun j b => ⟨b.2.2.1, le_rfl⟩
  have mQ : ∀ᶠ j in c.UU, m j ≤ c.Q j := (m_Q hm 1 0).mono fun j b => by simpa using b.1
  have HQ : ∀ᶠ j in c.UU, (c.Q₀ ^ 2 * c.τ ^ 4) j * c.τ j ≤ c.Q j := mq.mono fun j b => le_trans (by
    rw [one_mul, show (c.Q₀ ^ 2 * c.τ ^ 4) j * c.τ j = c.Q₀ j * c.Q₀ j * c.τ j ^ 5 by simp only [Pi.mul_apply, Pi.pow_apply]; ring]
    exact Nat.mul_le_mul_right _ b.2.1) b.1
  have s₀ := eventually_side_bounds hm se d₀
  have gd : ∀ a : BoxSides c.b c.V, (∀ᶠ j in c.UU, ∀ i, c.Q₀ j ≤ a.e j (.inl i)) → c.cov.Good a := fun a h =>
    c.good a ((h.and (τ_Q₀ (c := c) 1 3)).mono fun j b i => le_trans (by simpa using b.2) (b.1 i))
  obtain ⟨e', se', y'⟩ : ∃ e', Sid e' m ∧ ∃ y', IsG (dw k false) N.G e' y' := by
    obtain ⟨e', se'⟩ := Ca.mk_sd (c := c) (V := c.V) (fun j x => (Sum.elim (fun _ => m) (fun _ => c.sc 1) x : ℕ → ℕ) j) (by
      filter_upwards [mq, mQ, (c.sc_top (i := 1) (by omega)).eventually_gt_atTop 0] with j b d p x
      cases x; exacts [⟨b.2.2.2.trans_le b.2.2.1, d.trans (Qk j)⟩, ⟨p, ((Nat.div_le_self _ _).trans b.2.2.1).trans (d.trans (Qk j))⟩])
    obtain ⟨h, -⟩ := parts_lemma85 k _ _ A _ c.toRc c.V dg E3
    have M := nms _ _ _ c.toRc e₁ e₂ e₃ e₄ _ h
    have s₁ := (eventually_side_bounds hm se' d₁).and mQ
    obtain ⟨r, q⟩ := ex_up (e := h.e) (e' := e') (one c.b) (by
      filter_upwards [s₁, h.e_eq, (c.sc_sc 1 (r := 0) (i := 2) (i' := 1) (by omega) (by omega)).lt] with j b d p u
      exact ⟨((b.1.1 u).2.1.trans b.2).trans (Qk j), .inl (le_trans (by simpa [d u] using p.le) (b.1.1 u).1)⟩)
    have gN : c.Gd N.G := by
      simpa using (M.gd N 0 ⟨.of_forall fun _ => ⟨∅, fun _ _ _ => rfl, by simp⟩, fun i => (c.Q_top.eventually_gt_atTop 0).mono fun j p _ _ => ⟨by simp, fun _ => by
        simpa using (zero_pow_le_one i).trans (one_le_pow₀ (by exact_mod_cast p))⟩⟩).1
    exact ⟨e', se', _, ((hul _ _ _ c.toRc e₁ e₂ e₃ e₄ _ h M).2.ex false _ _ (fun _ => le_rfl) gN).2 e' r q (s₁.mono fun j b u => (b.1.1 u).2.1.trans b.2)⟩
  have s₁ := eventually_side_bounds hm se' d₁
  have G' := gd e' (s₁.mono fun _ b => b.2)
  obtain ⟨a, ha⟩ := ex_N (sc.mono fun _ b => b.1)
  refine ⟨?_, (Lf _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅).2 e _ ?_, (l ^ a ·), e', ha.mono fun _ b => b.1, ha.mono fun _ b => pow_dvd_pow_of_pow_le c.std.1.one_lt (b.2.1.trans b.2.2), se', y',
    widen_mem₂ (boundedElements_mono 1 ?_ _ G.1), fun Y eY => eY ▸ thin_carrier_levelMap_of_disjoint ok.1 _, gd e (s₀.mono fun _ b => b.2), G', fun u hu => ?_, fun v I => ?_⟩
  · filter_upwards [HQ, c.τ_top.eventually_ge_atTop n, (c.sc_Q₀ 0 (r := 2) (i := 1) (by omega) (by omega)).lt] with j b d p
    refine ⟨le_rfl, (mul_comm _ _).trans_le (Nat.mul_le_mul_left _ d), Nat.mul_le_mul_right _ ?_, b⟩
    have := Nat.mul_le_mul_left (c.Q₀ j) (Nat.succ_le_of_lt p)
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.succ_eq_add_one] at this ⊢
    linarith
  · filter_upwards [HQ, s₀, c.τ_pos] with j b d p u
    exact ⟨(d.1 u).1, Nat.mul_le_mul_right _ ((d.1 u).2.1.trans (Nat.le_self_pow two_ne_zero _)), (Nat.le_div_iff_mul_le p).2 b⟩
  · filter_upwards [c.τ_pos] with j p
    rw [one_mul]
    exact ((Nat.div_le_self _ _).trans (Nat.le_self_pow two_ne_zero _)).trans (Nat.le_mul_of_pos_right _ (pow_pos p 4))
  · obtain ⟨u', U⟩ := up_ex (e' := e') (by
      filter_upwards [s₁, mQ, se, se', mq, τ_Q₀ (c := c) 1 1] with j b d f f' q t x
      refine ⟨((b.1 x).2.1.trans d).trans (Qk j), ?_⟩
      rw [f, f']
      cases x
      · exact .inl ((Nat.mul_le_mul_left _ (by simpa using t)).trans q.2.1)
      · exact .inr dvd_rfl) hu.1
    refine ⟨u', U, (U.low G' hu.2).1, fun m' h H z => boundedElements_mono 1 ?_ _ (U.low G' hu.2).2⟩
    filter_upwards [z, mq] with j z q
    rw [one_mul]
    exact (Nat.mul_le_mul_right _ (((sq _).le.trans q.2.1).trans (Nat.le_add_right _ _))).trans z.2.2.1
  · obtain ⟨κ, t, w⟩ := car hm Mp hl (ha.mono fun _ b => ⟨b.1.2.2, b.2⟩) I
    refine ⟨κ, t, fun a₀ i => ?_⟩
    rcases List.mem_pair.1 i with rfl | rfl
    exacts [w _ _ se d₀, w _ _ se' d₁]

end TranscendenceDegreeOne.E.Es
