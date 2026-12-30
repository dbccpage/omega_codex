import Gln.GaussianModel.AllRanks.Ball.DirichletEnergy
import Gln.GaussianModel.AllRanks.Ball.Profile

noncomputable section
namespace Grand.Ball
open Filter Topology Set MeasureTheory CompactlySupportedFunctions

variable {X : Type*} [Space X] {σ τ τ' : Meas X} {φ ψ : CompactlySupportedFunctions (Space.n X)}

def P : Meas X →ₗ[ℝ] CompactlySupportedFunctions (Space.n X) →ₗ[ℝ] C(X, ℝ) := .mk₂ ℝ (fun σ φ => pot (avg φ ⊚ σ)) (by simp [mul_plus])
  (fun _ _ φ => by simp [mul_swap (avg φ), scalar_mul]) (by simp [plus_mul]) (by simp [scalar_mul])

theorem P_def (σ : Meas X) (φ) : P σ φ = pot (avg φ ⊚ σ) := rfl

variable (X) in
def Linked : Submodule ℝ (Meas X) where
  carrier := {σ | ∀ φ, avg φ ⊚ σ ∈ Ran X}
  zero_mem' := by simp
  add_mem' a b φ := by rw [mul_plus]; exact add_mem (a φ) (b φ)
  smul_mem' c σ a φ := by rw [mul_swap, scalar_mul, mul_swap]; exact Submodule.smul_mem _ c (a φ)

theorem P_cv_eq_conv (k : σ ∈ Linked X) (ψ φ) : P σ (cv ψ φ) = conv (rev (avg ψ)) (P σ φ) := by rw [P_def, avg_compactConvolution, mul_mul]; exact (potential_mul_eq_conv_rev _ (k φ)).2

theorem P_tr (k : σ ∈ Linked X) (u φ) : P σ (tr u φ) = T (tor (-u)) (P σ φ) := by
  rw [P_def, avg_tr, mul_mul, (potential_mul_eq_conv_rev _ (k φ)).2]; simp [P_def, tor_neg]

theorem P_push (k : σ ∈ Linked X) (c φ) : avg φ ⊚ push c σ ∈ Ran X ∧ P (push c σ) φ = dil c⁻¹ (P σ (sc c φ)) := by
  simpa [P_def, avg_sc, push_mul, push_push] using potential_push_eq_dil c (k (sc c φ))

theorem nonneg_of_avg {h : C(X, ℝ)} (l : ∀ φ, Nonneg φ → 0 ≤ avg φ h) : 0 ≤ h 0 := le_of_forall_gt_imp_ge_of_dense fun t lt => by
  obtain ⟨φ, p, -, o, s⟩ := exists_small (((h.continuous.comp continuous_tor).tendsto' 0 (h 0) (by simp)).eventually_le_const lt)
  refine (l φ p).trans ((integral_mono (integrable_mul φ (by fun_prop)) (φ.integrable.mul_const t) fun u => ?_).trans_eq (by simp [integral_mul_const, o]))
  by_cases z : φ u = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_left (s u z) (p u)

theorem eq_zero_of_P (k : σ ∈ Linked X) (z : ∀ φ, P σ φ = 0) : σ = 0 := by
  have this (h) : 0 ≤ σ h := by
    rw [← conv_zero]; refine nonneg_of_avg fun φ _ => ?_
    rw [← mul_apply, ← laplacian_potential (k φ), ← P_def, z]; simp
  ext h; exact le_antisymm (by simpa using this (-h)) (this h)

structure Good (σ : Meas X) : Prop where
  linked : σ ∈ Linked X
  nonneg {φ : CompactlySupportedFunctions (Space.n X)} : φ.Nonneg → ∀ x, 0 ≤ P σ φ x
  even : rev σ = σ
  pos {h : C(X, ℝ)} : h ∈ D X → 0 ≤ Δ h (conv σ h)

def root (n : ℕ) : CompactlySupportedFunctions n := (exists_small univ_mem).choose
theorem root_nonneg (n) : (root n).Nonneg := (exists_small univ_mem).choose_spec.1
theorem root_ne (n) : root n 0 ≠ 0 := (exists_small univ_mem).choose_spec.2.1

def gauge (n : ℕ) : CompactlySupportedFunctions n := cor (root n) (root n)
theorem gauge_nonneg (n) : (gauge n).Nonneg := (root_nonneg n).cor (root_nonneg n)
theorem gauge_pos (n) : 0 < gauge n 0 := cor_pos (root_nonneg n) (root_ne n)

def len : Meas X →ₗ[ℝ] ℝ := ⟨⟨fun σ => P σ (gauge _) 0, by simp⟩, by simp⟩
theorem len_def (σ : Meas X) : len σ = P σ (gauge _) 0 := rfl

namespace Good

theorem zero : Good (0 : Meas X) := ⟨zero_mem _, by simp, by simp, by simp⟩

theorem add (a : Good σ) (b : Good τ) : Good (σ + τ) := ⟨add_mem a.linked b.linked, fun p x => by simpa using add_nonneg (a.nonneg p x) (b.nonneg p x),
  by rw [map_add, a.even, b.even], fun d => by simpa using add_nonneg (a.pos d) (b.pos d)⟩

variable (g : Good σ)
include g

theorem mono (l : ∀ u, ψ u ≤ φ u) (x) : P σ ψ x ≤ P σ φ x := by simpa using g.nonneg (φ := φ - ψ) (fun u => sub_nonneg.2 (l u)) x

theorem norm_le (l : ∀ u, |ψ u| ≤ φ u) : ‖P σ ψ‖ ≤ ‖P σ φ‖ := Ball.norm_le fun x => le_trans (abs_le'.2 ⟨g.mono (fun u => (abs_le'.1 (l u)).1) x,
  by simpa using g.mono (ψ := -ψ) (fun u => (abs_le'.1 (l u)).2) x⟩) (le_of_abs_le (abs_le_norm _ x))

theorem len_nonneg : 0 ≤ len σ := g.nonneg (gauge_nonneg _) 0

theorem posDef (r : τ ⊚ rev τ ⊚ σ ∈ Ran X) : 0 ≤ pot (τ ⊚ rev τ ⊚ σ) 0 := le_of_forall_pos_le_add fun ε e => by
  have ev : rev (τ ⊚ rev τ ⊚ σ) = τ ⊚ rev τ ⊚ σ := by rw [push_mul, push_mul, rev_rev, g.even, mul_swap τ]
  have key {p} (d : p ∈ D X) : 0 ≤ rev (Δ p) (conv (Δ p) (pot (τ ⊚ rev τ ⊚ σ))) := by
    rw [conv_swap, ← (potential_mul_eq_conv_rev _ r).2, mul_swap, (potential_mul_eq_conv_rev _ ⟨p, d, rfl⟩).2, ev, potential_laplacian d]
    simpa [Δ_apply_one d, conv_mul, Δ_conv _ d, conv_comm σ] using g.pos (conv_mem (rev τ) d)
  have z := potential_far r
  have s := (potential_push_eq_dil (-1) r).2.symm
  rw [ev, inv_neg, inv_one] at s
  generalize pot (τ ⊚ rev τ ⊚ σ) = F at key z s
  obtain ⟨C, u⟩ := exists_unit X
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt e (C + 1)
  obtain ⟨p, d, b, u, -⟩ := u F F δ pos
  have k := (le_of_abs_le (abs_apply_le (rev (Δ p)) u)).trans (mul_le_mul_of_nonneg_right ((norm_push_le ..).trans b) pos.le)
  have k' := le_of_abs_le ((abs_le_norm _ 0).trans u)
  have := key d
  simp [z, s] at k k' this; linarith

theorem cauchy (a : τ ⊚ σ ∈ Ran X) (b : τ' ⊚ σ ∈ Ran X) (x) : pot (τ ⊚ rev τ' ⊚ σ) x ^ 2 ≤ pot (τ ⊚ rev τ ⊚ σ) 0 * pot (τ' ⊚ rev τ' ⊚ σ) 0 := by
  have mem {τ} (ρ) (a : τ ⊚ σ ∈ Ran X) : τ ⊚ ρ ⊚ σ ∈ Ran X := by rw [mul_swap τ, mul_mul]; exact (potential_mul_eq_conv_rev ρ a).1
  have key {τ} (a : τ ⊚ σ ∈ Ran X) : pot (τ ⊚ rev τ' ⊚ σ) 0 ^ 2 ≤ pot (τ ⊚ rev τ ⊚ σ) 0 * pot (τ' ⊚ rev τ' ⊚ σ) 0 := by
    have s := congr($((potential_push_eq_dil (-1) (mem (rev τ') a)).2) 0)
    rw [push_mul, push_mul, rev_rev, g.even, mul_swap _ τ', dil_apply, smul_zero] at s
    have := discrim_le_zero (a := pot (τ ⊚ rev τ ⊚ σ) 0) (b := 2 * pot (τ ⊚ rev τ' ⊚ σ) 0) (c := pot (τ' ⊚ rev τ' ⊚ σ) 0) fun t =>
      (g.posDef (τ := t • τ + τ') (mem _ (add_mem (Submodule.smul_mem _ t a) b))).trans_eq (by
        have (ρ ρ' : Meas X) : ρ ⊚ (t • ρ') = t • (ρ ⊚ ρ') := by rw [mul_swap, scalar_mul, mul_swap]
        simp only [map_add, map_smul, mul_plus, plus_mul, scalar_mul, this, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, s]; ring)
    unfold discrim at this; linarith
  refine pt_induction x (isClosed_le (by fun_prop) continuous_const) fun c => ?_
  have := key (τ := dirac (-pt c) ⊚ τ) (mul_mul _ τ σ ▸ (potential_mul_eq_conv_rev _ a).1)
  rw [show dirac (-pt c) ⊚ τ ⊚ rev τ' ⊚ σ = dirac (-pt c) ⊚ (τ ⊚ rev τ' ⊚ σ) by ac_rfl, (potential_mul_eq_conv_rev _ (mem _ a)).2,
    show dirac (-pt c) ⊚ τ ⊚ rev (dirac (-pt c) ⊚ τ) = τ ⊚ rev τ ⊚ (rev (dirac (-pt c)) ⊚ dirac (-pt c)) by rw [push_mul]; ac_rfl] at this
  simpa using this

theorem norm_cor (φ) : ‖P σ (cor φ φ)‖ ≤ P σ (cor φ φ) 0 := Ball.norm_le fun x => by
  have := g.linked (cor φ φ)
  rw [P_def]; rw [avg_cor] at this ⊢
  exact abs_le_of_sq_le_sq ((g.cauchy (g.linked φ) (g.linked φ) x).trans_eq (sq _).symm) (g.posDef this)

end Good

theorem exists_norm_P_le (p : ψ.Nonneg) (z : ψ 0 ≠ 0) (φ) : ∃ C > 0, ∀ σ : Meas X, Good σ → ‖P σ φ‖ ≤ C * P σ (cor ψ ψ) 0 := by
  obtain ⟨Φ, -, l⟩ := exists_dominate (p.cor p) (cor_pos p z).ne' φ
  refine ⟨‖rev (avg Φ)‖ + 1, by positivity, fun σ g => (g.norm_le l).trans ?_⟩
  rw [P_cv_eq_conv g.linked]
  exact (norm_conv_le ..).trans (mul_le_mul (by linarith) (g.norm_cor ψ) (norm_nonneg _) (by positivity))

theorem exists_le_len (φ) : ∃ C > 0, ∀ σ : Meas X, Good σ → ‖P σ φ‖ ≤ C * len σ := exists_norm_P_le (root_nonneg _) (root_ne _) φ

theorem exists_len_le (p : φ.Nonneg) (z : φ 0 ≠ 0) : ∃ c > 0, ∀ᶠ u in 𝓝 0, ∀ σ : Meas X, Good σ → c * len σ ≤ P σ φ (tor u) := by
  have pos := (p 0).lt_of_ne' z
  obtain ⟨U, m, k⟩ := exists_nhds_zero_half ((φ.continuous.tendsto 0).eventually_const_le (half_lt_self pos))
  obtain ⟨ψ, q, z, s⟩ := exists_small_cor m
  obtain ⟨C, c, l⟩ := exists_norm_P_le q z (gauge _)
  obtain ⟨M, hM, b⟩ := exists_bound (cor ψ ψ)
  refine ⟨φ 0 / 2 / M / C, by positivity, eventually_of_mem m fun u i σ g => ?_⟩
  have := g.mono (ψ := (φ 0 / 2 / M) • cor ψ ψ) (φ := tr (-u) φ) (fun v => by
    by_cases e : cor ψ ψ v = 0
    · simpa [e] using p _
    · exact (mul_le_mul_of_nonneg_left (le_of_abs_le (b v)) (by positivity)).trans (by simpa [hM.ne'] using k v (s v e) u i)) 0
  refine (mul_le_mul_of_nonneg_left (le_of_abs_le ((abs_le_norm _ 0).trans (l σ g))) (by positivity)).trans ?_
  simpa [P_tr g.linked, ← mul_assoc, c.ne'] using this

theorem Good.eq_zero (g : Good σ) (l : len σ ≤ 0) : σ = 0 := eq_zero_of_P g.linked fun φ =>
  let ⟨_, c, k⟩ := exists_le_len φ; norm_le_zero_iff.1 ((k σ g).trans (mul_nonpos_of_nonneg_of_nonpos c.le l))

variable {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → Meas X} {r : ℝ}

theorem linked_limit (k : ∀ᶠ i in l, S i ∈ Linked X) (c : ∀ᶠ p in l ×ˢ l, Good (S p.1 - S p.2) ∨ Good (S p.2 - S p.1)) (w : Weakly S l σ)
    (t : Tendsto (fun i => len (S i)) l (𝓝 r)) : σ ∈ Linked X ∧ len σ = r ∧ ((∀ᶠ i in l, Good (S i)) → Good σ) := by
  have key (φ) : avg φ ⊚ σ ∈ Ran X ∧ Tendsto (fun i => P (S i) φ) l (𝓝 (P σ φ)) := by
    obtain ⟨C, pos, b⟩ := exists_le_len φ
    have le {i j} (g : Good (S i - S j)) : ‖P (S i) φ - P (S j) φ‖ ≤ C * |len (S i) - r| + C * |len (S j) - r| := by
      rw [← mul_add, ← LinearMap.sub_apply, ← map_sub]; refine (b _ g).trans ?_
      gcongr; rw [map_sub]; grind
    refine tendsto_potential_of_cauchy (k.mono fun _ k => k φ) (fun h => by simpa only [mul_swap (avg φ), mul_apply] using w (conv (avg φ) h))
      (b := fun i => C * |len (S i) - r|) (by simpa using (t.sub_const r).abs.const_mul C) (c.mono fun p o => ?_)
    rw [map_sub]
    exact o.elim le fun g => by rw [norm_sub_rev, add_comm]; exact le g
  have tend (φ x) := ((dirac x).continuous.tendsto _).comp (key φ).2
  refine ⟨fun φ => (key φ).1, tendsto_nhds_unique (tend _ 0) t, fun g => ⟨fun φ => (key φ).1, fun p x => ge_of_tendsto (tend _ x) (g.mono fun _ g => g.nonneg p x),
    ContinuousLinearMap.ext fun h => tendsto_nhds_unique ((w (dil (-1) h)).congr' (g.mono fun _ g => DFunLike.congr_fun g.even h)) (w h), fun d => ?_⟩⟩
  rw [conv_swap]
  exact ge_of_tendsto (w _) (g.mono fun _ g => (g.pos d).trans_eq (conv_swap ..))

end Grand.Ball
