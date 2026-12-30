import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.InnerRanks
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.CloseConditions

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology MeasureTheory FormsAsCovers.Hall.Angles.Regular

variable {r : ℕ} {s : Setting r} {𝒮 : Stock} {σ : Stability s.D} {H : s.D → ℝ} {K K' : ℝ}

theorem rk_rotate (σ : Stability s.D) (θ X) : (σ.rotate (-θ)).rk 0 X = σ.rk θ X := by
  rw [Stability.rk, show (σ.rotate (-θ)).meas X = _ from σ.meas_map (τ := σ.rotate (-θ)) (F := id) (a := -θ) (z := Complex.exp ((-θ : ℝ) * .I))
    (fun _ _ _ _ c => ⟨c.1, show σ.below _ _ from c.2.mono, show σ.above _ _ from c.3.mono⟩) (fun _ => rfl) X, Complex.nnnorm_exp_ofReal_mul_I, one_smul,
    integral_map (by fun_prop) (by fun_prop)]
  simp [Stability.rk, sub_eq_add_neg]

theorem IsLength.apply (h : IsLength H) (α : Action 𝒮 s) (V) {N : ℝ} (pos : 0 < N) : IsLength fun X => H (α.apply V X) / N :=
  ⟨fun _ => div_nonneg (h.nonneg _) pos.le, fun z => by rw [h.zero (α.isZero V z), zero_div], fun t => by grw [h.le (α.isExt V t), add_div],
    fun t => by simp only [← add_div, h.iso (α.shift V ..).some]; grw [h.ge (α.isExt V t)]⟩

theorem good_mono {z} (h : Good σ z K) (l : K ≤ K') : Good σ z K' :=
  { h with norm := h.norm.trans l, bound X := (h.bound X).trans (mul_le_mul_of_nonneg_right l (by simp)) }

theorem Sees.mono {e} (h : Sees σ e K H) (l : K ≤ K') : Sees σ e K' H := fun Y J =>
  (h Y J).trans (mul_le_mul_of_nonneg_right l (add_nonneg (Stability.mass_nonneg ..) (Stability.mass_nonneg ..)))

def Computes (σ : Stability s.D) (θ ε : ℝ) (f : s.D → ℝ) : Prop := ∀ X (J : Finset ℤ), ∑ j ∈ J, |f (X⟦j⟧) - σ.rk (θ + j * π) X| ≤ ε * σ.mass X

variable (r 𝒮) in
theorem exists_computes {θ ε K₀ : ℝ} (m : |θ| < π / 2) (pos : 0 < ε) (K0 : 0 < K₀) : ∀ᶠ δ in 𝓝 0, ∀ e : ℚ, |(e : ℝ)| ≤ δ →
    ∀ z : Bool → CentralCharge r, (∀ i, dist (z i) (charge r 1) < δ) → (∀ i, Admissible (z i)) → ∀ K > 0, ∀ ξ > 0, ∀ W ≥ 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ),
    ∀ (s : Setting r) (α : Action 𝒮 s) H σ ρ i, HasKoszul s → IsLength H → Good σ (z i) K → Sees σ e W H → Good ρ (ideal r) K₀ →
      (∀ τ w, ImChain ξ σ (z i) (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id δ) → Computes ρ θ ε fun X => H (α.apply V X) / N := by
  rw [← abs_neg] at m
  obtain ⟨β, β0, η, η0, sandwich⟩ := exists_sandwich _ (ideal_nondeg (r := r) m) K0 pos
  obtain ⟨γ, γ0, _, γ1⟩ : ∃ γ > 0, γ ≤ β / 2 ∧ γ ≤ 1 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  filter_upwards [exists_inner r 𝒮 m ⟨γ0, γ1⟩ η0, eventually_le_nhds γ0] with δ inner _ e l z near adm K Kp ξ ξ0 W W0
  obtain ⟨V, N, N0, inner⟩ := inner e l z near adm K Kp ξ ξ0 W W0
  refine ⟨V, N, N0, fun s α H σ ρ i koszul len good sees g turns X J => ?_⟩
  obtain ⟨τ, w, chain, inner⟩ := inner s α H σ i len good sees
  have t : (ρ.rotate (-θ)).Turns (τ.rotate (-θ)).toSlicing id δ := (Offset.turns (.refl _) (.refl _) (turns τ w chain)).mono (by simp)
  simpa only [rk_rotate, ρ.rk_shift, Stability.mass_rotate] using sandwich s _ _ koszul (good_rotate g _) (len.apply α V N0) (fun X b => inner X (t.between b).mono) X J

theorem exists_explicit {ι : Type*} {s : ι → Setting r} (α : ∀ i, Action 𝒮 (s i)) {H ν : ∀ i, (s i).D → ℝ} (koszul : ∀ i, HasKoszul (s i)) (len : ∀ i, IsLength (H i))
    (P : CentralCharge r → ∀ i, Stability (s i).D → Prop)
    (base : ∀ δ > 0, ∀ e > 0, ∀ e' > 0, ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∀ i, ∃ σ, Good σ z K ∧ Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧
      P z i σ ∧ ∀ X, σ.mass X ≤ K * ν i X ∧ ν i X ≤ K * σ.mass X) :
    ∃ (K C : ℝ) (τ : ∀ i, Stability (s i).D), (∀ i, Good (τ i) (ideal r) K) ∧ (∀ i X, (τ i).mass X ≤ C * ν i X ∧ ν i X ≤ C * (τ i).mass X) ∧
      (∀ i, ∃ σ z, ∃ K > 0, ∃ ξ > 0, P z i σ ∧ Good σ z K ∧ Admissible z ∧ ∀ ρ w, ImChain ξ σ z (4 * (r + 1)) ρ w → (τ i).Turns ρ.toSlicing id 1) ∧
      ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ), ∀ i, Computes (τ i) θ ε fun X => H i ((α i).apply V X) / N := by
  obtain ⟨K₀, K0, ref⟩ := exists_reference r
  have level (δ) (p : 0 < δ) (e) (a : 0 < e) (e') (b : 0 < e') : ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∃ ξ > 0, ∃ C, ∀ i, ∃ σ ρ, Good σ z K ∧
      Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧ Good ρ (ideal r) K₀ ∧ (∀ τ w, ImChain ξ σ z (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id δ) ∧
        P z i σ ∧ ∀ X, ρ.mass X ≤ C * ν i X ∧ ν i X ≤ C * ρ.mass X := by
    obtain ⟨δ', p', ref⟩ := ref δ p
    obtain ⟨z, near, adm, K, Kp, W, W0, base⟩ := base _ (lt_min p p') e a e' b
    obtain ⟨ξ, ξ0, C, ref⟩ := ref z (lt_min_iff.1 near).2 K Kp
    refine ⟨z, (lt_min_iff.1 near).1, adm, K, Kp, W, W0, ξ, ξ0, |C| * K, fun i => ?_⟩
    obtain ⟨σ, g, u, v, extra, m⟩ := base i
    obtain ⟨ρ, g', c, t⟩ := ref _ σ g
    refine ⟨σ, ρ, g, u, v, g', t, extra, fun X => ?_⟩
    have := σ.mass_nonneg X; have := ρ.mass_nonneg X
    exact ⟨((c.1 X).trans (mul_le_mul (le_abs_self C) (m X).1 ‹_› (abs_nonneg C))).trans (by linarith),
      (m X).2.trans ((mul_le_mul_of_nonneg_left ((c.2 X).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ‹_›)) Kp.le).trans (by linarith))⟩
  have quarter : {θ : ℝ | |θ| = π / 4}.Finite := (toFinite {π / 4, -(π / 4)}).subset fun _ => eq_or_eq_neg_of_abs_eq
  obtain ⟨δ₀, δ0, small, coarse⟩ := ((eventually_le_nhds one_pos).and <|
    quarter.eventually_all.2 fun θ (e : _ = _) => exists_computes r 𝒮 (θ := θ) (ε := 1 / 100) (by angles) (by simp) K0).exists_gt
  obtain ⟨e₀, e0, l₀⟩ := exists_pos_rat_lt δ0
  obtain ⟨z₀, near₀, adm₀, K, Kp, W₀, W0, ξ₀, ξ0, C, h⟩ := level δ₀ δ0 e₀ e0 e₀ e0
  choose σ₀ τ g₀ sees₀ _ good turns₀ extra mass using h
  refine ⟨K₀, C, τ, good, mass, fun i => ⟨_, _, _, Kp, _, ξ0, extra i, g₀ i, adm₀, fun _ _ c => (turns₀ i _ _ c).mono small⟩, fun θ m ε pos => ?_⟩
  obtain ⟨δ, δ1, le, fine⟩ := ((eventually_le_nhds δ0).and (exists_computes r 𝒮 m pos K0)).exists_gt
  obtain ⟨e, e1, l⟩ := exists_pos_rat_lt δ1
  obtain ⟨z, near, adm, K', K1, W, W1, ξ, ξ1, _, h⟩ := level δ δ1 e₀ e0 e e1
  obtain ⟨V, N, N0, fine⟩ := fine e ((abs_of_pos (mod_cast e1)).trans_le l.le) (fun _ => z) (fun _ => near) (fun _ => adm) K' K1 ξ ξ1 W W1
  refine ⟨V, N, N0, fun i => ?_⟩
  obtain ⟨σ, ρ, g, sees, sees', g', turns, -⟩ := h i
  suffices Alike (τ i) ρ from this.eq (funext fun X => ((good i).Z X).trans (g'.Z X).symm) ▸ fine _ (α i) _ σ ρ true (koszul i) (len i) g sees' g' turns
  intro θ m X J
  obtain ⟨V, N, -, h⟩ := coarse θ m e₀ ((abs_of_pos (mod_cast e0)).trans_le l₀.le) (Bool.rec z₀ z) (Bool.rec near₀ (near.trans_le le)) (Bool.rec adm₀ adm)
    (max K K') (by positivity) (min ξ₀ ξ) (by positivity) (max W₀ W) (by positivity)
  have a := h _ (α i) _ _ _ false (koszul i) (len i) (good_mono (g₀ i) (by simp)) ((sees₀ i).mono (by simp)) (good i) (fun _ _ c => turns₀ i _ _ (c.mono (by simp))) X J
  have b := h _ (α i) _ _ _ true (koszul i) (len i) (good_mono g (by simp)) (sees.mono (by simp)) g' (fun _ _ c => (turns _ _ (c.mono (by simp))).mono le) X J
  refine (Finset.sum_le_sum fun j _ => dist_triangle_left ((τ i).rk _ X) (ρ.rk _ X) (H i ((α i).apply V (X⟦j⟧)) / N)).trans ?_
  simp only [Finset.sum_add_distrib, Real.dist_eq]; linarith only [a, b]

end FormsAsCovers.Hall.Angles.Ordinary
