import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.Main

noncomputable section
namespace FormsAsCovers.Hall.Angles.Ordinary

section
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology MeasureTheory FormsAsCovers.Hall.Angles.Regular

def idealBound (r : ℕ) : ℝ := max (exists_reference r).choose ‖ideal r‖

variable {r : ℕ} {𝒮 : Stock}

private theorem exists_explicit' {ι : Type*} {s : ι → Setting r} (α : ∀ i, Action 𝒮 (s i)) {H ν : ∀ i, (s i).D → ℝ} (koszul : ∀ i, HasKoszul (s i)) (len : ∀ i, IsLength (H i))
    (P : CentralCharge r → ∀ i, Stability (s i).D → Prop)
    (base : ∀ δ > 0, ∀ e > 0, ∀ e' > 0, ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∀ i, ∃ σ, Good σ z K ∧ Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧
      P z i σ ∧ ∀ X, σ.mass X ≤ K * ν i X ∧ ν i X ≤ K * σ.mass X) :
    ∃ (C : ℝ) (τ : ∀ i, Stability (s i).D), (∀ i, Good (τ i) (ideal r) (idealBound r)) ∧ (∀ i X, (τ i).mass X ≤ C * ν i X ∧ ν i X ≤ C * (τ i).mass X) ∧
      (∀ i, ∃ σ z, ∃ K > 0, ∃ ξ > 0, P z i σ ∧ Good σ z K ∧ Admissible z ∧ ∀ ρ w, ImChain ξ σ z (4 * (r + 1)) ρ w → (τ i).Turns ρ.toSlicing id 1) ∧
      ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ), ∀ i, Computes (τ i) θ ε fun X => H i ((α i).apply V X) / N := by
  obtain ⟨K0, ref⟩ := (exists_reference r).choose_spec
  have big : (exists_reference r).choose ≤ idealBound r := le_max_left ..
  generalize (exists_reference r).choose = K₀ at K0 ref big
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
  refine ⟨C, τ, fun i => good_mono (good i) big, mass, fun i => ⟨_, _, _, Kp, _, ξ0, extra i, g₀ i, adm₀, fun _ _ c => (turns₀ i _ _ c).mono small⟩, fun θ m ε pos => ?_⟩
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

end

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Regular FormsAsCovers.GenericFibreTheory.Rational

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

theorem uniform_ranks [NeZero r] (l : Levels 𝔸) : ∃ (C : ℝ) (τ : ∀ c : Coeffs, Stability (l.divisible.setting c.R one_pos).D),
    (∀ c, Regular.Good (τ c) (ideal r) (idealBound r)) ∧ (∀ c (X : 𝔸.Mod c.R), (τ c).mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * (τ c).mass X) ∧
    (∀ c (X : 𝔸.Mod c.R), (∀ᶠ a in .atTop, ∀ j ≠ 0, X.obj.hl (l.deg a) j = 0) → HighTwistAnglesNear (τ c) (-(2 * (r + 1) * π)) 1 X) ∧
    ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ V : Construction (centralSectionMatrices l.divisible), ∃ N > (0 : ℝ), ∀ c, Computes (τ c) θ ε fun X => h₀ ((action l.divisible c.R).apply V X) / N := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r l.g
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  ·
    have z (c : Coeffs) (X : 𝔸.Mod c.R) : IsZero X := FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))
    have m (c : Coeffs) (σ : Stability (𝔸.Mod c.R)) (X) := σ.mass_zero (z c X)
    obtain ⟨K, -, good⟩ := good_standard s (by simp [s]) one_pos
    choose τ g using fun c : Coeffs => (⟨_, good l.divisible (std s v.le_succ 𝔸 l.regular c.R).choose_spec⟩ :
      ∃ τ : Stability (l.divisible.setting c.R one_pos).D, Regular.Good τ (scaled s ((1 : ℚ) : ℝ)⁻¹) K)
    have χ (c : Coeffs) (X) := (l.divisible.setting c.R one_pos).additive.zero (z c X)
    exact ⟨0, τ, fun c => ⟨fun X => by rw [χ, map_zero]; exact (τ c).additive.zero (z c X), (g c).complete, le_max_right .., fun X => by rw [χ, m]; simp, (g c).rough⟩,
      fun c X => by simpa [m] using (std s v.le_succ 𝔸 l.regular c.R).choose_spec.norm_le X, 
      fun c _ _ => .of_forall fun _ => ⟨.zero (z c _), .zero (z c _)⟩, fun _ _ _ _ => ⟨⟨[], by simp⟩, 1, one_pos, fun c X J => by
        have k (θ) : (τ c).rk θ X = 0 := (((τ c).rk_le_mass ..).trans (m ..).le).antisymm (Stability.rk_nonneg ..)
        simp [m, k, (isLength_h₀ l.divisible).zero (z c _)]⟩⟩
  obtain ⟨C, τ, good, mass, base, main⟩ := exists_explicit' (fun c : Coeffs => action l.divisible c.R) (H := fun _ => h₀) (ν := fun c (X : 𝔸.Mod c.R) => ‖X‖) (fun _ => hasKoszul _ _)
    (fun _ => isLength_h₀ _) (fun z _ => l.Centred z) fun δ pos e p e' p' => by
    obtain ⟨z, near, adm, K, K0, W, W0, h⟩ := l.exists_base s (by simp [s]) moment (fun 𝔸' => std s v.le_succ 𝔸') pos {e, e'} (by simp [p, p'])
    exact ⟨z, near, adm, K, K0, W, W0, fun c => (h c.R).imp fun _ ⟨a, b, m⟩ => ⟨a, b e (by simp), b e' (by simp), m⟩⟩
  refine ⟨C, τ, good, mass, fun c X h => ?_, main⟩
  obtain ⟨σ, z, _, K0, _, pos, ⟨p, narrow⟩, g, adm, turns⟩ := base c
  exact HighTwistAnglesNear.ideal (σ := σ) ((narrow X h).mono fun _ b => b.mono) g K0 adm (fun v d => by simp [p v d]) (good c) pos turns

end FormsAsCovers.Hall.Angles.Ordinary
