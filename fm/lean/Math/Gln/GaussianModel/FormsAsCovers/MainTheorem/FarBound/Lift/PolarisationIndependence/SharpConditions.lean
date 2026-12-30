import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.PolarisationIndependence.InvertedSection

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift.Same
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing Real Transport Transport.Frame

section
open FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Ordinary FormsAsCovers.Hall.Angles.Regular RamanujanBound.Axes.Large

open Set in
theorem exists_common {r : ℕ} {ι : Type*} {s : ι → Setting r} {𝒮 : ι → Stock} (α : ∀ i, Ordinary.Action (𝒮 i) (s i)) {H ν : ∀ i, (s i).D → ℝ} (koszul : ∀ i, HasKoszul (s i))
    (len : ∀ i, IsLength (H i)) (P : CentralCharge r → ℝ → ∀ i, Stability (s i).D → Prop)
    (base : ∀ δ > 0, ∀ e > 0, ∀ e' > 0, ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∀ i, ∃ σ, Good σ z K ∧ Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧
      P z K i σ ∧ ∀ X, σ.mass X ≤ K * ν i X ∧ ν i X ≤ K * σ.mass X) :
    ∃ (C : ℝ) (τ : ∀ i, Stability (s i).D), (∀ i, Good (τ i) (ideal r) (idealBound r)) ∧ (∀ i X, (τ i).mass X ≤ C * ν i X ∧ ν i X ≤ C * (τ i).mass X) ∧
      (∃ z, ∃ K > 0, ∃ ξ > 0, Admissible z ∧ ∀ i, ∃ σ, P z K i σ ∧ Good σ z K ∧ ∀ ρ w, ImChain ξ σ z (4 * (r + 1)) ρ w → (τ i).Turns ρ.toSlicing id 1) ∧
      ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∀ ζ > 0, ∀ 𝒯, ∃ V : Ordinary.Short.Brief 𝒯 ζ (4 * (r + 1)), ∃ N > (0 : ℝ), ∀ i (β : Ordinary.Action 𝒯 (s i)),
        Computes (τ i) θ ε fun X => H i (β.apply V X) / N := by
  obtain ⟨K0, ref⟩ := (exists_reference r).choose_spec
  have big : (exists_reference r).choose ≤ idealBound r := le_max_left ..
  generalize (exists_reference r).choose = K₀ at K0 ref big
  have level (δ) (p : 0 < δ) (e) (a : 0 < e) (e') (b : 0 < e') : ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∃ ξ > 0, ∃ C, ∀ i, ∃ σ ρ, Good σ z K ∧
      Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧ Good ρ (ideal r) K₀ ∧ (∀ τ w, ImChain ξ σ z (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id δ) ∧
        P z K i σ ∧ ∀ X, ρ.mass X ≤ C * ν i X ∧ ν i X ≤ C * ρ.mass X := by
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
    quarter.eventually_all.2 fun θ (e : _ = _) => Ordinary.Short.exists_computes r (θ := θ) (ε := 1 / 100) (by angles) (by simp) K0).exists_gt
  obtain ⟨e₀, e0, l₀⟩ := exists_pos_rat_lt δ0
  obtain ⟨z₀, near₀, adm₀, K, Kp, W₀, W0, ξ₀, ξ0, C, h⟩ := level δ₀ δ0 e₀ e0 e₀ e0
  choose σ₀ τ g₀ sees₀ _ good turns₀ extra mass using h
  refine ⟨C, τ, fun i => good_mono (good i) big, mass, ⟨_, _, Kp, _, ξ0, adm₀, fun i => ⟨_, extra i, g₀ i, fun _ _ c => (turns₀ i _ _ c).mono small⟩⟩, fun θ m ε pos ζ ζ0 𝒯 => ?_⟩
  obtain ⟨δ, δ1, le, fine⟩ := ((eventually_le_nhds δ0).and (Ordinary.Short.exists_computes r m pos K0)).exists_gt
  obtain ⟨e, e1, l⟩ := exists_pos_rat_lt δ1
  obtain ⟨z, near, adm, K', K1, W, W1, ξ, ξ1, _, h⟩ := level δ δ1 e₀ e0 e e1
  obtain ⟨V, N, N0, fine⟩ := fine 𝒯 e ((abs_of_pos (mod_cast e1)).trans_le l.le) (fun _ => z) (fun _ => near) (fun _ => adm) K' K1 _ (lt_min ξ1 ζ0) W W1
  refine ⟨⟨V, V.2.1, fun x m => (V.2.2 x m).imp fun _ h => ⟨h.1, (lt_min_iff.1 h.2.1).2, h.2.2⟩⟩, N, N0, fun i β => ?_⟩
  obtain ⟨σ, ρ, g, sees, sees', g', turns, -⟩ := h i
  suffices Alike (τ i) ρ from this.eq (funext fun X => ((good i).Z X).trans (g'.Z X).symm) ▸ fine _ β _ σ ρ true (koszul i) (len i) g sees' g'
    fun _ _ c => turns _ _ (c.mono (by simp))
  intro θ m X J
  obtain ⟨V, N, -, h⟩ := coarse θ m (𝒮 i) e₀ ((abs_of_pos (mod_cast e0)).trans_le l₀.le) (Bool.rec z₀ z) (Bool.rec near₀ (near.trans_le le)) (Bool.rec adm₀ adm)
    (max K K') (by positivity) (min ξ₀ ξ) (by positivity) (max W₀ W) (by positivity)
  have a := h _ (α i) _ _ _ false (koszul i) (len i) (good_mono (g₀ i) (by simp)) ((sees₀ i).mono (by simp)) (good i) (fun _ _ c => turns₀ i _ _ (c.mono (by simp))) X J
  have b := h _ (α i) _ _ _ true (koszul i) (len i) (good_mono g (by simp)) (sees.mono (by simp)) g' (fun _ _ c => (turns _ _ (c.mono (by simp))).mono le) X J
  refine (Finset.sum_le_sum fun j _ => dist_triangle_left ((τ i).rk _ X) (ρ.rk _ X) (H i ((α i).apply V (X⟦j⟧)) / N)).trans ?_
  simp only [Finset.sum_add_distrib, Real.dist_eq]; linarith only [a, b]

theorem exists_based (r : ℕ) [NeZero r] : (∀ (i : Case r) (X : i.s.D), IsZero X) ∨ ∃ (C K : ℝ) (τ : ∀ i : Case r, Stability i.s.D), (∀ i : Case r,
    IsBased i.c.R i.A (τ i) ∧ (∀ X : i.𝔸.Mod i.c.R, (τ i).mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * (τ i).mass X) ∧
    ∀ b (X : i.𝔸.Mod i.c.R), Lacks i b K X → Side (τ i) (-(2 * (r + 1) * π)) (1 / 10) X b) ∧
    ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∀ ζ > 0, ∀ 𝒯, ∃ V : Ordinary.Short.Brief 𝒯 ζ (4 * (r + 1)), ∃ N > (0 : ℝ), ∀ (i : Case r) (β : Ordinary.Action 𝒯 i.s),
      Computes (τ i) θ ε fun X => h₀ (β.apply V X) / N := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  replace std (i : Case r) := std s v.le_succ i.𝔸 i.A.regular i.c.R
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  · exact .inl fun i X => FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))
  obtain ⟨C, τ, good, mass, ⟨z, K, K0, ξ, pos, adm, base⟩, main⟩ := exists_common (s := Case.s (r := r)) (fun i => action i.A.divisible i.c.R) (H := fun _ => h₀)
    (ν := fun i (X : i.𝔸.Mod i.c.R) => ‖X‖) (fun _ => hasKoszul _ _) (fun _ => isLength_h₀ _)
    (fun z K i σ => Centred i z K σ ∧ dist z (charge r 1) < margin r ∧ (∀ X : i.𝔸.Mod i.c.R, ‖X‖ ≤ K * σ.mass X) ∧ ∃ W ≥ 0, Sees σ (width r) W h₀) fun δ pos e p e' p' => by
    obtain ⟨z, near, adm, K, K0, W, W0, h⟩ := exists_base s (by simp [s]) moment std (lt_min pos (margin_pos r)) {e, e', width r} (by simp [p, p', width_pos])
    exact ⟨z, (lt_min_iff.1 near).1, adm, K, K0, W, W0, fun i => (h i).imp fun _ ⟨a, b, c, m⟩ =>
      ⟨a, b e (by simp), b e' (by simp), ⟨c, (lt_min_iff.1 near).2, fun X => (m X).2, W, W0, b _ (by simp)⟩, m⟩⟩
  choose σ extra g turns using base
  choose centred near le W W0 sees using extra
  obtain empty | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (Case r)
  · exact .inl empty.elim
  have side b := side_ideal (σ := σ) (𝓕 := regulars r b) (φ := 1 / 10) (b := b) (fun a _ ⟨K, h⟩ => ⟨K + |(a : ℝ)|, fun c _ k => h c _ k.twist⟩)
    ⟨K, fun c X h => (centred c).2 b X h⟩ g K0 adm (fun v d => by simp [(centred c).1 v d]) good pos turns (by simp)
  choose L h using fun b => (side b : ∃ _, _)
  exact .inr ⟨C, max (L true) (L false), τ, fun i => ⟨⟨good i, z, near i, adm, K, K0, W i, W0 i, σ i, g i, sees i, le i, ξ, pos, turns i⟩, mass i,
    fun b X k => h b i X fun a l => k a (l.trans (by cases b <;> simp))⟩, main⟩

end

open FormsAsCovers.Language Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw)
open Hall.Angles.Ordinary (ideal idealBound good_rotate h₀ h₀_shift)
open Hall.Angles.Regular (speed speed_nonneg)

def Comes {r} (i : Case r) (h : i.G) (σ : Stability (i.𝔸.Mod i.c.R)) : Prop := ∃ (𝔸' : Axes i.𝒜 r) (A' : Rich 𝔸') (_ : Transport.Same i.𝔸 𝔸'),
  𝔸'.h = h ∧ A'.nef = i.A.nef ∧ ∃ τ, IsBased i.c.R A' τ ∧ σ = (τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')

def Uniform {r} (i : Case r) (h : i.G) (σ : ∀ c : Hall.Angles.Ordinary.Coeffs, Stability (i.𝔸.Mod c.R)) : Prop :=
  ∀ ⦃θ ε ξ : ℝ⦄, |θ| < π / 2 → 0 < ε → 0 < ξ → ∃ V w, ∀ c, ∃ k : Kernel i.A (σ c) θ ε (ξ • h), k.V = V ∧ k.w = w

set_option maxHeartbeats 800000 in
theorem exists_comes (r : ℕ) [NeZero r] : (∀ (i : Case r) (X : i.s.D), IsZero X) ∨ ∃ (C : ℝ) (z : Fin (r + 1) → ℂ) (ρ : ℕ), 1 ≤ C ∧ ∑ n, z n = 1 ∧
    ∀ (i : Case r) (h : i.G), IsAmple i.A h → ∃ σ, Uniform i h σ ∧ ∀ c, Comes ⟨i.A, c⟩ ((ρ : ℝ)⁻¹ • h) (σ c) ∧ IsSharp i.A h C z (σ c) := by
  refine (exists_based r).imp_right fun ⟨C, K, τ, main, computes⟩ => ?_
  obtain ⟨ρ, big⟩ := exists_nat_gt (max K 0)
  obtain ⟨big, ρ0⟩ := max_lt_iff.1 big
  have v0 := speed_nonneg r (idealBound r)
  obtain ⟨T, ⟨one, fast⟩, l₁, l₂⟩ := (((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop (speed r (idealBound r) * (2 * ρ)))).and
    ((Filter.eventually_ge_atTop (|C| * scaleCostConstant r (ρ : ℝ)⁻¹)).and (Filter.eventually_ge_atTop (scaleCostConstant r ρ * |C|)))).exists
  refine ⟨T, _, ρ, one, sum_weights ρ0, ?_⟩
  rintro @⟨G, B, S, _, _, _, _, _, _, 𝒜, _, 𝔸, A, c₀⟩ (h : G) (ample : IsAmple A h)
  have fine := ample.smul (inv_pos.2 ρ0)
  obtain ⟨𝔸', A', _, e, nef⟩ : ∃ (𝔸' : Axes 𝒜 r) (A' : Rich 𝔸'), Transport.Same 𝔸 𝔸' ∧ 𝔸'.h = (ρ : ℝ)⁻¹ • h ∧ A'.nef = A.nef :=
    ⟨fine.axes, fine.rich, inferInstance, rfl, rfl⟩
  have dom {a : ℚ} {x : ℝ} (l : |(a : ℝ)| ≤ x * ρ) : Dom A (x • h) (A'.divisible.deg a) := by
    rw [Rich.deg_eq, e, smul_smul]; exact .of_abs ample.nef (by rwa [abs_mul, abs_inv, Nat.abs_cast, mul_inv_le_iff₀ ρ0])
  obtain ⟨σ, eq⟩ : ∃ σ : ∀ c : Hall.Angles.Ordinary.Coeffs, Stability (𝔸.Mod c.R), ∀ c, σ c = ((τ ⟨A', c⟩).rotate (2 * (r + 1) * π)).comap (switch 𝔸') := ⟨_, fun _ => rfl⟩
  have uniform : Uniform ⟨A, c₀⟩ h σ := fun θ ε ξ l pos ξ0 => by
    obtain ⟨q, q0, lt⟩ := exists_pos_rat_lt (mul_pos ξ0 ρ0)
    obtain ⟨V, N, p, c⟩ := computes θ l ε pos q (mod_cast q0) (Hall.Angles.Ordinary.centralSectionMatrices A'.divisible)
    have l : A'.divisible.deg '' Set.Icc 0 q ⊆ {g | Dom A (ξ • h) g} := Set.image_subset_iff.2 fun a ⟨z, l⟩ => dom (by grw [abs_of_nonneg (by positivity), l, lt])
    obtain ⟨W, length, degrees, iso⟩ := Rate.Fast.exists_brief A'.divisible V
    refine ⟨W, N⁻¹, fun (@Hall.Angles.Ordinary.Coeffs.mk R _ _ _) =>
      ⟨⟨W, N⁻¹, inv_pos.2 p, length.le, fun x m => ⟨fun i => l ((degrees x m).1 i), fun i => l ((degrees x m).2 i)⟩, fun (X : 𝔸.Mod R) J => ?_⟩, rfl, rfl⟩⟩
    let α := Hall.Angles.Ordinary.action A'.divisible R
    obtain ⟨τ, eq, c⟩ : ∃ τ : Stability (𝔸'.Mod R), σ ⟨R⟩ = (τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸') ∧
      Hall.Angles.Ordinary.Computes (s := A'.divisible.setting R one_pos) τ θ ε fun X => h₀ (α.apply V X) / N := ⟨_, eq _, c ⟨A', ⟨R⟩⟩ α⟩
    rw [eq]
    simp only [Stability.mass_comap, Stability.mass_rotate, rk_comap, Language.rk_rotate, ← homologyLength_apply_switch (𝔸' := 𝔸') W X]
    generalize (switch 𝔸').obj X = X
    refine le_of_eq_of_le (sum_congr rfl fun n _ => ?_) (c X J)
    have e : h₀ (α.apply V (X⟦n⟧)) = h₀ ((W.apply X)⟦n⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
      ((α.shift V X n).some ≪≫ (shiftFunctor _ n).mapIso (iso R X X (.refl _)).some)) 0 0)
    beta_reduce
    rw [← h₀_shift, ← e, div_eq_inv_mul, show centre r θ n - 2 * (r + 1) * π = θ + n * π by simp only [centre, middle]; push_cast; ring]
  refine ⟨σ, uniform, ?_⟩
  rintro ⟨R⟩
  obtain ⟨τ, eq, based, mass, narrow⟩ : ∃ τ : Stability (A'.divisible.setting R one_pos).D, σ ⟨R⟩ = (τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸') ∧ IsBased R A' τ ∧
    (∀ X : 𝔸'.Mod R, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X) ∧ ∀ b (X : 𝔸'.Mod R), Lacks ⟨A', ⟨R⟩⟩ b K X → Side τ (-(2 * (r + 1) * π)) (1 / 10) X b := ⟨_, eq _, main ⟨A', ⟨R⟩⟩⟩
  change Comes ⟨A, ⟨R⟩⟩ ((ρ : ℝ)⁻¹ • h) (σ ⟨R⟩) ∧ IsSharp (R := R) A h T _ (σ ⟨R⟩)
  rw [eq]
  have good := good_rotate (s := A'.divisible.setting R one_pos) based.1 (2 * (r + 1) * π)
  rw [Complex.exp_eq_one_iff.2 ⟨r + 1, by push_cast; ring⟩, one_smul] at good
  obtain ⟨up, turns⟩ := turns_of_multiples (σ := (τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) A fine v0 fun a p θ X b => by
    have t : (τ.rotate _).Turns _ (tw 𝔸' R (A'.divisible.deg (1 * -a))).obj _ := good.speed (-a)
    rw [one_mul, map_neg, Rich.deg_eq, e, Rat.cast_neg, abs_neg, abs_of_nonneg (by positivity)] at t
    exact (t.below (E := (switch 𝔸').obj X) b).of_iso (switchTw _ X)
  have side b {X : 𝔸.Mod R} (z : ∀ g, Dom A h g → ∀ j ∈ cond b (Set.Ioi (0 : ℤ)) (Set.Iio 0), X.obj.hl g j = 0) :=
    narrow b ((switch 𝔸').obj X) fun a l j n => (Same.homologyLength_large_obj X.obj (A'.divisible.deg a) j).trans (z _ (one_smul ℝ h ▸ dom (by linarith only [l, big])) j n)
  have lo {X} z := Slicing.below.mono (θ := 1 / 10 - 2 * (r + 1) * π) (@side true X z) (by linarith only)
  have hi {X} z := Slicing.above.mono (θ := -(1 / 10) - 2 * (r + 1) * π) (@side false X z) (by linarith only)
  refine ⟨⟨𝔸', A', ‹_›, e, nef, τ, based, rfl⟩, ample, one, Shear.isComplete_comap (switch 𝔸') good.complete, fun X => ?_, fun X => ?_, up,
    fun {δ g} p d => (turns (δ := δ * ρ) (by positivity) (by rwa [mul_smul, smul_inv_smul₀ ρ0.ne'])).mono (by nlinarith only [p, fast]), 
    fun {X} reg => ⟨hi fun _ d j n => reg d j (ne_of_lt n), lo fun _ d j n => reg d j (ne_of_gt n)⟩, fun X => ?_, fun {θ ε ξ} l pos ξ0 => ?_, lo, hi⟩
  · have := FinPart.norm_nonneg ((switch 𝔸').obj X); have := size_nonneg h X
    rw [Stability.mass_comap, Stability.mass_rotate]
    refine (mass _).1.trans (?_ : C * ‖(switch 𝔸').obj X‖ ≤ _)
    grw [le_abs_self C, (size_scale A A' ample ρ0 e X).1, ← mul_assoc, l₁]
  · have := τ.mass_nonneg ((switch 𝔸').obj X)
    grw [Stability.mass_comap, Stability.mass_rotate, (size_scale A A' ample ρ0 e X).2, ← l₂, ← le_abs_self C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass _).2 (by positivity)
  · refine (good.Z ((switch 𝔸').obj X)).trans ((charge_eq A' ρ0 _).trans ?_)
    rw [e, smul_inv_smul₀ ρ0.ne']
    simp only [Large.chi, show ∀ a j, ((switch 𝔸').obj X).obj.hl a j = _ from Same.homologyLength_large_obj X.obj]
  exact eq ▸ let ⟨_, _, k⟩ := uniform l pos ξ0; (k ⟨R⟩).nonempty

end FormsAsCovers.Summit.Far.Lift.Same
