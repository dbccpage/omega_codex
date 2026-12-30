import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Transport
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {K c c' : ℝ}

variable (X) in
def TransportsUniformly (C δ : ℝ) : Prop := ∀ ⦃I : Type⦄ ⦃l₀ : Filter I⦄ ⦃H : I → (convex P).Convex⦄ ⦃h f : ∀ i, Deg (H i)⦄ ⦃A B : ℝ⦄, ArePolar X l₀ h f → 0 ≤ A → 0 ≤ B →
  ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∃ p : ℕ, ∃ S ∈ l₀, ∀ ⦃l : Filter I⦄, S ∈ l → ∀ ⦃t : ∀ i, Test (H i)⦄ ⦃D⦄,
    (∀ᶠ i in l, X.IsBig (H i) ∧ IsAmple (X.self.all.rich (H i)) (h i) ∧ AreSmall X.self (insert (f i).1 (D i)) (δ • h i)) → Deep X l t D h A →
      Deep X l t (fun i => insert (f i).1 (D i)) h B → ∀ ⦃h' : ∀ i, Deg (H i)⦄, (∀ᶠ i in l, IsConvex (h' i - (h i + p • f i)).1) → HasNormBoundUpToThinness X l t D h' ω (C * B) ε

set_option maxHeartbeats 1600000 in
theorem transportsUniformly (short : HasFrames d 1 c) (long : HasFrames d K c') (K1 : 1 ≤ K) (roofs : ∀ η > 0, ∃ δ > 0, HasRoofs X K η δ) :
    TransportsUniformly X (enlargementConstant d * c' * (swell d c * (2 * c ^ 3 * cost d 1))) (c + c')⁻¹ := by
  intro I l₀ H h f A B polar A0 B0 ω lim ε ε0
  have c1 := short.1; have c2 := long.1; have κ0 := cost_twist_constant_pos d 1; have s0 := κ0.trans_le (cost_const_one_le_slip d); have := swell_nonneg d c
  obtain ⟨e, total, e0, e1⟩ := ((((tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0))).const_mul
    (enlargementConstant d * c' * (swell d c * (2 * c ^ 3 * cost d 1) + cost d 1 * (A + 1) + 8))).eventually_le_const (u := ε) (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
  rw [id] at total
  obtain ⟨η, η0, round⟩ := exists_round d c1 K1 e0
  obtain ⟨δ, δ0, roofs⟩ := roofs η η0
  obtain ⟨C, C0, round⟩ := ((eventually_gt_atTop 0).and (round δ δ0)).exists
  obtain ⟨u, hu⟩ : ∃ u, u = swell d c * (2 * c ^ 3 * (cost d 1 * (B + e))) + e * (cost d 1 * (A + 1)) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  obtain ⟨s, s0', s1, s2⟩ : ∃ s > (0 : ℝ), s ≤ 1 / 2 ∧ s ≤ ε / 2 := ⟨_, lt_min one_half_pos (half_pos ε0), min_le_left .., min_le_right ..⟩
  have pick (b : ℝ) : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioc 0 s ∧ b * ω (2 * x) ≤ e := Eventually.and (Ioc_mem_nhdsGT s0') ((tendsto_stretch lim b two_pos).eventually_le_const e0)
  obtain ⟨T, round⟩ := round roofs
  obtain ⟨ℓ, two, mw, hw⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).eventually (pick (u * T)))).exists
  dsimp only [Function.comp] at mw hw
  obtain ⟨z, ⟨mz, hz⟩, ⟨-, zK⟩, -, narrow⟩ := ((pick (u * (C * (1 + cost d 1)))).and
    (Eventually.and (Ioc_mem_nhdsGT (by positivity : 0 < K⁻¹)) (Ioc_mem_nhdsGT (by positivity : 0 < K⁻¹ * (2 ^ ℓ)⁻¹)))).exists
  obtain ⟨n, v, M, M0, polar⟩ := polar z mz.1
  obtain ⟨C', round⟩ := (round n (2 * v + 2 * C)).exists
  obtain ⟨x, mx, hx⟩ := (pick (u * ℓ ^ C')).exists
  obtain ⟨W, W₁, W₂⟩ := ((eventually_ge_atTop (enlargementConstant d)).and (eventually_ge_atTop (4 * c * (145 * c ^ 2) ^ 5 * (2 * M * 2 ^ ℓ ^ C' : ℕ) * enlargementConstant d))).exists
  have W0 := s0.trans_le W₁
  obtain ⟨q, hq⟩ := ((tendsto_natCast_atTop_atTop.const_mul_atTop mx.1).eventually_ge_atTop (2 ^ ℓ ^ C')).exists
  refine ⟨(1 + 2 * q) * C * M, _, polar, fun l polar t D good all fibre => ?_⟩
  obtain ⟨ι, _, b, θ, wt', hθ, both⟩ := all.both fibre (tendsto_stretch lim (ℓ ^ C' * W) (a := 2 * 4) (by simp)) e0 (s := s / 4) (by positivity)
  have wt : Weighs b θ (1 / 4) := wt'.mono (by linarith only [s1])
  have ws : Weighs (Sum.elim ![u * (C * (1 + cost d 1)), u * T, u * ℓ ^ C'] fun j => ℓ ^ C' * (W * b j)) (Sum.elim ![z, (2 ^ ℓ)⁻¹, x] (4 * θ ·)) s :=
    have k := wt'.mul four_pos (x := s) (by linarith only)
    ⟨Sum.rec (fun j => by fin_cases j <;> dsimp <;> positivity) fun j => by have := wt.1 j; dsimp; positivity,
      Sum.rec (fun j => by fin_cases j; exacts [mz.1, mw.1, mx.1]) k.2, Sum.rec (fun j => by fin_cases j; exacts [mz.2, mw.2, mx.2]) k.3⟩
  have ws' := (ws.mul (x := 2 * s) two_pos le_rfl).heavier (a := 2 * c') (by positivity)
  have rest : 0 ≤ enlargementConstant d * c' * (swell d c * (2 * c ^ 3 * cost d 1) + cost d 1 * (A + 1)) * e := by positivity
  refine fun h' far => ⟨_, inferInstance, _, _, (ws'.mul one_pos (by linarith only [s2])).heavier s0.le, ?_, ?_⟩
  · simp only [mul_assoc (enlargementConstant d), mul_assoc (2 * c'), ← Finset.mul_sum, one_mul]
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]; dsimp
    grw [hz, hw, hx, (Finset.sum_congr rfl fun j _ => by rw [mul_assoc 2 4]; ring).trans_le (a := ∑ j, ℓ ^ C' * (W * b j) * ω (2 * (4 * θ j))) hθ]
    linarith only [total, rest]
  filter_upwards [good, polar, both, far] with i ⟨big, ample, small⟩ ⟨Z, dom, ⟨pol⟩⟩ ⟨whole, point⟩ far
  generalize h i = g at *; generalize f i = F at *
  have nef (k : ℕ) : k • M • F ∈ (X.self.all.rich (H i)).nef := nsmul_mem (by exact pol.isConvex_fibre) k
  have gap (k : ℕ) : g + k • M • F - g ∈ (X.self.all.rich (H i)).nef := by simpa using nef k
  have lift {D a w} (a0 : 0 ≤ a) (hw : enlargementConstant d ≤ w) (k : Bounded X (t i) D g fun _ E => a * size g E + gauges g b θ E) :=
    k.more ample.nef (gap C) a0 wt le_rfl (by norm_num) hw
  replace whole := whole.mono (g' := fun _ E => (A + 1) * size g E + gauges g b θ E) fun _ E => by have := size_nonneg g E; gcongr
  have small' := small.more (s := c⁻¹) ample.nef (gap C) (by positivity) (inv_anti₀ (by positivity) (by linarith only [c2]))
  have first := round big ℓ two (M := 2 * C) (pol.step (i := C) (by omega) le_self_add).some (by omega)
    (le_add_self.trans ((Nat.lt_pow_self two).le.trans Nat.lt_two_pow_self.le)) ((le_inv_mul_iff₀ (by positivity)).1 narrow) (ample.add (nef C)) pol.isConvex_fibre
    (by rw [add_sub_cancel_right]; exact ample.nef) (dom.more ample.nef (gap C) (by positivity) zK) x ⟨mx.1, by linarith only [mx.2, s1]⟩ hq
    (h' := g + ((1 + 2 * q) * C) • M • F) (by module) (B := 2 * c ^ 3 * (cost d 1 * (B + e))) (fun Z k => small' Z (.inr k))
    ((wt.mul one_pos (one_mul _).le).heavier W0.le) (by positivity) (by positivity) (lift (by positivity) W₁ whole) fun Y => by
      obtain ⟨σ, r⟩ := short.2 big (ample.add (nef C)) Y
      obtain ⟨L, deg, eq, inj⟩ := exists_line Y pol.φ pol.fibre
      have half p : ((2⁻¹ : ℝ) • F).1 p = max 0 (X.val n p ((2 * M : ℚ)⁻¹ • pol.φ)) := by
        rw [map_rat_smul, Rat.smul_def, ← mul_zero (((2 * M : ℚ)⁻¹ : ℚ) : ℝ), ← mul_max_of_nonneg _ _ (by positivity), ← pol.fibre]; simp; field_simp
      obtain ⟨L', deg', eq', -⟩ := exists_line Y _ half
      rw [← deg'] at eq'
      have pos : 0 ≤ L'.deg.1 := deg' ▸ fun p => (le_max_left ..).trans_eq (half p).symm
      have twice : 2 • L'.deg = F := by rw [deg']; module
      refine ⟨σ, L, r, deg, .inr ⟨inj, fun N A fine part thick k le zero => ?_⟩⟩
      refine (r.at_point (k := 2 * M * k) (ample.add (nef C)) eq' pos (by rwa [twice]) (wt.heavier s0.le).mono (by positivity)
        (by rw [twice]; simpa only [one_mul] using lift (by positivity) le_rfl point) fine part thick ?_).trans (add_le_add le_rfl ?_)
      · rw [eq, cen_pow pol.fibre_nonneg, ← deg] at zero
        rwa [eq', cen_pow pos, show (2 * M * k) • L'.deg = k • L.deg by rw [deg, deg']; module]
      · have := (wt.mul two_pos le_rfl).gauges_nonneg (h := g + C • M • F) (E := A)
        simp only [one_mul]
        grw [gauges_mul (x := W), gauges_mul (x := enlargementConstant d), ← W₂, le, mul_assoc _ (enlargementConstant d)]
  rw [← hu] at first
  rw [mul_smul _ M] at far
  have small'' := small.more (s := c'⁻¹) ample.nef (gap ((1 + 2 * q) * C)) (by positivity) (inv_anti₀ (by positivity) (by linarith only [c1]))
  have dom' := dom.more ample.nef (gap ((1 + 2 * q) * C)) mz.1.le le_rfl
  replace ample := ample.add (nef ((1 + 2 * q) * C))
  generalize g + ((1 + 2 * q) * C) • M • F = G at first far small'' ample dom'
  refine (Bounded.more (a := c' * u) ((Bounded.shorter (first.mono fun Y E => ?_) long big ample (fun Z k => small'' Z (.inr k)) (ws.mono s1) u0).mono
    fun _ _ => (congrArg _ gauges_mul).ge) ample.nef far (by positivity) ws' le_rfl (by linarith only [s1]) le_rfl).mono fun _ E =>
      add_le_add (mul_le_mul_of_nonneg_right ?_ (size_nonneg ..)) le_rfl
  · have le {y} (p : 0 < y) : thinAt G y E ≤ gauge G y E := le_add_of_nonneg_right (mul_nonneg p.le (size_nonneg ..))
    rw [← gauges_mul]
    simp only [gauges, Fintype.sum_sum_type, Fin.sum_univ_three, one_mul]
    grw [along_le_thinAt (Y := Y) ample.nef pol.nonneg.2.1 dom' (mz.2.trans s1), le mz.1, le mw.1]
    dsimp; linarith only
  · refine (mul_le_mul_of_nonneg_right (cost_const_one_le_slip d) (by positivity)).trans ?_
    rw [hu]; linarith only [total, show 0 ≤ enlargementConstant d * c' * e by positivity]

variable (d) in
theorem exists_uniformly [NeZero d] : ∃ C ≥ 0, ∃ δ > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → TransportsUniformly X C δ := by
  obtain ⟨K, K1, roofs⟩ := exists_hasRoofs d
  obtain ⟨⟨c, short⟩, c', long⟩ := And.intro (exists_frames d 1) (exists_frames d K)
  have := short.1; have := long.1; have := cost_twist_constant_pos d 1; have := this.trans_le (cost_const_one_le_slip d); have := swell_nonneg d c
  exact ⟨_, by positivity, _, by positivity, fun _ _ _ s => transportsUniformly short long K1 fun η p => (roofs η p).imp fun _ h => ⟨h.1, h.2 s⟩⟩

end FormsAsCovers.Summit.Transport
