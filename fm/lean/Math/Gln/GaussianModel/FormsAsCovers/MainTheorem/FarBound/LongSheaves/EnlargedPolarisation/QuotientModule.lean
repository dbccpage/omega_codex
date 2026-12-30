import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.RegularCombination

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Wider
open CategoryTheory RamanujanBound Filter Topology Set Transport Transport.Frame GenericFibreTheory.Rational
open Grand.Limit (Divisors IsConvex)
open Robustness.Covers (Cvx In)
open Robustness.Ranks (koszulHomologyLength₃ defect_le_add_of_isoError_le)
open FormsAsCovers.Language.Thick (coh)
open Tame (miss)
open FormsAsCovers.Rate.Fast (toSpaces HasRows len_toSpaces rank_toSpaces)
open Summit.Model.Over (mem_step)

structure IsShadow {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (h e : Deg H) (𝔸 : Axes (Y.flat.all.deg H) d)
    (J C ε m : ℝ) (D : Set (P → ℝ)) (M : GrMod (Y.flat.all.deg H) (Spaces Y.flat.Cᵐᵒᵖ)) (E : Y.Cx H) : Prop where
  len_le {a b : Deg H} : Low h e J a b → len (M.obj a) ≤ C * m
  flaw_le {a b : Deg H} : Low h e J a b → koszulHomologyLength₃ 𝔸 M a ≤ ε * m
  kill {a b z : Deg H} : Low h e J a b → z.1 ∈ D → 0 ≤ z.1 → In 1 h z → M.act a (a + z) (Y.flat.all.of z 1) = 0
  miss_le {a b v : Deg H} {θ : ℝ} {s : Y.flat.Ring} : Low h e J a b → θ ∈ Icc 0 1 → IsAmple (Y.all.rich H) v → InConvexWindow θ h v → s ∈ Y.flat.all.sec ↑((2⁻¹ : ℝ) • v) → IsUnit s →
    miss M a (a + (2⁻¹ : ℝ) • v) (Y.flat.all.of ((2⁻¹ : ℝ) • v) s) ≤ C * (thin (injective Y H) h v E + θ * m) + ε * m
  span : ∃ (Q : Y.flat.Cx H) (Z N W : _) (f : Z ⟶ M) (g : Z ⟶ N) (u : W ⟶ N) (v : W ⟶ coh 0 Q), IsThick Q ∧ Q.obj.chi = E.obj.chi ∧ ∀ ⦃b⦄, InConvexWindow J h b →
    isoError (f.app b) ≤ ε * m ∧ isoError (g.app b) ≤ ε * m ∧ isoError (u.app b) ≤ 0 ∧ isoError (v.app b) ≤ 0 ∧ irreg Q b = 0

set_option maxHeartbeats 1600000 in
theorem exists_shadow (d : ℕ) [NeZero d] {J K : ℝ} (J0 : 0 ≤ J) (K1 : 1 ≤ K) : ∃ L : ℝ, ∃ C > 0, ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∃ Λ > 0, ∃ η > (0 : ℝ),
    ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H h a e D m⦄ ⦃E : Y.Cx H⦄ (am₁ : IsAmple (Y.flat.all.rich H) a), X.IsBig H → IsAmple (Y.all.rich H) h →
      IsAmple (Y.flat.all.rich H) (a + e) → Low h e K a (a + e) → X.Pseudo ↑(η • h - e) → 0 < m → IsFine D (L • h) E → HasModulus h ω m E →
        ∃ (r : ℝ) (pos : 0 < r) (M : _) (p : free Y pos h ⟶ M), Epi p ∧ r * X.vol h = Λ * m ∧ IsShadow h e am₁.axes J C ε m D M E := by
  obtain ⟨I, far, wide⟩ := exists_ge_ge (J + (4 * Robustness.Hodge.steps d + (d + 1) : ℕ) * K + 1) (J + d + 1)
  have d0 := d.cast_nonneg (α := ℝ); have I0 : 0 < I := by linarith
  have more : I ≤ I * K := le_mul_of_one_le_right I0.le K1
  obtain ⟨L, covered⟩ := (exists_covered d (J := I * K + 1) (by linarith)).exists
  have c0 := cost_twist_constant_pos d (I * K + 1); have s0 := slope_pos d; have f0 := flawWeightedBound_nonneg d
  refine ⟨L, cost d (I * K + 1) * (1 + slope d), by positivity, fun ω lim ε ε0 => ?_⟩
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt ε0 (3 * (flawWeightedBound d + 1))
  obtain ⟨Λ, Λ0, covered⟩ := covered lim δ δ0
  have zero {f : ℝ → ℝ} (c : Continuous f) (z : f 0 = 0) := ((c.tendsto' 0 0 z).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_le_const δ0
  obtain ⟨ρ, thin, slow, flat, ρ0, ρ1⟩ := (((lim.const_mul (cost d (I * K + 1))).eventually_le_const (u := δ) (by simpa)).and <|
    (zero (continuous_const_mul (cost d (I * K + 1) * slope d)) (mul_zero _)).and <|
      (zero (f := fun ρ => |(1 + 2⁻¹ * ρ) ^ d - 1| * ((I + 1) ^ d * Λ)) (by fun_prop) (by simp)).and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨Λ, Λ0, ρ / 4 / I, by positivity, fun P _ X Y H h a e D m E am₁ big am am₂ step near m0 fine mod => ?_⟩
  have ch : Cvx h := am.nef; have e0 : 0 ≤ e.1 := nonneg_of_le_add_right step.le
  have three : 3 * (δ * m) ≤ ε * m := by grw [← tiny.le, ← f0]; linarith
  obtain ⟨N, r, pos, φ, vol, mirrors, onto⟩ := covered big am m0 fine mod
  obtain ⟨_, _, -, deep⟩ := mirrors.deep
  have fin : HasRows N := deep.finite
  have size {b} (x : In (I * K + 1) h b) : len ((toSpaces.obj ⟨N, fin⟩).obj b) = E.obj.chi b := (len_toSpaces ..).trans (mirrors.dim x)
  have mem {b} (x : InConvexWindow I h b) : In (I * K + 1) h b := x.mem.mono ch (by linarith)
  have half {θ v} (p : 0 ≤ θ) (x : InConvexWindow θ h v) : InConvexWindow θ h ((2⁻¹ : ℝ) • v) := (x.smul (by norm_num)).mono ch (by linarith)
  have thick {b v θ s} (x : InConvexWindow I h b) (i : θ ∈ Icc 0 1) (av : IsAmple (Y.all.rich H) v) (y : InConvexWindow θ h v) (ms : s ∈ Y.flat.all.sec ↑((2⁻¹ : ℝ) • v)) (u : IsUnit s) :
      len ((toSpaces.obj ⟨N, fin⟩).obj (b + (2⁻¹ : ℝ) • v)) ≤ len ((toSpaces.obj ⟨N, fin⟩).obj b) + cost d (I * K + 1) * slope d * θ * m ∧
      len ((toSpaces.obj ⟨N, fin⟩).obj b) ≤ rank (by' (toSpaces.obj ⟨N, fin⟩) b (b + (2⁻¹ : ℝ) • v) s) + cost d (I * K + 1) * Transport.thin (injective Y H) h v E := by
    have := i.1
    constructor
    · grw [size (mem x), size ((x.add (half i.1 y)).mem.mono ch (by linarith [i.2])), ← mod.size, ← le_of_abs_le (chi_sub_le am (mem x) i (half i.1 y).mem E), add_sub_cancel]
    rw [rank_by, len_toSpaces]
    exact mirrors.kernels (mem x) (half i.1 y).1 (by convert av.smul (x := 2⁻¹) (by norm_num) using 1; module) s ms u
  have eff : X.Effective ↑((2⁻¹ : ℝ) • ρ • h - I • e) := by
    obtain ⟨x, x0, c⟩ := am.smul (x := ρ / 4) (by positivity)
    exact ((near I0 (big.smul x0)).add (.of_convex c)).mono (le_of_eq (by change _ + (_ - x • H.1) = _; push_cast; match_scalars <;> field_simp <;> ring))
  obtain ⟨t, unit, broad⟩ := eff Y.flat
  have narrow := (half ρ0.le (.self ch ρ0.le)).mono ch ρ1
  have mt : t ∈ Y.flat.all.sec ↑((2⁻¹ : ℝ) • ρ • h) := one_mul t ▸ broad.mem narrow.1 (R := 0) ((zero_add _).trans_le (sub_le_self _ (smul_nonneg I0.le e0))) (Y.flat.all.one le_rfl)
  have small {b} (x : InConvexWindow I h b) := (thick x ⟨ρ0.le, ρ1⟩ (am.smul ρ0) (.self ch ρ0.le) mt unit).imp (·.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right slow m0.le)))
    (·.trans (add_le_add le_rfl (show _ ≤ δ * m by grw [show Transport.thin _ h (ρ • h) E ≤ _ from mod.thin ρ ⟨ρ0, ρ1⟩, ← thin]; linarith)))
  obtain ⟨M, p, epi, k⟩ := exists_shadows (Γ := free Y pos h) (h := h) (J := I) (e := e) (ε := δ * m)
    (toSpaces.map (X := ⟨(Free.module Y pos H).twist h, fun _ => (Free.sheaf Y pos H).finite _⟩) (Y := ⟨N, fin⟩) ⟨φ⟩) (smul_nonneg I0.le e0)
    (fun b x => by erw [rank_toSpaces, len_toSpaces, Robustness.Sub.erank_eq]; exact onto b (x.mono ch (by linarith)))
    (fun c b x => by
      grw [rank_free Y pos (one_mem x.le) isUnit_one, len_step Y pos ch x.1 x.win.1 (x := 2⁻¹ * ρ) (by positivity)
        (eff.mono (le_of_eq_of_le (by push_cast; module) (sub_le_sub_left x.ge _)))]
      refine add_le_add le_rfl ?_
      grw [len_free_le Y pos ch x I0.le, vol, ← flat]; linarith) fun b x => by
      have top := (step.win.smul I0.le).add (.self ch zero_le_one)
      have ample : IsAmple (Y.flat.all.rich H) (I • (a + e) + (1 : ℝ) • h) := Robustness.Covers.ample_of am one_pos (step.win.1.smul I0.le).congr _
      grw [(small x).2, rank_by, rank_by, reach_le ample (deep.exactAt (Y := Y.flat) (p := h) (𝔸 := ample.axes) (a := b + (2⁻¹ : ℝ) • ρ • h) (K := (d + 2) * (I * K + 1 + 1)) am (by positivity) ((x.add narrow).mem.mono ch (by nlinarith))
        (.mono (((x.add narrow).add (top.smul (θ := d + 1) (by positivity))).mem.congr (by rw [IsAmple.axes_h]; module)) ch (by linarith))) (fin _) broad
        (((step.1.smul I0.le).add ch).add narrow.1).congr (smul_nonneg I0.le e0) mt]
  obtain ⟨Q, W, u, v, good, chi, iso⟩ := mirrors.exists_complex am (by linarith) fin
  refine ⟨r, pos, M, p, epi, vol, fun x => ?_, fun x => ?_, fun {c b z} x i z0 y => ?_, fun {c b v θ s} x i av y ms us => ?_, ?_⟩
  · replace x := x.mono ch e0 (K := I) (by linarith)
    grw [k.len_le x, size (mem x.win), le_of_abs_le (chi_le am (mem x.win) E), mod.size, ← s0.le, add_zero, mul_one]
  · refine (k.image_koszulDefect_le (𝔸₁ := am₁.axes) (𝔸₂ := am₂.axes) ch (zero_le_one.trans K1) step rfl narrow unit (broad.mono (sub_le_sub_left ?_ _)) (fun b x => ?_)
      (fun b x => (small x).imp (·.trans (by nlinarith only [δ0, m0])) (·.trans (by nlinarith only [δ0, m0]))) x far).trans (by grw [← tiny.le]; nlinarith only [δ0, m0])
    · rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_le_smul_of_nonneg_right (by push_cast; linarith) e0
    have y j (l : j < d + 2) := iso (a := b + j • am₂.axes.h) ((x.add (step.nsmul j).win).mem.mono ch (by grw [l.le]; push_cast; nlinarith [le_mul_of_one_le_left (a := I) (zero_le_one.trans K1) (by linarith)]))
    grw [(defect_le_add_of_isoError_le u fun j l => (y j l).1).2, (defect_le_add_of_isoError_le v fun j l => (y j l).2.1).1, Robustness.Ranks.defect_coh_le_sum_irreg, Finset.sum_eq_zero fun j l => (y j (Finset.mem_range.1 l)).2.2]; simp
  · replace x := x.mono ch e0 (K := I) (by linarith)
    have := k.kill x z0
    rw [rank_by, deep.kills _ i z0 b (b + z) (x.win.mem.mono ch (by nlinarith)) ((x.win.mem.add y).mono ch (by nlinarith)) rfl, by', add_sub_cancel_left] at this
    exact RamanujanBound.rank_eq_zero_iff.1 (this.antisymm (rank_nonneg _))
  · have next := (x.add (.refl (half i.1 y) e0 i.1)).mono ch e0 (K := I) (by linarith [i.2])
    replace x := x.mono ch e0 (K := I) (by linarith)
    have := k.le_rank x next (mem_step ms _) (mem_step ms _)
    nth_rw 2 [by'] at this; rw [add_sub_cancel_left] at this
    rw [miss]; linarith only [this, k.len_le next, thick x.win i av y ms us, three, mul_nonneg (mul_pos c0 s0).le (thin_nonneg (injective Y H) h v E), mul_nonneg (mul_pos c0 m0).le i.1]
  obtain ⟨Z, g, f, near⟩ := k.span
  exact ⟨Q, Z, _, W, f, g, u, v, good, chi, fun b x => have y := near (x.mono ch (by linarith)); ⟨y.2.trans three, y.1.trans three, iso (x.mem.mono ch (by nlinarith))⟩⟩

end FormsAsCovers.Summit.Far.Long.Wider
