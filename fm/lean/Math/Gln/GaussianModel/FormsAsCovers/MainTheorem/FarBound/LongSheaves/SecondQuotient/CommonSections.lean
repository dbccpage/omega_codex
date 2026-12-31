import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.DivisorTransfer

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Set Filter Topology Diagonal Seeds
open Grand.Variety hiding Term
open Diagonal.Base.Generates (of_unit)

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {D R : P → ℝ} {w : ℝ} {pull : (P₀ → ℝ) → P → ℝ}

theorem of_steps {B : Diagonal.Base X} {n : ℕ} (c : IsConvex D) (cR : IsConvex R) (p : 0 < w)
    (h : ∀ s > (0 : ℝ), ∀ r > (0 : ℝ), B.Generates (r • R) (s • D) ((n : ℝ) • s • D + s • D) ((n : ℝ) • s • D + r • R)) :
    ∃ τ ∈ Icc 0 w, ∃ g ∈ secs X (w • X.first), IsUnit g ∧ Seeds.Spans (secs X) g (B.secs D) ((τ + 1) • D) (w • X.first) := by
  have cv := Divisors.add_mem c cR; have lim := tendsto_const_div_atTop_nhds_zero_nat (n + 1 : ℝ)
  obtain ⟨⟨C, C0, rest⟩, K, K0, den⟩ := And.intro (X.self.exists_lowers cv X.isBig_first) (X.self.exists_lowers cR X.isBig_first)
  obtain ⟨k, k0, small, tiny⟩ := ((eventually_gt_atTop 0).and (((lim.const_mul (K + C)).eventually_le_const (u := w) (by simpa)).and (lim.eventually_le_const p))).exists
  obtain ⟨s, s0, e⟩ : ∃ s : ℝ, 0 < s ∧ (k : ℝ)⁻¹ = s := ⟨_, by positivity, rfl⟩
  obtain ⟨r, r0, eq⟩ : ∃ r : ℝ, 0 < r ∧ k * r = (n + 1) * s := ⟨(n + 1) * s / k, by positivity, by field_simp⟩
  have one : k * s = 1 := e ▸ mul_inv_cancel₀ (by positivity)
  rw [div_eq_mul_inv, e] at small tiny; rw [add_mul] at small
  have steps (k : ℕ) : B.Generates ((k * r) • R) ((k * s) • D) (((n + 1) * s + k * s) • D) (((n + 1) * s) • D + (k * r) • R) := by
    induction k with
    | zero => simpa using of_unit (B := B) (D := ((n + 1) * s) • D) ⟨1, one_mem_secs_of_nonneg le_rfl, isUnit_one, Seeds.Spans.one_iff.2 fun _ _ s m => (one_mul s).symm ▸ m⟩
    | succ k ih =>
      have next := (h s s0 r r0).add (Divisors.add_mem (Divisors.smul_mem s0.le c) (Divisors.smul_mem (by positivity : 0 ≤ k * r) cR))
      rw [show (n : ℝ) • s • D + s • D + (s • D + (k * r) • R) = ((n + 1) * s) • D + (k * r) • R + s • D by module] at next
      convert (ih.add (Divisors.smul_mem s0.le c)).trans next using 1 <;> push_cast <;> module
  have t0 : 0 < (n + 1) * s := by positivity
  replace steps := steps k
  rw [eq, one, one_smul, ← smul_add] at steps
  obtain ⟨g, m, u, Z, sub, -, spans⟩ := ((steps.lower (den _ t0) (Divisors.smul_mem t0.le cR) (convex_first X (by positivity))).trans
    (add_comm (((n + 1) * s) • (D + R)) _ ▸ (of_unit ((rest _ t0).widen (Divisors.smul_mem t0.le cv) convex_zero (convex_first X (by positivity)))).add
      (convex_first X (mul_pos K0 t0).le)))
  have le := (add_smul _ _ X.first).ge.trans (first_mono X ((add_comm ..).trans_le small))
  exact ⟨_, ⟨t0.le, tiny⟩, g, sections_mono₂ le m, u, (spans.mono (by rwa [add_zero] at sub)).weaken (by rwa [zero_add])⟩

def whole (f : X₀.Hom X pull) : Diagonal.Base X := { f.base with
  cone := (convex P₀).Convex.map f.isPull.linear
  convex := fun ⟨_, c, e⟩ => e ▸ f.isPull.convex c }

theorem mem_whole (f : X₀.Hom X pull) : ∀ E ∈ f.base.cone, 0 ≤ E ∧ E ∈ (whole f).cone :=
  forall_mem_image.2 fun u c => ⟨f.isPull.linear.map_zero.ge.trans (f.isPull.monotone c.2), u, c.1, rfl⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {ι : Type} [Fintype ι] {B : True.Fibred 𝓖 X ι} {Φ : B.Flows} {f : X₀.Hom X pull}

theorem shares_whole (h : Φ.Footing f) (Z : B.Seed) (Q : B.Square) : Shares (whole f) (Z.pairing Q) := by
  rintro _ ⟨u, c, (rfl : pull u = _)⟩ U large
  have cv := f.isPull.convex c
  obtain ⟨G, above, pos⟩ := exists_effective cv
  have top := Divisors.sup_mem above convex_zero
  obtain ⟨t, le, t0⟩ := ((large.eventually_le (Divisors.add_mem X.isConvex_first top)).and (eventually_gt_atTop 0)).exists
  replace le := (inv_smul_le_iff_of_pos t0).2 le; have w0 := inv_pos.2 t0
  obtain ⟨τ, small, g, mem, unit, spans⟩ := of_steps (B := f.base.within (twice (emb B.L X.F))) (n := d₀) cv (f.isPull.convex X₀.isConvex_first) w0 fun s a r b => by
    simpa only [fun u t => (f.pull_linear u u t).2] using f.generates (B.const.trans B.le)
      (fun m ψ => ⟨((X₀.chart m).smul_x · ψ), fun _ p => h.quot m ψ _ (Model.eventually_isSystem 0 p)⟩) (Divisors.smul_mem a.le c) (X₀.isBig_first.smul b)
  rw [smul_add] at le
  refine ⟨g, sections_mono₂ (le_of_add_le_of_nonneg_left le (smul_nonneg w0.le le_sup_right)) mem, unit, fun R r s m => AddSubmonoid.closure_mono
    (mul_subset_mul ?_ (sections_mono₂ ((add_assoc ..).ge.trans (add_le_add_left le R)))) (spans (Divisors.add_mem (Divisors.smul_mem w0.le top) r) s (sections_mono₂ ?_ m))⟩
  · rintro _ ⟨m, b, rfl⟩
    obtain ⟨b, rfl⟩ := mk₂_surjective b
    exact ⟨f.base.le _ m, show twice Q.x _ = twice Q.y _ by simp only [twice_mk, Q.agree]⟩
  grw [← smul_le_smul small.2 (le_sup_left (a := G)) small.1 le_sup_right]
  exact (le_add_of_nonneg_right (a := pull u + R) (smul_nonneg small.1 pos)).trans_eq (by module)

end FormsAsCovers.Summit.Far.Second
