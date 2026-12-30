import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.GoodPrimeVanishing

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves NumberField
open Grand (HasField Fld Exponent)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Tests.Space (sup_div mem_div)
open Period.Local (euler)
open FormsAsCovers.Near.Copy (whole)

variable {P : Type} [Divisors P] {d e : ℕ} [NeZero d] {X : Summit.Model P d} {B : (convex P).Convex} {Z G D u : P → ℝ} {L : List (P → ℝ)} {R : ℝ} {Φ Θ : Operator P}

variable (X) in
theorem polars_nef (c : IsConvex G) : ∀ᶠ H in polars P, ∃ R ≥ (1 : ℝ), ∀ Y : X.Over, R • (theory H Y).H - G ∈ (theory H Y).Nef := by
  filter_upwards [polars_mem (mem_div (Y := convex P) c)] with H m
  obtain ⟨R, one, -, nef⟩ := (theory H X.self).exists_dom ((div_theory H X.self).ge m)
  exact ⟨R, one, fun _ => nef⟩

variable (X Z Θ) in
def IsBounded : Prop := ∀ᶠ H in polars P, ∃ a, ∀ Y : X.Over, (theory H Y).IsTest ((theory H Y).LiesOn Z) a (Θ _ euler)

theorem isBounded_id : IsBounded X Z fun _ => id := .of_forall fun _ => ⟨1, fun _ => Cox.isTest_chi ..⟩

theorem IsBounded.mimics (h : IsBounded X Z Θ) : ∀ᶠ H in polars P, ∃ a, Mimics X Z H Z Θ a :=
  Eventually.mono h fun _ => .imp fun _ k Y => ⟨_, k Y, fun _ _ _ => rfl⟩

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} (special : IsSpecial Z N pr)
include special

theorem IsBounded.test (h : IsBounded X Z Θ) {f : Lattices n N → ℝ} {σ} (w : IsShort f σ) : IsBounded X Z fun T χ => Fibres.test pr T f Z (Θ T χ) := by
  obtain ⟨G, c, e, a, k⟩ := exists_bounded d special w
  filter_upwards [h, polars_nef X c, Hecke.polars_true X k] with H ⟨b, t⟩ ⟨R, one, nef⟩ k
  exact ⟨_, fun Y => let ⟨s, x, y⟩ := k Y R one (nef Y) (t Y)
    ⟨fun _ _ _ e a b c => by simpa only [y _ a a, y _ b b, y _ c c] using x.1 e a b c, x.2, fun m => (congrArg abs (y _ m m)).trans_le (x.le m)⟩⟩

omit special in
variable (X B u pr) in
def IsToric : Prop := ∀ δ > (0 : ℝ), ∃ (k : ℕ) (φ : Fin k → Exponent n), ∃ v ∈ (convex P).Div, 0 ≤ v ∧ X.Negligible B v ∧
  ∀ p, u p ≤ ∑ i, |(pr p).chain.val (φ i)| + v p + δ * X.weak p

variable [IsGauss (Fld n)] {b : ℝ} {f : ℤ → Lattices n N → ℝ} {g : Polynomial ℝ}

set_option maxHeartbeats 400000 in
theorem fades (fam : Infinity.True.IsFamily pr) (fin : ∀ p, 0 < Z p → (pr p).chain.mirror.z = 0) (hb : 1 < b) (rapid : FormsAsCovers.Boundary.Good.IsRapid b f)
    (short : ∀ j, ∃ σ, IsShort (f j) σ) (ne : g ≠ 0) (bounded : IsBounded X Z Θ) (null : ∀ j, (fun T χ => recurrence Z pr f g j T (Θ T χ)) ∈ Hecke.dead X B Z L)
    (neg : ∀ V ∈ base pr, X.Negligible B V) (toric : IsToric X B u pr) (j : ℤ) : NearlyNullOnCover X B Z L u fun T χ => test pr T (f j) Z (Θ T χ) := by
  obtain ⟨G, c, e, parts⟩ := exists_parts d fam special fin hb rapid short ne
  have one (φ) {ε : ℝ} (p : 0 < ε) : ∃ S, Covers X B (fun p => |(pr p).chain.val φ|) ε S ∧
      ∀ D ∈ S, ∃ Ψ ∈ Submodule.span ℝ (.range (recurrence Z pr f g)), Clipped Z D G d e ((fun T => test pr T (f j) Z) - Ψ) ε := by
    obtain ⟨ψ, same⟩ : ∃ ψ, ∀ c : Grand.Chain n, (Tube.view c 1).val ψ = c.val φ :=
      have k (γ : GL (Fin n) Grand.𝔸) : ∃ ψ, ∀ c : Grand.Chain n, (γ • c).val ψ = c.val φ := ⟨γ • φ, fun c => by rw [Grand.Chain.smul_val, inv_smul_smul]⟩; k _
    obtain ⟨E, le, k⟩ := parts ψ j ε p
    choose div V mem Ψ span clip using k
    have all : ∑ i, V i ∈ base pr := sum_mem fun i _ => mem i
    refine ⟨.ofFn fun i => (E i - V i) ⊔ 0, ⟨List.forall_mem_ofFn_iff.2 fun i => ⟨le_sup_right,
      sup_div (Y := whole P) (sub_mem (div i) (mem_div (Y := whole P) (base_convex fam (mem i)).1)) (zero_mem _)⟩,
      _, mem_div (Y := convex P) (base_convex fam all).1, (base_convex fam all).2, neg _ all, fun q => ?_⟩,
      List.forall_mem_ofFn_iff.2 fun i => ⟨_, span i, (clip i).mono (by simp +contextual [le_of_lt]) le_rfl⟩⟩
    simp only [List.sum_ofFn, Pi.add_apply, Finset.sum_apply, Pi.sup_apply, ← same]
    grw [le, X.le_weak, ← Finset.sum_le_sum fun i _ => le_max_left ((E i - V i) q) _]
    simp
  have many (k) (φ : Fin k → Exponent n) {ε : ℝ} (p : 0 < ε) : ∃ S, Covers X B (fun p => ∑ i, |(pr p).chain.val (φ i)|) (k * ε) S ∧
      ∀ D ∈ S, ∃ Ψ ∈ Submodule.span ℝ (.range (recurrence Z pr f g)), Clipped Z D G d e ((fun T => test pr T (f j) Z) - Ψ) ε := by
    induction k with
    | zero => exact ⟨[], ⟨by simp, 0, zero_mem _, le_rfl, neg _ (zero_mem _), fun _ => by simp⟩, by simp⟩
    | succ k ih =>
      obtain ⟨⟨S, a, b⟩, S', a', b'⟩ := And.intro (one (φ 0) p) (ih (φ ·.succ))
      exact ⟨_, (a.add a').mono (fun _ => (Fin.sum_univ_succ _).le) (by push_cast; linarith), List.forall_mem_append.2 ⟨b, b'⟩⟩
  have all (m : ℕ) : ∃ S, Covers X B u (1 / (m + 1)) S ∧
      ∀ D ∈ S, ∃ Ψ ∈ Submodule.span ℝ (.range (recurrence Z pr f g)), Clipped Z D G d e ((fun T => test pr T (f j) Z) - Ψ) (1 / (m + 1)) := by
    have pos : (0 : ℝ) < 1 / (m + 1) := by positivity
    generalize (1 / (m + 1) : ℝ) = ε at pos
    obtain ⟨k, φ, v, dv, v0, nv, le⟩ := toric _ (half_pos pos)
    obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos pos) (k + 1)
    obtain ⟨S, a, b⟩ := many k φ δ0
    exact ⟨S, ((show Covers X B ((ε / 2) • X.weak + v) (ε / 2) [] from ⟨by simp, v, dv, v0, nv, by simp⟩).add a).mono (fun p => (le p).trans_eq (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)) (by linarith),
      fun D m => (b D m).imp fun _ => .imp_right (·.mono (fun _ _ => le_rfl) (by nlinarith [k.cast_nonneg (α := ℝ)]))⟩
  choose S cover all using all
  choose! Ψ span clip using all
  refine ⟨S, fun m D T χ => Ψ m D T (Θ T χ), fun m => ⟨cover m, fun D k => ?_⟩, ?_⟩
  · let ι : Operator P →ₗ[ℝ] Operator P := ⟨⟨fun Ψ T χ => Ψ T (Θ T χ), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    generalize Hecke.dead X B Z L = K at null ⊢; generalize recurrence Z pr f g = ρ at null span
    exact (Submodule.span_le (p := K.comap ι)).2 (Set.range_subset_iff.2 null) (span m D k)
  filter_upwards [bounded, polars_nef X c, eventually_countable_forall.2 fun m => (S m).finite_toSet.eventually_all.2 fun D k => Hecke.polars_true X (clip m D k)]
    with H ⟨a, t⟩ ⟨r, one, nef⟩ clip ε p
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (r ^ e * a)).eventually_le_const (by simpa using p)] with m l D k Y
  exact (clip m D k Y r one (nef Y) (t Y)).imp fun _ => .imp_left (·.of_le l)

end FormsAsCovers.Summit.Boundary
