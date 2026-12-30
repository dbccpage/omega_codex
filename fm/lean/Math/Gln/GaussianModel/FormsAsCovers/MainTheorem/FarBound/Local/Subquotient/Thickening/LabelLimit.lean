import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.DeepSheafPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.UniformPolynomialNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.CauchyConvergence.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.AllComplexes

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Scales
open Filter Topology
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests.Space (eventually_nef)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Exact (Class Pulls modelConstantsCost)
open MvPolynomial (rename)

variable {P Q : Type} [Divisors P] [Divisors Q] {n d m : ℕ} [Grand.HasField n] [NeZero d] {pr : Q → Graph.Pair n} {z V : Q → ℝ} {graph : Q → ℂ} {B R : ℝ}
  {s : Source d m pr z V graph B} {b : Band P} {ρ : P → Q} {υ : P → ℝ} {𝓖 : Filter (P → P)}
local notation "𝛔" => fun p => (ρ p, υ p)

set_option maxHeartbeats 400000 in
theorem Source.Serves.settles (h : s.Serves b ρ υ R) (cauchy : s.ζ.IsCauchy V s.H s.Z (modelConstantsCost d) m) (calm : s.ζ.HasSmallDefect pr V s.H s.Z (modelConstantsCost d))
    (labels : ∀ U ∈ 𝓝 1, ∀ᶠ τ in 𝓖, Pulls τ ∧ b.Z ∘ τ = b.Z ∧ ∃ g ∈ U, g ∈ Grand.linearGL n ∧ ∀ p, Exact.Takes pr g (ρ p) (ρ (τ p)) ∧ υ (τ p) = υ p) : h.factorPolynomialData.HasPolynomialApproximation 𝓖 := by
  filter_upwards [eventually_ge_atTop (b.B + 1)] with M big ε ε0
  have R1 := h.one_le; have R0 := zero_le_one.trans R1
  obtain ⟨e, e0, small⟩ := exists_between (lt_min one_pos (half_pos ε0))
  rw [lt_min_iff] at small
  choose J cauchy using fun k : ℕ => cauchy (e / (k + 1) / R ^ (m + 1)) (by positivity)
  obtain ⟨A, A0, C, calm⟩ := calm R R1 _ (half_pos ε0)
  obtain ⟨a, le, bound⟩ := s.exact
  refine ⟨(h.factorPolynomialData.θ <| J ·), fun _ => h.theta_eq_poly_point ▸ (s.valid.pull h.pulls).poly (Exact.point_div (Exact.div_of_concave b.concave) h.unit) le_sup_right _, A, A0.le, ?_⟩
  filter_upwards [calm, eventually_ge_atTop C, eventually_ge_atTop 1] with D calm more one
  filter_upwards [labels _ calm] with τ ⟨pulls, fixed, g, near, mem, takes⟩
  have right : Pulls (𝛔 ∘ τ) := fun _ c => pulls (h.pulls.line h.unit c)
  filter_upwards [near mem P 𝛔 (𝛔 ∘ τ) ⟨h.pulls.line h.unit, right, (takes · |>.1), (takes · |>.2)⟩, eventually_countable_forall.2 fun k => cauchy k P _ right, bound P _ right,
    eventually_nef (Y := whole P) h.first,
    eventually_nef (Y := whole P) (pulls h.first), eventually_nef (Y := whole P) (pulls h.polar), eventually_nef (Y := whole P) h.base,
    eventually_nef (Y := whole P) (pulls h.base), eventually_nef (Y := whole P) h.long, eventually_nef (Y := whole P) h.factorPolynomialData.convex]
    with T calm cauchy bound h₁ h₂ h₃ z₁ z₂ z₃ pt fit u v N late long
  have N1 := one.trans late; have N0 := one_pos.trans_le N1
  have deep {Z} (k : b.Z - Z ∈ T.Nef) : T.H - N • Z ∈ T.Nef := by convert add_mem long (T.Nef.smul_mem N0.le k) using 1; module
  replace z₂ := deep (Z := s.Z ∘ 𝛔 ∘ τ) (fixed ▸ z₂)
  have tail {j c χ} (l : J ⌈N⌉₊ ≤ j) (t : T.IsTest (fun _ => True) c χ) (K) :
      N * |T.op (rename (· ∘ 𝛔 ∘ τ) (s.ζ.line V j)) χ K - T.op (rename (· ∘ 𝛔 ∘ τ) (s.ζ.line V (J ⌈N⌉₊))) χ K| ≤ e * (c * T.mass K) := by
    have := cauchy ⌈N⌉₊ fit R R1 (nef_trans R0 v h₃) _ le_rfl j l t (M := K) trivial
    have c0 := t.2; have m0 := T.mass_nonneg K
    rw [div_mul_cancel₀ _ (by positivity), map_sub, LinearMap.sub_apply, Pi.sub_apply] at this
    grw [this, ← (Nat.le_ceil N).trans (le_add_of_nonneg_right zero_le_one)]; exact le_of_eq (by field_simp)
  rw [show rename (· ∘ τ) (h.factorPolynomialData.θ (J ⌈N⌉₊)) = rename (· ∘ 𝛔 ∘ τ) (s.ζ.line V (J ⌈N⌉₊)) from MvPolynomial.rename_rename ..]
  refine ⟨fun c χ t K _ => ?_, ?_⟩
  · obtain ⟨j, k, l⟩ := (Eventually.and (bound fit R R1 (nef_trans R0 v h₂) N N1 z₂) (eventually_ge_atTop (J ⌈N⌉₊))).exists
    have c0 := t.2; have m0 := T.mass_nonneg K
    replace k : |T.op (rename (· ∘ 𝛔 ∘ τ) (s.ζ.line V j)) χ K| ≤ a * R ^ (m + 1) / N * c * T.mass K := by rw [Class.line, ← Class.pull_poly, Class.pull_pull]; exact k t trivial
    have := tail l t K
    grw [abs_sub_comm, ← abs_sub_abs_le_abs_sub, k, le, mul_comm B, h.big, small.1.le] at this
    grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos N0, ← big]
    field_simp at this; linarith
  filter_upwards [calm fit N late (by rintro _ (rfl | rfl); exacts [⟨nef_trans R0 u h₁, deep z₁⟩, ⟨nef_trans R0 v h₂, z₂⟩])
    ⟨add_mem (T.Nef.smul_mem (by positivity) T.nef) pt, by simpa [smul_sub, N0.ne'] using! T.Nef.smul_mem (inv_pos.2 N0).le (deep z₃)⟩,
    eventually_ge_atTop (J ⌈N⌉₊)] with j calm l χ K t
  have := tail l t K; have half := mul_le_mul_of_nonneg_right small.2.le (T.mass_nonneg K)
  replace calm := calm χ K t
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply] at calm ⊢
  unfold drift; split_ifs with same
  · subst same; exact this.trans (by push_cast; linarith [mul_nonneg ε0.le (T.mass_nonneg K)])
  exact ((mul_le_mul_of_nonneg_left (abs_sub_le ..) N0.le).trans ((mul_add ..).trans_le (add_le_add calm this))).trans (by
    change _ + C * T.mass (T.cone (A • (h.factorPolynomialData.υ ⊔ 0)) K) + _ ≤ _
    push_cast; linarith [mul_le_mul_of_nonneg_right more (T.mass_nonneg (T.cone (A • (h.factorPolynomialData.υ ⊔ 0)) K))])

theorem settles_spare (unit : υ ∈ units P) (big : pointNorm d ≤ b.B) (long : IsConvex (b.Z - υ ⊔ 0)) (fixed : ∀ᶠ τ in 𝓖, υ ∘ τ = υ) : (spare unit big long).HasPolynomialApproximation 𝓖 := by
  filter_upwards [eventually_ge_atTop b.B] with M le ε ε0
  refine ⟨fun _ => .X (υ ⊔ 0), fun _ => MvPolynomial.X_mem_supported.2 (Fibres.unit_div unit), 0, le_rfl, (eventually_ge_atTop 1).mono fun B one => fixed.mono fun τ e => ?_⟩
  filter_upwards [eventually_point unit big, eventually_nef (Y := whole P) long] with T point long fit _ _ N late z
  have N1 := one.trans late; have N0 := one_pos.trans_le N1
  rw [MvPolynomial.rename_X, show (υ ⊔ 0) ∘ τ = υ ⊔ 0 from congrArg (· ⊔ 0) e]
  refine ⟨fun c χ t K _ => ?_, .of_forall fun _ _ K _ => ?_⟩
  · have := t.2; have := T.mass_nonneg K
    grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos N0, ← le,
      (point fit N N1 (by convert add_mem z (T.Nef.smul_mem N0.le long) using 1; module) T.thick_top t).le trivial]
    exact le_of_eq (by field_simp)
  simpa [spare] using add_nonneg (mul_nonneg ε0.le (T.mass_nonneg K)) (mul_nonneg (show 0 ≤ drift τ * B by positivity) (T.mass_nonneg _))

end FormsAsCovers.Summit.Far.Scales
