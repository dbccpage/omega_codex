import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.FiniteDifferences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.ContinuousForms

noncomputable section
namespace FormsAsCovers.Summit.Exact.Steady
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open FormsAsCovers.Infinity.True.Single
open Polar (move)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P] {m N l : ℕ} {F : Setup (whole P)} {Z H : (whole P).Convex} {ρ σ : Y → P} {ζ θ ξ θ' ξ' : Tests.Poly P} {a b c d y₀ η R δ ε : ℝ} {u v τ V W D : P → ℝ}

theorem norm_scale {l} (i : θ ∈ F.polys) : ‖(long N (big F Z H) Z).cls l θ‖ ≤ ‖(long N F Z).cls l θ‖ :=
  (congrArg (fun F : Setup _ => ‖F.cls l θ‖) (show long N (big F Z H) Z = big (long N F Z) Z H by dsimp only [big, long]; congr 2; abel)).trans_le (norm_big (polys_long i))

namespace Twin
variable {U : Ultrafilter Y}

def Scales (B : Twin (big F Z H) U ρ σ) (N : ℕ) : Prop := ∃ B' : Twin (long N (big F Z H) Z) U ρ σ, B'.Close = B.Close

variable {B : Twin (big F Z H) U ρ σ}

theorem Scales.of_norm (h : B.Scales N) (i : θ ∈ F.polys) (j : ξ ∈ F.polys)
    (le : ‖(long N F Z).cls (F.near F.z (U.map ρ)) θ‖ + ‖(long N F Z).cls (F.near F.z (U.map σ)) ξ‖ ≤ a) : B.Close θ ξ a :=
  let ⟨B', e⟩ := h; e ▸ B'.of_norm (polys_long (polys_big i)) (polys_long (polys_big j)) ((add_le_add (norm_scale i) (norm_scale j)).trans le)

theorem Scales.exists_mul (h : B.Scales N) (i : u ∈ F.Tame) (j : v ∈ F.Tame) (x : ‖(long N F Z).cls (F.near F.z (U.map ρ)) (X u)‖ ≤ c)
    (y : ‖(long N F Z).cls (F.near F.z (U.map σ)) (X v)‖ ≤ c) {S S'} (s : S ∈ F.near F.z (U.map ρ)) (s' : S' ∈ F.near F.z (U.map σ)) (eq : ∀ y, ρ y ∈ S → σ y ∈ S' → u (ρ y) = v (σ y)) :
    ∃ B' : Twin (big F Z H) U ρ σ, ∀ {θ ξ a}, B'.Close θ ξ a → B.Close (X u * θ) (X v * ξ) (c * a) := by
  obtain ⟨B', e⟩ := h
  have pc := (norm_nonneg _).trans x
  have mem {u θ} (i : u ∈ F.Tame) (m : θ ∈ (big F Z H).polys) := polys_long (N := N) (Z := Z) (mul_mem (polys_big (X_mem i)) m)
  have norm {u θ l} (i : u ∈ F.Tame) (x : ‖(long N F Z).cls l (X u)‖ ≤ c) (m : θ ∈ (big F Z H).polys) : ‖(long N (big F Z H) Z).cls l (X u * θ)‖ ≤ c * ‖(big F Z H).cls l θ‖ := by
    rw [map_mul]; exact norm_mul_le_of_le ((norm_scale (X_mem i)).trans x) (norm_long m)
  refine ⟨⟨B.z, B.pos, fun θ ξ a => B.Close (X u * θ) (X v * ξ) (c * a), fun a b le => ?_, fun r k => ?_, fun m => ?_, fun m => ?_, fun p dom e k => ?_, ?_⟩, id⟩
  · rw [mul_add, mul_add]; exact B.add a b (by grw [← mul_add, le])
  · rw [mul_smul_comm, mul_smul_comm, mul_left_comm]; exact B.smul r k
  · rw [mul_zero, ← e]; exact B'.mono (B'.left (mem i m)) (norm i x m)
  · rw [mul_zero, ← e]; exact B'.mono (B'.right (mem j m)) (norm j y m)
  · rw [mul_left_comm (X u), mul_left_comm (X v), mul_left_comm c]; exact B.mul p dom e k
  intro ι _ a b T T' q t t' k
  have := B.same (u := (Option.elim · u a)) (v := (Option.elim · v b)) (X none * rename some q) (inter_mem s t) (inter_mem s' t')
    (Option.rec ⟨tame_div i, tame_div j, 0, zero_mem _, 0, zero_mem _, fun y p q => congrArg (· + 0) (eq y p.1 q.1)⟩ fun i =>
      let ⟨d, e, a, x, b, y, k⟩ := k i; ⟨d, e, a, x, b, y, fun y p q => k y p.2 q.2⟩)
  rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_rename, MvPolynomial.rename_rename] at this
  exact B.mono this (mul_zero c).ge

end Twin

variable {A : Norm.Atlas (m + 2) F.toFibre} {ω : Point (m + 2) → Jet (m + 2)} {Δ : ℂ → Point (m + 2) → Jet (m + 2)} {g : F.coords} {x : Point (m + 2)}

theorem Has.mono {w U} (h : Has (m + 1) A θ w δ U) (le : δ ≤ ε) : Has (m + 1) A θ w ε U := fun y i c => (h y i c).imp fun _ => .imp_right (·.of_le le)

theorem exists_has {b} {U : Ultrafilter P} (h : IsPart A V ω (Δ b) b) (central : Central A V) (pε : 0 < ε) (pos : ∀ᶠ p in U, 0 < F.z p) (on : ∀ᶠ p in U, 0 < V p) :
    ∃ θ, Has (m + 1) A θ (Δ b · |>.1) ε U := by
  let β : ContDiffBump b := ⟨‖b‖ + 4, ‖b‖ + 5, by positivity, by linarith⟩
  have one x (i : x ∈ A.points V) := β.eventuallyEq_one_of_mem_ball (x := detAt x) (mem_ball_iff_norm.2 (show _ < ‖b‖ + 4 by linarith [norm_sub_le (detAt x) b, (central x i).1]))
  obtain ⟨G, -, close⟩ := h.green β central (fun x i => (one x i).mono fun _ e => e.trans (one x i).self_of_nhds.symm) ε pε
  refine ⟨frozen U G, fun y i conv => ?_⟩
  obtain ⟨w, present, near⟩ := close y (conv.mem_points i on)
  exact ⟨_, hasForm_frozen conv i pos present, by simpa [jet, (one y (conv.mem_points i on)).self_of_nhds] using near.1⟩

variable (A V W D ω g l ε ζ θ) in
structure IsValue (U : Ultrafilter P) : Prop where
  level : Level F W l U
  on : ∀ᶠ p in U, 0 < V p
  here : F.z * g.1 =ᶠ[F.near F.z U] D
  value : Has (m + 1) A θ (ω · |>.1) ε U
  green : ∀ x ∈ A.Ω, A.Converges U x → ∃ (G : List (Norm.Term F (m + 1))) (w : _), A.Presents x G w ∧ A.JetLE x (m + 1) (ω x - jet w x) ε ∧
    ∀ d : F.coords, F.z * d.1 =ᶠ[F.near F.z U] D → F.cls (F.near F.z U) ζ = F.cls (F.near F.z U) (poly d G)

variable (slender : IsSlender A.At F.z τ V W y₀ η) (fit : True.Fit A y₀) (one : y₀ ≤ 1) (narrow : IsNarrow A Z.1) (base : OnBase Z g R) (tame : D ∈ F.Tame) (expands : Expands A ω Δ)
include slender fit one narrow base tame expands

theorem exists_products : ∃ C : ℝ, ∀ {δ ε : ℝ} {l ζ θ U x L} {s : Fin 4 → ℂ} {ξ : Fin 4 → _} (N : ℕ), 0 < δ → δ ≤ 2⁻¹ → ζ ∈ F.polys → IsValue l ζ θ ε V W D A ω g U → A.Converges U x → x ∈ A.Ω →
    Complex.exp L = detAt x → (∀ j, ‖s j - L - δ * node j‖ ≤ δ ^ 3) → (∀ j, Has (m + 1) A (ξ j) (Δ (s j).exp · |>.1) (δ ^ 3) U) → ∃ u : Fin 4 → P → ℝ,
      (∀ j, u j ∈ F.Tame ∧ ‖(long N F Z).cls (F.near F.z U) (X (u j))‖ ≤ 60 * R * largeScaleNormConstant F Z / (N + 1) ∧
        ∀ᶠ p in F.near F.z U, ∃ y, A.At p y ∧ u j p = D p * bell (δ * node j) (detAt y / detAt x - 1)) ∧
      ζ - X D * θ - (4 * δ ^ 2)⁻¹ • ∑ j, X (u j) * ξ j ∈ F.polys ∧
      ‖(long N F Z).cls (F.near F.z U) (ζ - X D * θ - (4 * δ ^ 2)⁻¹ • ∑ j, X (u j) * ξ j)‖ ≤ (ε + ε) * (R * linearApproxConst m F) + δ * C * (60 * R * largeScaleNormConstant F Z / (N + 1)) := by
  obtain ⟨⟨C, expands⟩, _, low⟩ := And.intro (Eventually.exists expands) (slender.exists_low fit one).exists
  refine ⟨(72 * C + 1) * rate F ^ (m + 1), fun {δ ε l ζ θ U x L s ξ} N pδ half mem h conv i eL near has => ?_⟩
  obtain ⟨t, beside, -⟩ := low conv i h.level h.on
  obtain ⟨y, same, taylor⟩ := expands beside
  replace beside := beside.same fit same; replace conv := converges_same conv same; replace i := beside.mem
  rw [← same.base.1] at eL ⊢
  obtain ⟨⟨G, w, present, close, eq⟩, v, form, size⟩ := And.intro (h.green y i conv) (h.value y i conv)
  obtain ⟨f, good, le⟩ := exists_expansion conv beside h.level.pos narrow base N (ξ := ξ) taylor pδ half present close form size fun j =>
    ⟨s j - L, (has j y i conv).imp fun _ k => ⟨near j, by simpa only [← eL, ← Complex.exp_add, add_sub_cancel] using k⟩⟩
  have rest {ζ u} (a : ζ ∈ F.polys) (b : u ∈ F.Tame) : ζ - X u * θ - (4 * δ ^ 2)⁻¹ • ∑ j, X (F.z * (g * f j).1) * ξ j ∈ F.polys :=
    sub_mem (sub_mem a (mul_mem (X_mem b) form.mem)) (Subalgebra.smul_mem _ (sum_mem fun j _ => mul_mem (X_mem (g * f j).2.one) (has j y i conv).choose_spec.1.mem) _)
  refine ⟨fun j => F.z * (g * f j).1, fun j => ⟨(g * f j).2.one, (good j).2, ?_⟩, rest mem tame,
    (congrArg _ (cls_long (rest mem tame) (rest (poly_mem g G) g.2.one) (by simp only [map_sub, map_mul (F.cls _), eq g h.here, Near.Arch.cls_congr h.here g.2.one tame]))).trans_le le⟩
  filter_upwards [h.here, Around.near (A := A) (Q := fun p => ∃ v, A.At p v ∧ (f j).1 p = (bellAt y (δ * node j)).1 v) (Eventually.mono (good j).1 fun v e p a => ⟨v, a, e p a⟩) conv i] with p e ⟨v, a, k⟩
  exact ⟨v, a, by rw [← bellAt_apply (A.ne i).2.2, ← k, ← e]; exact (mul_assoc ..).symm⟩

theorem eventually_rest (domain : A.Ω = Polar.domain _ y₀) (uniform : IsUniform A) (unique : ∀ {p x y}, A.At p x → A.At p y → detAt y = detAt x) (parts : ∀ b ≠ 0, IsPart A V ω (Δ b) b)
    (pa : 0 < a) : ∀ᶠ h in 𝓝 1, ∀ {Y} {U : Ultrafilter Y} {ρ σ} {B : Twin (big F Z H) U ρ σ} {N ε x l ζ θ ξ}, B.Scales N → Carries A ρ σ h → A.Converges (U.map ρ) x → x ∈ A.Ω →
      D ∘ σ = D ∘ ρ → ζ ∈ F.polys → IsValue l ζ θ ε V W D A ω g (U.map ρ) → IsValue l ζ ξ ε V W D A ω g (U.map σ) →
        B.Close (ζ - X D * θ) (ζ - X D * ξ) (a / (N + 1) + 4 * ε * (R * linearApproxConst m F)) := by
  obtain ⟨C, products⟩ := exists_products slender fit one narrow base tame expands
  obtain ⟨δ, pδ, half, small⟩ := ((eventually_le_nhds (inv_pos.2 two_pos)).and
    ((Continuous.tendsto' (f := fun δ : ℝ => δ * (2 * C + 4 * rate F ^ (m + 1)) * (60 * R * largeScaleNormConstant F Z)) (by fun_prop) 0 0 (by simp)).eventually_le_const pa)).exists_gt
  have cube := pow_pos pδ 3
  obtain ⟨net, -, fin, cover⟩ := (isCompact_closedBall (0 : ℂ) 6).finite_cover_balls (half_pos cube)
  replace parts (s : ℂ) := parts _ s.exp_ne_zero
  choose S decay using fun s => (parts s).decay _ cube
  filter_upwards [eventually_slight, (((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp (continuous_id.matrix_det.tendsto' (1 : Matrix (Fin (m + 2)) _ ℂ) 1 Matrix.det_one)).norm).eventually_le_const
      (u := δ ^ 3 / 2) (by simpa), fin.eventually_all.2 fun s _ => eventually_close (m := m + 1) (Z := Z) (H := H) fit domain uniform (parts s).continuous ((m + 2 : ℕ) * S s) cube]
    with h slight (det : ‖h.det.log‖ ≤ _) close Y U ρ σ B N ε x l ζ θ ξ scales carries conv i eD mem v w
  obtain ⟨_, low⟩ := (slender.exists_low fit one).exists
  obtain ⟨_, beside, -⟩ := low conv i v.level v.on
  choose s among near using fun j => Set.mem_iUnion₂.1 (cover (a := (detAt x).log + δ * node j) (mem_closedBall_zero_iff.2 (by
    grw [norm_add_le, norm_node pδ.le, Complex.norm_le_abs_re_add_abs_im, Complex.log_re, Complex.log_im, beside.det, Complex.abs_arg_le_pi, Real.pi_le_four]; linarith)))
  replace near j : ‖s j - (detAt x).log - δ * node j‖ ≤ δ ^ 3 / 2 := by rw [sub_sub]; exact (mem_ball_iff_norm'.1 (near j)).le
  have central := central_of_slender slender fit one fun _ => id
  choose Q has using fun j => exists_has (parts (s j)) central cube v.level.pos v.on
  choose Q' has' using fun j => exists_has (parts (s j)) central cube w.level.pos w.on
  have moved (x : Point (m + 2)) : detAt (move h 1 x) = h.det * detAt x := by simp [detAt, Infinity.Exact.move_fst]
  obtain ⟨u, good, m₁, n₁⟩ := products N pδ half mem v conv i (Complex.exp_log (A.ne i).2.2) (fun j => (near j).trans (half_le_self cube.le)) has
  obtain ⟨u', good', m₂, n₂⟩ := products (L := h.det.log + (detAt x).log) N pδ half mem w (carries.converges conv) (domain ▸ move_mem slight.unit (domain ▸ i))
    (by rw [Complex.exp_add, Complex.exp_log (A.ne i).2.2, Complex.exp_log slight.unit.ne_zero, moved])
    (fun j => le_of_eq_of_le (congrArg _ (by ring)) ((norm_sub_le_of_le (near j) det).trans_eq (add_halves _))) has'
  have each j : B.Close (X (u j) * Q j) (X (u' j) * Q' j) (60 * R * largeScaleNormConstant F Z / (N + 1) * (4 * δ ^ 3 * rate F ^ (m + 1))) := by
    obtain ⟨B', k⟩ := scales.exists_mul (good j).1 (good' j).1 (good j).2.1 (good' j).2.1 (good j).2.2 (good' j).2.2 fun y ⟨p, a, e⟩ ⟨q, b, e'⟩ => by
      rw [e, e', unique (carries y p a) b, moved, moved, mul_div_mul_left _ _ slight.unit.ne_zero, show D (σ y) = D (ρ y) from congrFun eD y]
    refine k (close _ (among j) B' carries conv i (has j) (has' j) ?_)
    obtain ⟨_, other, -⟩ := low (carries.converges conv) (domain ▸ move_mem slight.unit (domain ▸ i)) w.level w.on
    rintro _ (rfl | rfl) <;> exact (decay (s j) ‹_›).imp fun _ => .imp_right (.imp_left within_of_modest)
  have := B.add (B.smul (4 * δ ^ 2)⁻¹ (show B.Close (∑ j, X (u j) * Q j) (∑ j, X (u' j) * Q' j) _ by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; exact B.add (B.add (B.add (each 0) (each 1) le_rfl) (each 2) le_rfl) (each 3) le_rfl)) (scales.of_norm m₁ m₂ (add_le_add n₁ n₂)) le_rfl
  rw [add_sub_cancel, add_sub_cancel] at this
  exact B.mono this (by grw [← small, abs_of_pos (by positivity)]; apply le_of_eq; field_simp; ring)

end FormsAsCovers.Summit.Exact.Steady
