import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.CommonCutoff

noncomputable section
namespace FormsAsCovers.Summit.Exact.Pure
open Filter Topology FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)
variable {P ι : Type} {z W u : P → ℝ}

section
variable {T : Sheaves P} {𝓘 : Filter ι} {F : ι → P → ℝ} {θ : ι → Tests.Poly P}

abbrev deeper (𝓘 : Filter ι) : Filter (ι × ℕ × ℝ) := 𝓘.curry (atTop.curry (𝓝[>] 0))

theorem deeper_pos : ∀ᶠ x in deeper 𝓘, ∀ M, 0 ≤ T.mass M + Near.slope T x.2.2 M z := .of_forall fun _ M => add_nonneg (T.mass_nonneg M) slope_nonneg

variable (T 𝓘 z W F θ) in
def IsSlight : Prop := ∀ ε > 0, ∀ᶠ x in deeper 𝓘, ∀ χ M, T.IsTest (fun _ => True) 1 χ → T.LiesOn (F x.1 ⊓ (W - (x.2.1 : ℝ) • z)) M →
  |T.op (θ x.1) χ M| ≤ ε * (T.mass M + Near.slope T x.2.2 M z)

theorem IsSlight.smul (h : IsSlight z W T 𝓘 F θ) {c : ι → ℝ} {B} (le : ∀ a, |c a| ≤ B) : IsSlight z W T 𝓘 F (c • θ) := fun ε p => by
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt p B
  filter_upwards [h η pη, deeper_pos (T := T) (z := z)] with x h pos χ M t on
  have := pos M
  grw [Pi.smul_apply', map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, h χ M t on, le, ← mul_assoc, small]

variable (T 𝓘 z W F) in
def slight : Submodule ℝ (ι → Tests.Poly P) where
  carrier := {θ | IsSlight z W T 𝓘 F θ}
  zero_mem' ε p := (deeper_pos (T := T) (z := z)).mono fun _ h _ M _ _ => by simpa using mul_nonneg p.le (h M)
  add_mem' a b ε p := by
    filter_upwards [a _ (half_pos p), b _ (half_pos p)] with x a b χ M t on
    rw [Pi.add_apply, map_add]; exact (norm_add_le_of_le (E := ℝ) (a χ M t on) (b χ M t on)).trans_eq (by ring)
  smul_mem' c _ h := IsSlight.smul h (c := fun _ => c) fun _ => le_rfl

theorem slight_smul (h : θ ∈ slight z W T 𝓘 F) {c : ι → ℝ} {B} (le : ∀ a, |c a| ≤ B) : (fun a => c a • θ a) ∈ slight z W T 𝓘 F := IsSlight.smul h le

theorem slight_mul (h : θ ∈ slight z W T 𝓘 F) (Q : Tests.Poly P) : (θ · * Q) ∈ slight z W T 𝓘 F := fun ε p => by
  obtain ⟨B, norm⟩ := exists_normLE (MvPolynomial.aeval T.log Q)
  have pB : 0 < |B| + 1 := by positivity
  filter_upwards [h _ (div_pos p pB)] with x h χ M t on
  have test : T.IsTest (fun _ => True) (B * 1) (T.op Q χ) := norm thick_top t
  have := h _ M ((test.smul (|B| + 1)⁻¹).of_le (by rw [abs_of_pos (inv_pos.2 pB), inv_mul_le_one₀ pB]; linarith [le_abs_self B])) on
  rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 pB), inv_mul_le_iff₀ pB, ← mul_assoc, mul_div_cancel₀ _ pB.ne'] at this
  rwa [map_mul]

theorem slight_cases (s : Set ι) (a : θ ∈ slight z W T (𝓘 ⊓ 𝓟 s) F) (b : θ ∈ slight z W T (𝓘 ⊓ 𝓟 sᶜ) F) : θ ∈ slight z W T 𝓘 F := fun ε p =>
  eventually_curry_iff.2 <| ((eventually_inf_principal.1 (eventually_curry_iff.1 (a ε p))).and (eventually_inf_principal.1 (eventually_curry_iff.1 (b ε p)))).mono fun _ h => by_cases h.1 h.2

theorem slight_congr {ξ} (h : ξ ∈ slight z W T 𝓘 F) (e : ∀ᶠ a in 𝓘, ∀ χ M, T.IsTest (fun _ => True) 1 χ → T.LiesOn (F a) M → T.op (θ a) χ M = T.op (ξ a) χ M) :
    θ ∈ slight z W T 𝓘 F := fun ε p => (h ε p).mp <| eventually_curry_iff.2 <| e.mono fun _ e => .of_forall fun _ h χ M t on =>
  e χ M t (on.mono fun _ _ => min_le_left ..) ▸ h χ M t on

variable [Divisors P]

theorem eventually_slight [Countable ι] (d : ∀ a, F a ∈ (whole P).Div) {ξ : ι → Tests.Poly P} (e : ∀ᶠ a in 𝓘, (whole P).toChow (F a) (θ a) = (whole P).toChow (F a) (ξ a)) :
    ∀ᶠ T in (whole P).rich, ξ ∈ slight z W T 𝓘 F → θ ∈ slight z W T 𝓘 F := by
  filter_upwards [eventually_countable_forall.2 fun a => eventually_imp_distrib_left.2 fun e => eventually_null (ζ := θ a - ξ a) (toChow_eq.1 e) (d a)] with T null h
  exact slight_congr h (e.mono fun a e χ M t on => sub_eq_zero.1 (by simpa using null a e (t.mono (by simp)) on))

end
variable [Divisors P]

variable (z W) in
structure Grid where
  J : ℕ → Type
  [finite : ∀ k, Fintype (J k)]
  F : Sigma J → P → ℝ
  div (a) : F a ∈ (whole P).Div
  le (a p) : F a p ≤ W p - a.1 * z p
  cover (k : ℕ) (p) : 0 < W p → ∃ j, W p - k * z p ≤ F ⟨k, j⟩ p

attribute [instance] Grid.finite

def clip (x : ℝ) : ℝ := max (min x 1) (-1)

theorem abs_clip_le_one (x) : |clip x| ≤ 1 := by unfold clip; grind

theorem clip_eq_self₂ {x} (h : |x| ≤ 1) : clip x = x := by unfold clip; grind

theorem lipschitzWith_one_clip₃ : LipschitzWith 1 clip := (LipschitzWith.id.min_const _).max_const _

namespace Grid
variable (G : Grid z W)

def fine : Filter (Sigma G.J) := comap Sigma.fst atTop

def Narrows (u : P → ℝ) : Prop := ∀ r > 0, ∀ᶠ a in G.fine, ∀ p q, 0 < G.F a p → 0 < G.F a q → |clip (u p / W p) - clip (u q / W q)| ≤ r

theorem deep (pz : 0 ≤ z) (l : ℝ) : ∀ᶠ a in G.fine, ∀ p, 0 < G.F a p → G.F a p ≤ W p ∧ l * z p < W p :=
  ((tendsto_natCast_atTop_atTop.eventually_ge_atTop l).comap _).mono fun a le p pos => by
    constructor <;> nlinarith [G.le a p, show 0 ≤ z p from pz p, a.1.cast_nonneg (α := ℝ)]

end Grid

theorem exists_narrows (dz : z ∈ (whole P).Div) (pz : 0 ≤ z) (dW : W ∈ (whole P).Div) {s : Set (P → ℝ)} (count : s.Countable) (d : s ⊆ (whole P).Div) :
    ∃ G : Grid z W, ∀ u ∈ s, G.Narrows u := by
  obtain ⟨u, e⟩ := (count.insert 0).exists_eq_range (by simp)
  have du i : u i ∈ (whole P).Div := Set.insert_subset (zero_mem _) d (e ▸ Set.mem_range_self i)
  choose J _ F h cover using fun k : ℕ => exists_grid (u := fun i : Fin k => u i ⊓ W ⊔ -W) dW (fun i => Space.sup_div (Space.inf_div (du i) dW) (neg_mem dW))
    (fun _ _ pos => abs_le.2 ⟨le_max_right .., max_le (min_le_right ..) (neg_le_self pos.le)⟩) (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨J, fun a => F a.1 a.2 ⊓ (W - (a.1 : ℝ) • z), fun a => Space.inf_div (h ..).1 (sub_mem dW (Submodule.smul_mem _ _ dz)), fun _ _ => min_le_right .., fun k p pos =>
    (cover k p pos).imp fun j le => le_min ((sub_le_self _ (mul_nonneg k.cast_nonneg (pz p))).trans le) le_rfl⟩, fun v m r pr => ?_⟩
  obtain ⟨i, rfl⟩ : v ∈ Set.range u := e ▸ Set.mem_insert_of_mem _ m
  refine (((eventually_gt_atTop i).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pr)).comap _).mono fun a ⟨lt, small⟩ p q x y => ?_
  have eq p (x : 0 < min (F a.1 a.2 p) (W p - a.1 * z p)) : clip (u i p / W p) = max (min (u i p) (W p)) (-W p) / W p := by
    have pos : 0 < W p := (lt_min_iff.1 x).2.trans_le (sub_le_self _ (mul_nonneg a.1.cast_nonneg (pz p)))
    rw [← max_div_div_right pos.le, ← min_div_div_right pos.le, neg_div, div_self pos.ne', clip]
  rw [eq p x, eq q y]; exact ((h ..).2 ⟨i, lt⟩ (lt_min_iff.1 x).1 (lt_min_iff.1 y).1).le.trans small

end FormsAsCovers.Summit.Exact.Pure
