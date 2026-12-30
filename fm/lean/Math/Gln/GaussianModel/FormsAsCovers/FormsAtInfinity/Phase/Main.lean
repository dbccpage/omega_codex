import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.PhaseOnLeaf
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.AlmostEveryPlace

namespace FormsAsCovers.Infinity.Phase
open Grand.Limit hiding Tame
open FormsAsCovers.Graph Set Filter Topology Patch
open Complex (I normSq)

section
open Patch.Fn
variable {d k : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} {Z : Sheet k A} {i j : Fin k} (X : Z.Affine i j)
  {a b x : P → ℝ} {W : P → ℂ} {δ : ℝ} (h : Z.IsBase a b) (det : X.Determines b) (dim : d = 2 * k - 1) (eδ : Z.δ = 20 * δ)
include h det dim eδ

theorem almost_of_volume (v : IsLimitOfFlatFunctions X.region x) (vol : ∀ (u : Fn A), ∀ η > 0, (∀ p, 0 ≤ u p) →
    (∀ p, u p ≠ 0 → p ∈ Z.S ∧ offset (Z.pt p) ≤ δ ∧ ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖ ∧ ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖ ∧
      η ≤ normSq (Z.u i j p) ∧ η ≤ |x p|) → deg (kl u * kl X.s * X.Ω) = 0) :
    ∀ᶠ p in almost P, p ∈ Z.S → offset (Z.pt p) < δ → ‖(Z.pt p).2.1‖ ≤ ‖(Z.pt p).2.1 i‖ → ‖(Z.pt p).2.2‖ ≤ ‖(Z.pt p).2.2 j‖ → x p = 0 := by
  have pδ : 0 < δ := by linarith [Z.δ_pos]
  let o (a b : Fin k) : ℂ := if a = b then 1 else 0
  have off (p) {r : ℝ} (pr : 0 ≤ r) : offset (Z.pt p) ≤ r ↔ (∀ a b, ‖(Z.pt p).1 a b - o a b‖ ≤ r) ∧ ∀ a b, ‖Z.u a b p‖ ≤ r := by
    simp only [offset, Prod.dist_eq, max_le_iff, dist_pi_le_iff pr, Pi.zero_apply, dist_zero_right]
    simp only [dist_eq_norm, pi_norm_le_iff_of_nonneg pr]; rfl
  have disc {φ : P → ℂ} (m : (fun p => normSq (φ p)) ∈ AgreeingOnSubalgebra (⊤ : Subalgebra ℝ (Fn A)) {p | 0 < X.χ p}) {r : ℝ} (pr : 0 < r) :
      ∃ f : Fn A, ∀ p, 0 < X.χ p → (0 < f p ↔ ‖φ p‖ < r) := m.elim fun f e =>
    ⟨C (r ^ 2) - f, fun p l => by rw [Fn.sub_apply, e.2 p l]; simp [← Complex.sq_norm, sq_lt_sq₀, pr.le]⟩
  have r (a b) := on_normSq (B := (⊤ : Subalgebra ℝ (Fn A))) (S := {p | 0 < X.χ p}) (φ := fun p => Z.u a b p / Z.u i j p)
    ⟨⟨_, trivial, fun _ l => (X.r_eq l a b).1⟩, _, trivial, fun _ l => (X.r_eq l a b).2⟩
  choose f₁ h₁ using fun a b => disc (φ := fun p => (Z.pt p).1 a b - o a b) (on_normSq ⟨⟨X.ga a b - C (o a b).re, trivial,
    fun _ l => by simp [X.g_eq l]⟩, X.gb a b - C (o a b).im, trivial, fun _ l => by simp [X.g_eq l]⟩) pδ
  choose f₂ h₂ using fun a b => disc (φ := Z.u a b) (on_congr (mul_mem (r a b) ⟨X.s, trivial, fun _ => X.s_eq⟩) le_rfl fun _ l => by simp [X.mem l]) pδ
  choose f₃ h₃ using fun a b => disc (r a b) (r := 1.1) (by norm_num)
  choose F _ near using fun m : ℕ => v.flat (1 / (m + 1)) (by positivity)
  choose G hG using fun m : ℕ => exists_fn_eq_clip_div_fib (A := A) .majorant m.cast_nonneg
  let κ (m : ℕ) : Fn A := X.χ.pos * ((∏ a, ∏ b, (f₁ a b).pos * ((f₂ a b).pos * (f₃ a b).pos)) *
    ((X.s - C (1 / (m + 1))).pos * ((F m ^ 2 - C ((2 * (1 / (m + 1))) ^ 2)).pos * (C m - G m).pos)))
  have prod (f : Fin k → Fn A) (p : P) : (∏ a, f a) p = ∏ a, f a p := map_prod (ev p) ..
  have supp (m : ℕ) (p) : κ m p ≠ 0 ↔ 0 < X.χ p ∧ (∀ a b, 0 < f₁ a b p ∧ 0 < f₂ a b p ∧ 0 < f₃ a b p) ∧ 1 / (m + 1) < X.s p ∧
      (2 * (1 / (m + 1))) ^ 2 < F m p ^ 2 ∧ G m p < m := by
    simp only [κ, mul_apply, prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    simp only [pos_apply, Ne, max_eq_right_iff, not_le, Fn.sub_apply, sub_pos, C_apply, Fn.pow_apply]
  have one {p} (m : p ∈ Z.S) (a : offset (Z.pt p) ≤ δ) (b : ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖) (c : ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖) :
      X.region.cut p = 1 := (ramp_nonneg_le_one_spec _ p).2.2.2 <| by
    simp; linarith [X.one m (by linarith) (by linarith [norm_nonneg ((Z.pt p).2.1 i)]) (by linarith [norm_nonneg ((Z.pt p).2.2 j)])]
  have (m : ℕ) : ∀ᶠ p in Graph.almost P, fib A p * κ m p ≤ 0 := by
    have nn (p) : 0 ≤ κ m p := by simp only [κ, mul_apply, prod, pos_apply]; positivity
    have inner (p) (ne : κ m p ≠ 0) : p ∈ Z.S ∧ offset (Z.pt p) ≤ δ ∧ ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖ ∧ ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖ := by
      obtain ⟨l, all, -⟩ := (supp m p).1 ne
      simp only [h₁ _ _ p l, h₂ _ _ p l, h₃ _ _ p l] at all
      obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 (X.mem l).2
      refine ⟨(X.mem l).1, (off p pδ.le).2 ⟨fun a b => (all a b).1.le, fun a b => (all a b).2.1.le⟩,
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (div_le_iff₀ (norm_pos_iff.2 n₁)).1 ?_,
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => (div_le_iff₀ (norm_pos_iff.2 n₂)).1 ?_⟩
      · simpa [Sheet.u, mul_div_mul_right _ _ n₂] using (all a j).2.2.le
      · simpa [Sheet.u, mul_div_mul_left _ _ n₁] using (all i b).2.2.le
    replace one (p ne) := have ⟨a, b, c, d⟩ := inner p ne; one a b c d
    have pη : (0 : ℝ) < 1 / (m + 1) := by positivity
    refine X.almost_eq_zero h det dim (N := m) ⟨nn, _, pη, fun p ne => ⟨by simp [one p ne], ((supp m p).1 ne).2.2.1.le⟩⟩ (fun p ne => ⟨one p ne, ?_⟩)
      (vol _ _ pη nn fun p ne => ?_)
    · have := ((supp m p).1 ne).2.2.2.2
      rw [hG, clip] at this
      exact (div_le_iff₀ (Z.pos (inner p ne).1)).1 ((min_lt_iff.1 (max_lt_iff.1 this).2).resolve_right (lt_irrefl _)).le
    obtain ⟨a₁, a₂, a₃, a₄⟩ := inner p ne
    obtain ⟨l, -, b₁, b₂, -⟩ := (supp m p).1 ne
    refine ⟨a₁, a₂, a₃, a₄, b₁.le.trans (X.s_eq l).le, ?_⟩
    have := (abs_sub_abs_le_abs_sub ..).trans ((abs_sub_comm ..).trans_le (near m p (one p ne)))
    linarith [lt_of_abs_lt (sq_lt_sq.1 b₂)]
  filter_upwards [eventually_countable_forall.2 this] with p H m lt l₁ l₂
  by_contra ne
  replace one := one m lt.le (by linarith [norm_nonneg ((Z.pt p).2.1 i)]) (by linarith [norm_nonneg ((Z.pt p).2.2 j)])
  have l : 0 < X.χ p := X.pos (by simp [one])
  have px := abs_pos.2 ne
  have T := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, n₁, n₂, n₃⟩ := ((T.eventually_lt_const ((Complex.normSq_pos.2 (X.mem l).2).trans_eq (X.s_eq l).symm)).and
    ((T.eventually_lt_const (div_pos px three_pos)).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop |majorant p / fib A p|))).exists
  obtain ⟨g, u⟩ := (off p dist_nonneg).1 le_rfl
  refine (supp n p).2 ⟨l, fun a b => ⟨(h₁ a b p l).2 ((g a b).trans_lt lt), (h₂ a b p l).2 ((u a b).trans_lt lt), (h₃ a b p l).2 ?_⟩, n₁,
    sq_lt_sq.2 ?_, by rw [hG, clamp_eq_self_of_abs_le n₃.le]; exact lt_of_abs_lt n₃⟩
    ((nonpos_of_mul_nonpos_right (H n) (Z.pos m)).antisymm (by simp only [κ, mul_apply, prod, pos_apply]; positivity))
  · rw [norm_div]
    exact (div_le_one_of_le₀ ((norm_mul_le_of_le ((norm_le_pi_norm _ a).trans l₁) ((norm_le_pi_norm _ b).trans l₂)).trans (norm_mul ..).ge)
      (norm_nonneg _)).trans_lt (by norm_num)
  · rw [abs_of_pos (by positivity)]; linarith [(abs_sub_abs_le_abs_sub ..).trans (near n p one)]

theorem IsPhase.almost (w : IsPhase Z W) : ∀ᶠ p in Graph.almost P, p ∈ Z.S → offset (Z.pt p) < δ → ‖(Z.pt p).2.1‖ ≤ ‖(Z.pt p).2.1 i‖ →
    ‖(Z.pt p).2.2‖ ≤ ‖(Z.pt p).2.2 j‖ → detAt (Z.pt p) ^ 4 = W p := by
  have big {p} (m : p ∈ Z.S) : 4⁻¹ ≤ normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) := by
    grw [← Complex.normSq_nonneg (detSigma _), ← Complex.sq_norm, ← Z.label m]; norm_num
  have key {γ : ℂ} (o : ‖γ‖ = 1) := almost_of_volume X h det dim eδ (w.vanishes X o) fun u η pη nn sub =>
    w.volume_eq_zero X eδ u (min η ((η / 1024) ^ 2)) (by positivity) nn fun p ne => by
      obtain ⟨m, a, b, c, e, l⟩ := sub p ne
      refine ⟨m, a, b, c, min_le_of_left_le e, min_le_of_right_le ?_⟩
      rw [abs_div, abs_pow, abs_of_nonneg (le_trans (by simp) (big m))] at l
      grw [← big m, Complex.abs_re_le_norm, norm_mul, o] at l
      rw [← Complex.sq_norm]; gcongr; norm_num at l; linarith
  filter_upwards [key norm_one, key Complex.norm_I] with p x y m a b c
  have ne := pow_ne_zero 5 (lt_of_lt_of_le (show (0 : ℝ) < 4⁻¹ by simp) (big m)).ne'
  replace x := (div_eq_zero_iff.1 (x m a b c)).resolve_right ne
  replace y := (div_eq_zero_iff.1 (y m a b c)).resolve_right ne
  rw [one_mul] at x
  rw [Complex.I_mul_re, neg_eq_zero] at y
  exact sub_eq_zero.1 (Complex.ext x y)

end

open Grand NumberField
open FormsAsCovers.Tube (view)
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem almost_phase (rank : 2 ≤ frank n) (K : Complexify n (frank n)) (K' : Complexify (base n) 1) : ∃ r > 0,
    ∀ {P : Type} [PairPlaces n P] [TopologicalSpace P] [DiscreteTopology P] {A : units P}, fib A = pole → ∀ (Z : Sheet (frank n) A) {M y} (q : P → Point 1),
      (∀ p ∈ Z.S, (OnLeaf K (view (pair p).chain 1) M y (Z.pt p) ∧ offset (Z.pt p) ≤ r) ∧ OnBase K' p (q p)) →
      (∀ p ∈ Z.S, ‖(q p).1 0 0‖ = ‖detAt (Z.pt p)‖) → ∀ δ₀ : Circle, AgreesFar Z (fun p => δ₀ * (q p).1 0 0 ^ 4) →
      ∀ᶠ p in almost P, p ∈ Z.S → offset (Z.pt p) < Z.δ / 20 → detAt (Z.pt p) ^ 4 = δ₀ * (q p).1 0 0 ^ 4 := by
  refine (exists_isBase rank K K').imp fun r ⟨pr, base⟩ => ⟨pr, fun {P _ _ _ A} hA Z M y q on modulus δ₀ far => ?_⟩
  have h := base hA Z q on
  have z (p : P) : (view (pair p).det 1).z = fib A p := by rw [Tube.view_z, z_eq_of_fieldAnomaly (pair p).first, hA]
  have w : IsPhase Z fun p => δ₀ * (q p).1 0 0 ^ 4 := by
    refine ⟨fun m => by simp [modulus _ m], fun γ ε pε => ?_, far⟩
    obtain ⟨φ, a, c, bump, zero, near⟩ := exists_sectorialHarmonic (γ * δ₀) pε
    refine ⟨_, add_mem (Submodule.smul_mem _ a ((hasUnits_views P).2.unit (Test.cell (K'.schwartz bump) 0 1))) (Submodule.smul_mem _ c A.2), fun p m => ?_⟩
    obtain ⟨-, b, hb, r⟩ := on p m
    have pos := Z.pos m
    have e : (view (pair p).det 1).G (Test.cell (K'.schwartz bump) 0 1) = fib A p * cellGreen 1 0 φ (q p) := by
      rw [← z]; simpa [← Pi.zero_def] using (r.green_eq hb bump zero one_ne_zero 0).2
    refine le_of_eq_of_le ?_ (near (q p) (by simpa [funext_iff] using (r.tame hb).p_ne) ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, ← show fib A p = A.1 p from max_eq_left (le_of_lt (by simpa [fib] using pos)),
        sectorialHarmonic, h.length m, mul_assoc γ]
      congr 2; field_simp
    · grw [h.length m, ← Complex.normSq_nonneg (detSigma _), ← Complex.sq_norm, ← Z.label m]; norm_num
  have : NeZero (frank n) := ⟨by omega⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    have X : Z.Affine i j := Classical.arbitrary _
    w.almost X h (X.determines hA (fun p m => ⟨(on p m).1.1, (on p m).2⟩) h) rfl (δ := Z.δ / 20) (by ring)] with p H m l
  have top (v : Vec (frank n)) : ∃ i, ‖v‖ ≤ ‖v i‖ := (Finite.exists_max (‖v ·‖)).imp fun _ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  exact H _ _ m l (top _).choose_spec (top _).choose_spec

end FormsAsCovers.Infinity.Phase
