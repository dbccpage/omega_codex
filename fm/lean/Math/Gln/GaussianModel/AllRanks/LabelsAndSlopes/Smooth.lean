import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Product
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Grand.Label
open Limit
variable {P 𝕜 X : Type} [Divisors P] [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} {R M : ι → ℝ} {E : ι → P → ℝ}

theorem boundedTame_of_tangent {A : Type} [Fintype A] {x : A → ι → P → ℝ} {f : ι → P → ℝ} (c : A → ι → P → ℝ) (hE : BoundedTame R E)
    (h0 : ∀ i p, 0 ≤ E i p) (t : ∀ a, BoundedTame R fun i p => x a i p * E i p) (bx : ∀ a, Bounded (fun k : ι × P => R k.1) fun k => x a k.1 k.2)
    (bc : ∀ a, Bounded (fun k : ι × P => R k.1) fun k => c a k.1 k.2) (bf : Bounded (fun k : ι × P => R k.1) fun k => f k.1 k.2)
    (h : ∀ i p q, f i p + ∑ a, c a i p * (x a i q - x a i p) ≤ f i q) : BoundedTame R fun i p => f i p * E i p := by
  let c' (a : Option A) (i p) := a.elim (f i p - ∑ a, c a i p * x a i p) (c · i p)
  obtain ⟨C, hC⟩ := (Bounded.sum (s := .univ) (f := fun a (k : ι × P) => |c' a k.1 k.2|) fun a _ =>
    Bounded.abs (by cases a; exacts [bf.sub (.sum fun a _ => (bc a).mul (bx a)), bc _])).exists_le
  have e (i p q) : ∑ a, c' a i p * a.elim (E i q) (fun a => x a i q * E i q) = (f i p + ∑ a, c a i p * (x a i q - x a i p)) * E i q := by
    simp only [c', Fintype.sum_option, Option.elim, ← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]; ring
  refine .operation (u := fun (a : Option A) i p => a.elim (E i p) fun a => x a i p * E i p) (fun i p => ⟨(c' · i p), fun a => ?_, ?_, fun q => ?_⟩)
    (Bounded.self.big.pow C) fun a => by cases a; exacts [hE, t _]
  · exact (Finset.single_le_sum (f := fun a => |c' a i p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (hC (i, p))
  · exact (e i p p).trans (by simp)
  · exact (e i p q).trans_le (mul_le_mul_of_nonneg_right (h i p q) (h0 i q))

theorem norm_taylor_le {w : X → 𝕜} {s : Set X} {M : ℝ} (hs : Convex ℝ s) (d : ∀ x ∈ s, ContDiffAt ℝ 2 w x) (b : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 w x‖ ≤ M)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : ‖w y - w x - fderiv ℝ w x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  refine (hs.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_fderiv_le' (fun v hv => (d v hv.1).differentiableAt two_ne_zero)
    (fun v hv => ?_) ⟨hx, by simp⟩ ⟨hy, mem_closedBall_iff_norm.2 le_rfl⟩
  refine (hs.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ w) (fun v hv => ((d v hv).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    (fun v hv => ?_) hx hv.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hv.2) ((norm_nonneg _).trans (b x hx)))
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact b v hv

theorem boundedSupported_smooth [FiniteDimensional ℝ X] {g : ι → P → X} {w : ι → X → 𝕜} {s : ι → Set X} (hE : BoundedTame R E) (h0 : ∀ i p, 0 ≤ E i p)
    (t : ∀ l : X →ₗ[ℝ] ℝ, BoundedTame R fun i p => l (g i p) * E i p) (bg : Bounded (fun k : ι × P => R k.1) fun k => g k.1 k.2)
    (hs : ∀ i, Convex ℝ (s i)) (mem : ∀ i p, g i p ∈ s i) (d : ∀ i, ∀ x ∈ s i, ContDiffAt ℝ 2 (w i) x) (hM : Bounded R M)
    (b : ∀ i, ∀ x ∈ s i, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (w i) x‖ ≤ M i) : BoundedSupported R E fun i p => w i (g i p) * E i p := by
  have b₀ (i p) : ‖w i (g i p)‖ ≤ M i := by simpa using b i _ (mem i p) 0 (by norm_num)
  have b₁ (i p) : ‖fderiv ℝ (w i) (g i p)‖ ≤ M i := by simpa using b i _ (mem i p) 1 one_le_two
  refine ⟨?_, M, hM, fun i p => by rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (h0 i p)]; exact mul_le_mul_of_nonneg_right (b₀ i p) (h0 i p)⟩
  let e := Module.finBasis ℝ X
  let κ := ∑ a, ‖e a‖ ^ 2
  have sq (v : X) : ‖v‖ ^ 2 ≤ (∑ a, e.coord a v ^ 2) * κ := by
    have : ‖v‖ ≤ ∑ a, |e.coord a v| * ‖e a‖ := by simpa [norm_smul] using norm_sum_le .univ fun a => e.repr v a • e a
    simpa only [sq_abs] using (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (Finset.sum_mul_sq_le_sq_mul_sq ..)
  have bM : Bounded (fun k : ι × P => R k.1) fun k => M k.1 := hM.comp _
  have bx (a) : Bounded (fun k : ι × P => R k.1) fun k => e.coord a (g k.1 k.2) :=
    (Bounded.const (e.coord a).toContinuousLinearMap).of_le_mul bg fun _ => (e.coord a).toContinuousLinearMap.le_opNorm _
  have key (l : 𝕜 →ₗ[ℝ] ℝ) (hl : ∀ x, |l x| ≤ ‖x‖) : BoundedTame R fun i p => (l (w i (g i p)) + M i * κ * ∑ a, e.coord a (g i p) ^ 2) * E i p := by
    refine boundedTame_of_tangent (fun a i p => l (fderiv ℝ (w i) (g i p) (e a)) + M i * κ * (2 * e.coord a (g i p))) hE h0 (fun a => t (e.coord a)) bx
      (fun a => .add ((bM.mul (.const ‖e a‖)).of_abs_le fun k => (hl _).trans (ContinuousLinearMap.le_of_opNorm_le _ (b₁ k.1 k.2) _))
        ((bM.mul (.const κ)).mul ((Bounded.const 2).mul (bx a))))
      (.add (bM.of_abs_le fun k => (hl _).trans (b₀ k.1 k.2)) ((bM.mul (.const κ)).mul (.sum fun a _ => (bx a).pow 2))) fun i p q => ?_
    have h := neg_le_of_abs_le <| (hl _).trans <| (norm_taylor_le (hs i) (d i) (fun x hx => b i x hx 2 le_rfl) (mem i p) (mem i q)).trans <|
      mul_le_mul_of_nonneg_left (sq _) ((norm_nonneg _).trans (b₀ i p))
    have lin : l (fderiv ℝ (w i) (g i p) (g i q - g i p)) = ∑ a, e.coord a (g i q - g i p) * l (fderiv ℝ (w i) (g i p) (e a)) := by
      conv_lhs => rw [← e.sum_repr (g i q - g i p)]
      simp only [map_sum, map_smul]; rfl
    rw [map_sub l, map_sub l, lin] at h
    have this (a) : (l (fderiv ℝ (w i) (g i p) (e a)) + M i * κ * (2 * e.coord a (g i p))) * (e.coord a (g i q) - e.coord a (g i p)) =
        e.coord a (g i q - g i p) * l (fderiv ℝ (w i) (g i p) (e a)) +
          M i * κ * (e.coord a (g i q) ^ 2 - e.coord a (g i p) ^ 2 - e.coord a (g i q - g i p) ^ 2) := by rw [map_sub]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    linarith
  have part (l : 𝕜 →ₗ[ℝ] ℝ) (hl : ∀ x, |l x| ≤ ‖x‖) : BoundedTame R fun i p => ((l (w i (g i p)) * E i p : ℝ) : 𝕜) :=
    .coe (((key l hl).sub (key 0 (by simp))).congr fun i p => by rw [LinearMap.zero_apply]; ring)
  refine ((part RCLike.reLm RCLike.abs_re_le_norm).add ((part RCLike.imLm RCLike.abs_im_le_norm).mul (.const RCLike.I))).congr fun i p => ?_
  conv_rhs => rw [← RCLike.re_add_im (w i (g i p))]
  simp only [RCLike.reLm_coe, RCLike.imLm_coe]; push_cast; ring

end Grand.Label
