import Gln.GaussianModel.FiniteCovers.Probes.Layers.Subbundles

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes Probes.Layers
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

namespace Plane

theorem layers : ∃ C : ℕ, ∀ ⦃w : ℕ⦄ ⦃h h' ξ ℓ η Q R : ℝ⦄ ⦃X : L.Sub Unit⦄, ThinStripHypotheses w h h' ξ ℓ η Q → 1 ≤ R → NearBoundedHeightSubbundle R (Q⁻¹ ^ 4) X →
    P.Mostly (R * Q ^ C) fun p v => ∀ r > (0 : ℕ),
      letI a := (h - h') * exp ξ * log p * P.D.ord p v
      sh (P.K w (strip h ξ ℓ)) X ≤ sh (redAt v a (P.K w (strip h' (ξ + r * log p) ℓ))) (redAt v a X) + C * η := by
  obtain ⟨C, M⟩ := mostly_sh P
  refine ⟨C + 15, fun w h u ξ ℓ η Q R X T pR ⟨Y, b, l, d⟩ => ?_⟩
  obtain ⟨q, pη, -⟩ := sizes T
  refine (M T pR b l).mono (by gcongr <;> linarith) fun p _ => .of_forall fun v H r n => ?_
  have e₁ := (rk_le_rk_add_excess _ _).trans (add_le_add_right (excess_jet_strip_le P T X Y) _)
  have e₂ := (rk_le_rk_add_excess _ _).trans (add_le_add_right (excess_jet_redAt_strip_le P T v ((h - u) * exp ξ * log p * P.D.ord p v) (ξ + r * log p) X Y) _)
  replace H := H r n
  simp only [rk_jet] at H e₁ e₂
  push_cast; linarith [cube_mul_le T d, mul_nonneg C.cast_nonneg pη.le]

theorem layers_pair : ∃ C : ℕ, ∀ ⦃w : ℕ⦄ ⦃h h' ξ ℓ η Q R b : ℝ⦄ ⦃y : _root_.Fin 2 → L.SubspaceFlag⦄, ThinStripHypotheses w h h' ξ ℓ η Q → 1 ≤ R → 1 ≤ b →
    (∀ i, (y i).LawSupportedIn (Icc (-b) b)) → (∀ i, ∃ y₀ : L.SubspaceFlag, dist (y i) y₀ ≤ Q⁻¹ ^ 5 ∧ ∀ t, Bdl (y₀ t) ∧ ht (y₀ t) ≤ R) →
    P.Mostly (R * Q ^ C) fun p v => ∀ r > (0 : ℕ),
      letI a := (h - h') * exp ξ * log p * P.D.ord p v
      letI x (i) := (y i).map (jet (P.K w (strip h ξ ℓ)))
      ∀ (y' : _root_.Fin 2 → GaussianFoundations.Flag (Jets (redAt v a (P.K w (strip h' (ξ + r * log p) ℓ))))), ∀ ε ≥ 0, (∀ i, (y' i).LawSupportedIn (Icc (-b) b)) →
        (∀ i t, redAt v a (y i t) ≤ (y' i t).1) → (∀ i, (y' i).mean ≤ (x i).mean + ε) →
          |pair (y' 0) (y' 1) - pair (x 0) (x 1)| ≤ C * b * (b * η + ε) := by
  obtain ⟨C, M⟩ := mostly_grows P
  refine ⟨C + 80, fun w h u ξ ℓ η Q R b y T pR pb sc near => ?_⟩
  obtain ⟨q, pη, pℓ, pu, ph, pw, -⟩ := sizes T
  have q₁ : 1 ≤ Q := by linarith
  choose z d cheap using near
  choose S card net using fun i => exists_net (by simp) (z i) (N := Q ^ 4) (by positivity)
  refine (Mostly.forall (s := S 0) fun s _ => Mostly.forall (s := S 1) fun t _ => M T pR (cheap 0 s) (cheap 1 t)).mono ?_
    fun p _ => .of_forall fun v H r n y' ε pε sc' le mean => ?_
  · have : Q ^ 4 + 1 ≤ Q ^ 5 := by linear_combination Q ^ 4 * q + 3 * one_le_pow₀ (n := 4) q₁
    grw [(card 0).trans this, (card 1).trans this, ← pow_le_pow_right₀ q₁ (show C + 10 ≤ C + 80 by omega)]; exact le_of_eq (by ring)
  have top : rk (⊤ : Jets (P.K w (strip h ξ ℓ))) = rk (y' 0 0 ⊔ ⊤) := by
    rw [sup_top_eq, Jets.rk_top (corank_pos_iff_ne_top.1 ?_), Jets.rk_top (corank_pos_iff_ne_top.1 ?_)]
    · rw [jetCorank_redAt_strip P T]; positivity
    · rw [corank_strip P T ⟨(thin_lt T).le, le_rfl⟩]; positivity
  have step (i t) : ∃ s ∈ S i, exc ((y i).map (jet (P.K w (strip h ξ ℓ))) t) (jet _ (z i s)) + exc (jet _ (redAt v _ (z i s))) (y' i t) ≤
      2 * η + 2 * Q ^ 3 * dist (y i t) (z i t) := (net i t).imp fun s => .imp_right fun k => by
    have e := excess_jet_redAt_strip_le P T v ((h - u) * exp ξ * log p * P.D.ord p v) (ξ + r * log p) (y i t) (z i s)
    replace e := (excess_mono₃ le_rfl (jet_le_iff.2 (le i t))).trans e
    rw [Flag.map_apply]
    linear_combination e + excess_jet_strip_le P T (y i t) (z i s) + 2 * Q ^ 3 * dist_triangle (y i t) (z i t) (z i s) + 2 * cube_mul_le T (inv_pow Q 4 ▸ k)
  refine (abs_pair_sub_le (e := 18 * η) (top.trans (by rw [sup_top_eq])) (by linarith) ((sc 0).map _) ((sc 1).map _) (sc' 0) (sc' 1)
    ((integrates_dist (y 0) (z 0)).mul (2 * Q ^ 3)) ((integrates_dist (y 1) (z 1)).mul (2 * Q ^ 3)) (fun _ => by positivity) (fun _ => by positivity)
      fun s t => ?_).trans ?_
  · obtain ⟨s', i, k⟩ := step 0 s; obtain ⟨t', j, l⟩ := step 1 t
    exact (H s' i t' j r n).near (by linarith)
  have far (i) : Q ^ 3 * dist (y i) (z i) ≤ b * η := (cube_mul_le T ((d i).trans
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q₁) (by norm_num)))).trans (le_mul_of_one_le_left pη.le pb)
  have : 0 ≤ C * (b * η + ε) + 78 * ε := by positivity
  push_cast; linear_combination b * (mean 0 + mean 1 + 4 * far 0 + 4 * far 1 + this)

end Plane
end FiniteCoverTheory
