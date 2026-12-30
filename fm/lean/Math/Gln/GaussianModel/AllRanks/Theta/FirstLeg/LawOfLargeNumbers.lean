import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.MaassForms.Curve.Divisor
import Mathlib.Analysis.Convex.Approximation
noncomputable section
namespace Grand.Theta
open GaussianFoundations Maass Filter Topology MeasureTheory Finset
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {K : Set B} {ε : ℝ}

theorem exists_smoothing (t : Finset B) (p : 0 < ε) : ∃ (F : B → ℝ) (C : ℝ), ConvexOn ℝ .univ F ∧ (∀ S Z, F (S + Z) ≤ F S + ‖Z‖) ∧ F 0 ≤ 0 ∧
    (∀ S, ‖S‖ ≤ F S + C) ∧ ∀ S, ∀ Z ∈ t, F (S + Z) + F (S - Z) ≤ 2 * (F S + ε) := by
  classical
  let Φ (S : B) (z : t → ℝ) := ‖S - ∑ i, z i • i.1‖ + ε * ∑ i, z i ^ 2
  obtain ⟨F, le, ge⟩ : ∃ F : B → ℝ, (∀ S z, F S ≤ Φ S z) ∧ ∀ S c, (∀ z, c ≤ Φ S z) → c ≤ F S :=
    ⟨fun S => ⨅ z, Φ S z, fun S => ciInf_le ⟨0, Set.forall_mem_range.2 fun z => by positivity⟩, fun _ _ => le_ciInf⟩
  refine ⟨F, ∑ i : t, ‖i.1‖ ^ 2 / ε, ⟨convex_univ, fun S _ T _ a b a0 b0 e => le_of_forall_pos_le_add fun η q => ?_⟩,
    fun S Z => sub_le_iff_le_add.1 (ge _ _ fun z => ?_), by simpa [Φ] using le 0 0, fun S => sub_le_iff_le_add.1 (ge _ _ fun z => ?_), fun S Z m => ?_⟩
  · have near (S) : ∃ z, Φ S z < F S + η := by by_contra! h; linarith [ge _ _ h]
    obtain ⟨x, h⟩ := near S
    obtain ⟨y, k⟩ := near T
    have h₁ : ‖a • S + b • T - ∑ i, (a * x i + b * y i) • i.1‖ ≤ a * ‖S - ∑ i, x i • i.1‖ + b * ‖T - ∑ i, y i • i.1‖ := by
      grw [← norm_smul_of_nonneg a0, ← norm_smul_of_nonneg b0, ← norm_add_le]
      simp only [add_smul, mul_smul, sum_add_distrib, smul_sub, smul_sum, add_sub_add_comm, le_rfl]
    have h₂ : ∑ i, (a * x i + b * y i) ^ 2 ≤ a * ∑ i, x i ^ 2 + b * ∑ i, y i ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun i _ => (even_two.convexOn_pow (𝕜 := ℝ)).2 trivial trivial a0 b0 e
    calc _ ≤ a * Φ S x + b * Φ T y := (le _ fun i => a * x i + b * y i).trans (by simp only [Φ]; grw [h₁, h₂]; linarith)
      _ ≤ _ := by grw [h, k]; simp only [smul_eq_mul]; nlinarith
  · grw [le _ z]; simp only [Φ]; grw [add_sub_right_comm S, norm_add_le]; linarith
  · have : ‖∑ i, z i • i.1‖ ≤ ε * ∑ i, z i ^ 2 + ∑ i : t, ‖i.1‖ ^ 2 / ε := by
      rw [mul_sum, ← sum_add_distrib]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [← sub_le_iff_le_add', le_div_iff₀ p, norm_smul, ← sq_abs (z i), Real.norm_eq_abs]
      nlinarith [sq_nonneg (ε * |z i| - ‖i.1‖ / 2), sq_nonneg ‖i.1‖]
    simp only [Φ]; linarith [norm_sub_norm_le S (∑ i, z i • i.1)]
  suffices (F (S + Z) + F (S - Z)) / 2 - ε ≤ F S by linarith
  refine ge _ _ fun z => ?_
  have k (c : ℝ) : F (S + c • Z) ≤ Φ S z + ε * (2 * z ⟨Z, m⟩ * c + c ^ 2) := (le _ (z + Pi.single ⟨Z, m⟩ c)).trans_eq <| by
    simp only [Φ, Pi.add_apply, add_smul, add_sq, sum_add_distrib]; simp [Pi.single_apply]; ring
  have h₁ := k 1; have h₂ := k (-1)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h₁ h₂; linarith

theorem exists_potential (c : IsCompact K) (p : 0 < ε) : ∃ (F : B → ℝ) (C : ℝ), F 0 ≤ 0 ∧ (∀ S, ‖S‖ ≤ F S + C) ∧ ∀ S, ∃ ℓ : B →L[ℝ] ℝ,
    (∀ Z, ℓ Z ≤ ‖Z‖ + ε) ∧ ∀ Z, ∀ Y ∈ K, F (S + Z) ≤ F S + ℓ Z + 2 * ‖Z - Y‖ + 5 * ε := by
  obtain ⟨t, -, f, net⟩ := c.finite_cover_balls p
  obtain ⟨F, C, convex, lip, zero, le, second⟩ := exists_smoothing f.toFinset p
  refine ⟨F, C, zero, le, fun S => ?_⟩
  have lip' (S T) : F S ≤ F T + ‖S - T‖ := by simpa using lip T (S - T)
  obtain ⟨ℓ, a, l, e⟩ := convex.exists_affine_le_of_lt (𝕜 := ℝ) (Set.mem_univ S) (sub_lt_self _ p) isClosed_univ
    (LipschitzWith.of_le_add (by simpa only [dist_eq_norm] using lip')).continuous.continuousOn.lowerSemicontinuousOn
  replace l (Z) : ℓ (S + Z) + a ≤ F (S + Z) := l ⟨_, trivial⟩
  simp only [map_add, RCLike.re_to_real] at l e
  refine ⟨ℓ, fun Z => by linarith [l Z, lip S Z], fun Z Y m => ?_⟩
  obtain ⟨X, m, d⟩ := Set.mem_iUnion₂.1 (net m)
  have h₁ := lip' (S + Z) (S + X); have h₂ := lip' (S + -Z) (S - X)
  rw [add_sub_add_left_eq_sub] at h₁
  rw [show S + -Z - (S - X) = -(Z - X) by abel, norm_neg] at h₂
  linarith [l (-Z), map_neg ℓ Z, second S X (by simpa), mem_ball_iff_norm.1 d, norm_sub_le_norm_sub_add_norm_sub Z Y X]

variable {L : Lin} [World L] {G : HaarGroup} {I 𝒯 : Type} [Fintype I] [AddCommGroup 𝒯]

theorem integrable_smul (A : Profile G) {F : G → B} (c : Continuous F) : Integrable fun u => A u • F u :=
  (A.continuous.smul c).integrable_of_hasCompactSupport A.hasCompactSupport.smul_right

def avg (p : I → ℝ) (A : I → Profile G) (F : I → G → B) : B := ∑ i, p i • ∫ u, A i u • F i u

section
variable {p : I → ℝ} {A : I → Profile G} {F F' : I → G → B}

theorem avg_eq (c : ∀ i, Continuous (F i)) : avg p A F = ∫ u, ∑ i, p i • A i u • F i u := by
  rw [integral_finsetSum _ fun i _ => by exact (integrable_smul _ (c i)).smul (p i)]; simp only [avg, integral_smul]

theorem avg_add (c : ∀ i, Continuous (F i)) (c' : ∀ i, Continuous (F' i)) : avg p A (fun i u => F i u + F' i u) = avg p A F + avg p A F' := by
  simp only [avg, smul_add, integral_add (integrable_smul _ (c _)) (integrable_smul _ (c' _)), sum_add_distrib]

theorem avg_mul (a : ℝ) (F : I → G → ℝ) : avg p A (fun i u => a * F i u) = a * avg p A F := by
  simp only [avg, smul_eq_mul, mul_left_comm _ a, integral_const_mul, mul_sum]

variable [CompleteSpace B]

theorem avg_const (one : ∑ i, p i * (A i).mass = 1) (b : B) : avg p A (fun _ _ => b) = b := by
  simp only [avg, integral_smul_const, ← Divisor.mass_eq_integral, smul_smul, ← sum_smul, one, one_smul]

theorem avg_map (ℓ : B →L[ℝ] ℝ) (c : ∀ i, Continuous (F i)) : avg p A (fun i u => ℓ (F i u)) = ℓ (avg p A F) := by
  simp only [avg, map_sum, map_smul, ← ℓ.integral_comp_comm (integrable_smul _ (c _))]

end

def HasLaw (a : InvertibleMatrixClass L) (p : I → ℝ) (A : I → Profile G) (ρ : I → G → InvertibleMatrixClass L) (e : ℝ) : Prop :=
  ∀ (X : InvertibleMatrixClass L) (g : I → G → ℝ), (∀ i, Continuous (g i)) → (∀ i, ∀ u ∈ tsupport (A i), (ρ i u * X).tilt 1 ≤ g i u) → (a * X).tilt 1 ≤ e + avg p A g

structure IsTight (p : I → ℝ) (A : I → Profile G) (Z : I → G → B) (K : Set B) (t : B) (ε : ℝ) : Prop where
  one : ∑ i, p i * (A i).mass = 1
  continuous (i) : Continuous (Z i)
  mean : ‖avg p A Z - t‖ ≤ ε
  near : ∃ d : G → ℝ, Continuous d ∧ avg p A (fun _ => d) ≤ ε ∧ ∀ i, ∀ u ∈ tsupport (A i), ∃ Y ∈ K, ‖Z i u - Y‖ ≤ d u

variable (L G) in
def IsLarge (J : 𝒯 →+ B) (K : Set B) (φ : 𝒯) (ε : ℝ) (l : ℕ) : Prop :=
  ∀ (𝒮 : AddSubgroup 𝒯) (ρ : 𝒯 → InvertibleMatrixClass L) (γ : ℝ), φ ∈ 𝒮 → 0 ≤ γ → (∀ S T, ρ (S + T) = ρ S * ρ T) → (∀ S ∈ 𝒮, (ρ S).tilt 1 ≤ γ * ‖J S‖) →
    ∀ ⦃I : Type⦄ [Fintype I] ⦃p A⦄ (Z : I → G → 𝒯) ⦃a e⦄, (∀ i, ∀ u ∈ tsupport (A i), Z i u ∈ 𝒮) → IsTight p A (fun i u => J (Z i u)) K (J φ) ε →
      HasLaw a p A (fun i u => ρ (Z i u)) e → (a ^ l * ρ (-(l • φ))).tilt 1 ≤ l * (e + γ * (10 * ε))

theorem eventually_isLarge [CompleteSpace B] (J : 𝒯 →+ B) (c : IsCompact K) (φ : 𝒯) (q : 0 < ε) : ∀ᶠ l in atTop, IsLarge L G J K φ ε l := by
  obtain ⟨F, C, zero, le, step⟩ := exists_potential (c.image (continuous_sub_right (J φ))) q
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const q).eventually_ge_atTop C]
    with l big 𝒮 ρ γ m γ0 add size I _ p A Z a e mem ⟨one, cont, mean, d, cd, small, near⟩ law
  have key (k : ℕ) : ∀ S ∈ 𝒮, (a ^ k * ρ (S - k • φ)).tilt 1 ≤ k * (e + γ * (9 * ε)) + γ * (F (J S) + C) := by
    induction k with
    | zero => intro S m; simpa using (size S m).trans (by grw [le])
    | succ k ih =>
      intro S s
      obtain ⟨ℓ, norm, step⟩ := step (J S)
      have c₁ (i) : Continuous fun u => ℓ (J (Z i u)) := ℓ.continuous.comp (cont i)
      have c₂ (i) : Continuous fun u => γ * (ℓ (J (Z i u)) + 2 * d u) := ((c₁ i).add (cd.const_mul 2)).const_mul γ
      rw [pow_succ', mul_assoc]
      refine (law _ (fun i u => k * (e + γ * (9 * ε)) + γ * (F (J S) + C + 5 * ε - ℓ (J φ)) + γ * (ℓ (J (Z i u)) + 2 * d u))
        (fun i => (c₂ i).const_add _) fun i u h => ?_).trans ?_
      · obtain ⟨Y, y, dist⟩ := near i u h
        rw [mul_left_comm, ← add, show Z i u + (S - (k + 1) • φ) = S + (Z i u - φ) - k • φ by rw [succ_nsmul]; abel]
        grw [ih _ (add_mem s (sub_mem (mem i u h) m)), map_add, step _ _ ⟨Y, y, rfl⟩, map_sub, map_sub, sub_sub_sub_cancel_right, dist]
        linarith
      rw [avg_add (by fun_prop) c₂, avg_const one, avg_mul, avg_add c₁ (by fun_prop), avg_mul, avg_map ℓ cont]
      have := (norm (avg p A (fun i u => J (Z i u)) - J φ)).trans (add_le_add mean le_rfl)
      rw [map_sub, sub_le_iff_le_add] at this
      grw [this, small, Nat.cast_succ]; linarith
  have := key l 0 (zero_mem _)
  grw [zero_sub, map_zero, zero, big] at this; linarith

end Grand.Theta
