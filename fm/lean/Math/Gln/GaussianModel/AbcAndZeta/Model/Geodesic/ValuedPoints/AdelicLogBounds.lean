import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.ValuedPoints.BaseChange

open Finset Filter Real
open scoped Pointwise

namespace Tensor

open Classes

variable {O P W : Type} [NormedDomain O]

variable (O) in
structure WeightedValuedPoints where
  {ι : Type}
  [fintype : Fintype ι]
  valuedPoint : ι → ValuedPoint O
  weight : ι → ℝ
  weight_pos (i) : 0 < weight i
  sum_weight : ∑ i, weight i = 1
  massCoeff : ℝ
  product_formula {z : O} {y : ι → ℝ} {h : ℝ} :
      z ≠ 0 → (∀ i, abv _ ((valuedPoint i).hom z) ≤ exp (y i)) →
    ‖z‖ ≤ exp h →
    0 ≤ ∑ i, weight i * y i + massCoeff * h

attribute [instance] WeightedValuedPoints.fintype
attribute [simp] WeightedValuedPoints.sum_weight

namespace WeightedValuedPoints

variable {𝒱 : WeightedValuedPoints O} {B : Set (Classes O P × ℝ)} {a : Classes O P} {h p : ℝ}
    {q : Classes O P × ℝ}

variable (𝒱) in
theorem massCoeff_nonneg : 0 ≤ 𝒱.massCoeff := by
  simpa using 𝒱.product_formula (y := 0) (h := 1) one_ne_zero

variable (𝒱 B) in
def adelicLogBounds : Set (Classes O P × ℝ) := {q | ∃ h, (q.1, h) ∈ logMassBounds O P ∧ ∃ u : _ → ℝ,
  (∀ i, (𝒱.valuedPoint i).IsApproximated (q.1, u i) B) ∧
    ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h = q.2}

theorem add_massCoeff_mul_mem_adelicLogBounds (ha : (a, p) ∈ B)
    (mass : (a, h) ∈ logMassBounds O P) : (a, p + 𝒱.massCoeff * h) ∈ 𝒱.adelicLogBounds B :=
  ⟨h, mass, fun _ => p, fun _ => .of_mem ha, by simp [← sum_mul]⟩

theorem add_mem_adelicLogBounds {q' B' C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (hq' : q' ∈ 𝒱.adelicLogBounds B') (subset : B + B' ⊆ C) : q + q' ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨⟨h, mass, u, rel, eq⟩, h', mass', u', rel', eq'⟩ := And.intro hq hq'
  exact ⟨_, (add_mem mass mass' :), u + u', fun i => (rel i).add (rel' i) subset,
    by simp [← eq, ← eq', mul_add, sum_add_distrib, add_add_add_comm]⟩

theorem dist_le {f F : Functional O P}
    (below : 𝒱.adelicLogBounds (P := P) F.logBounds ⊆ f.logBounds)
    (p q) : f.dist p q ≤ F.dist p q + 𝒱.massCoeff := by
  have le : f.dist p q * log 2 ≤ F.dist p q * log 2 + 𝒱.massCoeff * log 2 := by
    simpa using below (add_massCoeff_mul_mem_adelicLogBounds (p := F.dist p q * log 2) (by simp)
      (wire_identityTensor_mem_logMassBounds O p q))
  exact le_of_mul_le_mul_right (by linarith) (log_pos one_lt_two)

theorem push_mem_adelicLogBounds {ρ : P → W} {C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ q.1, q.2) ∈ 𝒱.adelicLogBounds C :=
  have ⟨h, mass, u, costs, eq⟩ := hq
  ⟨h, push_mem_logMassBounds mass ρ, u, fun i => (costs i).push maps, eq⟩

theorem rel_adelicLogBounds_mono {C} (hq : q ≼ 𝒱.adelicLogBounds B) (subset : B ⊆ C) :
    q ≼ 𝒱.adelicLogBounds C := by
  simpa using rel_push (ρ := id) hq fun _ priced =>
    push_mem_adelicLogBounds (C := C) priced fun _ mem => by simpa using subset mem

theorem exists_finite_of_rel (hq : q ≼ 𝒱.adelicLogBounds B) :
    ∃ Z ⊆ B, Z.Finite ∧ q ≼ 𝒱.adelicLogBounds Z := by
  obtain ⟨Y, priced, hY, hull⟩ := hq
  have := hY.to_subtype
  choose h mass u costs eq using fun y : Y => priced y.2
  choose Z subset finite enough using fun y i => (costs y i).exists_finite
  have part (y : Y) : y.1 ∈ 𝒱.adelicLogBounds (⋃ y, ⋃ i, Z y i) :=
    ⟨h y, mass y, u y, fun i => enough y i _ (Set.subset_iUnion₂ (s := Z) y i), eq y⟩
  exact ⟨_, Set.iUnion₂_subset subset, Set.finite_iUnion fun y => Set.finite_iUnion (finite y),
    Y, fun y hy => part ⟨y, hy⟩, hY, hull⟩

theorem imagesInHull_of_forall_valuedPoint {u : 𝒱.ι → ℝ} {c e e' : ℝ}
    (mass : (a, h) ∈ logMassBounds O P)
    (forces : ∀ i, ImagesInHull c e ((𝒱.valuedPoint i).boundBaseChange (a,
    u i)) ((𝒱.valuedPoint i).boundBaseChange '' B)) (lt : log (Fintype.card 𝒱.ι) + e < e') :
    ImagesInHull c e' (a, ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * (c + h)) B := by
  refine ImagesInHull.iff_forall_eq_zero.2 fun W A _ g τ S hS => ?_
  choose J _ q R few mem image bound using
    fun i => ValuedPoint.exists_abv_lt_of_imagesInHull (forces i) hS
  have total : Fintype.card (Σ i, J i) ≤ exp e' := by
    grw [Fintype.card_sigma, Nat.cast_sum, few, sum_const, card_univ, nsmul_eq_mul, ← lt, exp_add,
      ← le_exp_log]
  refine ⟨Σ i, J i, _, (q _ ·.2), (R _ ·.2), total, (mem _ ·.2), (image _ ·.2),
    fun φ hφ kills => ?_⟩
  by_contra ne
  set x := ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * (c + h) + e' with x_eq
  have local_le (i) : abv _ ((𝒱.valuedPoint i).hom (φ ⬝ᵥ S)) ≤ exp (u i + e - x) :=
    (bound i φ x (kills ⟨i, ·⟩)).le
  have norm_le : ‖φ ⬝ᵥ S‖ ≤ exp (c + h) := hφ.height_dotProduct_le mass hS
  have nonneg : 0 ≤ ∑ i, 𝒱.weight i * (u i + e - x) + 𝒱.massCoeff * (c + h) :=
    𝒱.product_formula ne local_le norm_le
  simp only [add_sub_assoc, mul_add (𝒱.weight _), sum_add_distrib, ← sum_mul, sum_weight] at nonneg
  linarith [log_natCast_nonneg (Fintype.card 𝒱.ι)]

theorem eventually_imagesInHull_of_subset {Y ε} (hY : Y.Finite) (priced : Y ⊆ 𝒱.adelicLogBounds B)
    (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, ∀ q ∈ k • Y,
      ImagesInHull N (ε * N) (q.1, q.2 + 𝒱.massCoeff * N) (k • B) := by
  choose! h mass u costs price_eq using fun q (hq : q ∈ Y) => priced hq
  let lift (i) (q : Classes O P × ℝ) := (𝒱.valuedPoint i).boundBaseChange (q.1, u q i)
  have bought (i) : IsApproximated (lift i '' Y) ((𝒱.valuedPoint i).boundBaseChange '' B) :=
    .of_forall (hY.image _) (Set.forall_mem_image.2 (costs · · i))
  filter_upwards [eventually_all.2 fun i => (bought i).productsInHull (half_pos hε),
    eventually_mul_log_add_le_mul 0 (log (Fintype.card 𝒱.ι) + 1) (half_pos hε)]
    with N hull places k hk _ product
  obtain ⟨q, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 product
  have products (i) : ImagesInHull N (ε / 2 * N) ((𝒱.valuedPoint i).boundBaseChange
      ((∑ l, q l).1, ∑ l, u (q l) i)) ((𝒱.valuedPoint i).boundBaseChange '' (k • B)) := by
    rw [Prod.fst_sum, prod_mk_sum, map_sum, Set.image_nsmul]
    exact hull i k hk _ (Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨q l, mem l, rfl⟩, rfl⟩)
  have total : ((∑ l, q l).1, ∑ l, h (q l)) ∈ logMassBounds O P := by
    rw [Prod.fst_sum, prod_mk_sum]
    exact sum_mem fun l _ => mass _ (mem l)
  have price : (∑ l, q l).2 = ∑ i, 𝒱.weight i * ∑ l, u (q l) i + 𝒱.massCoeff * ∑ l, h (q l) := by
    simp [Prod.snd_sum, ← price_eq _ (mem _), mul_sum, sum_add_distrib, sum_comm (γ := Fin k)]
  have terms : log (Fintype.card 𝒱.ι) + ε / 2 * N < ε * N := by linarith
  rw [price, add_assoc, ← mul_add, add_comm _ (N : ℝ)]
  exact imagesInHull_of_forall_valuedPoint total products terms

theorem productsInHull_scaleLogBound_of_rel (ha : (a, p) ≼ 𝒱.adelicLogBounds B) {t ε} (ht : 0 ≤ t)
    (lt : t * 𝒱.massCoeff < ε) : ProductsInHull ε {(a, t * p)} (scaleLogBound O P t '' B) := by
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (2 + t)
  obtain ⟨Y, priced, hY, hull⟩ := Set.exists_subset_image_finite_and.1 (ha.scale ht)
  let η := t * 𝒱.massCoeff + (1 + t) * δ
  suffices ProductsInHull η (scaleLogBound O P t '' Y) (scaleLogBound O P t '' B) from
    ((hull δ hδ).trans this).mono (by linear_combination small) le_rfl
  filter_upwards [eventually_imagesInHull_of_subset hY priced hδ] with N truncated k hk
  simp only [← Set.image_nsmul]
  rintro _ ⟨q, hq, rfl⟩
  have loss : 0 ≤ δ * N := by positivity
  have terms : δ * N ≤ η * N := by linear_combination t * loss + t * N * 𝒱.massCoeff_nonneg
  have paid : t * (q.2 + 𝒱.massCoeff * N + δ * N) ≤ t * q.2 + η * N := by linear_combination loss
  exact (truncated k hk q hq).scale ht terms paid

end WeightedValuedPoints

end Tensor
