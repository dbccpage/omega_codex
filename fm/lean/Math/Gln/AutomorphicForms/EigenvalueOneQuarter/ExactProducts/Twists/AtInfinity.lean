import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Selection.ConvexDegreeLimits
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.Comparison
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.Homogeneous
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.Defect

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule NumberField IsDedekindDomain
  Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K : Type} [Field K] [NumberField K] {ε n κ ρ : Type} [Fintype ε] [Fintype n] [Fintype κ]
  [Fintype ρ]

theorem defectOf_twistDegree [Nonempty n] (X : Family K) (k : Matrix ε κ (𝓞 K))
    (out : Matrix n κ (𝓞 K)) (p : κ → ProfileWithHeight) (P) {ρ' κ' : Type} [Fintype ρ'] [Fintype κ']
    (N : Matrix ρ' κ' (𝓞 K)) (q) :
    card n * defectOf (twistDegree X.J (k.mapAlgebraMap K) (out.mapAlgebraMap K) p)
      (fun 𝔭 => twistDegree (X.Δ 𝔭) (k.mapAlgebraMap _) (out.mapAlgebraMap _) p) P N q =
      X.defect P (twistRows k out N) (joinLabels p q) - (card κ' - card ρ') * X.defect P k p -
        card ρ' * X.defect P (fromRows k out) p := by
  have pos : (card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Family.defect, defectOf]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun 𝔭 _ => ?_
  simp only [twistDegree, mapAlgebraMap, twistRows_map, fromRows_map]
  field_simp
  ring

theorem exists_tendsto_twistDegree [Nonempty n] {O : Type} [CommRing O]
    {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (tail : Tail 1 f) {k : Matrix ε κ O}
    {out : Matrix n κ O} (h : (fromRows k out).mulVec.Surjective) (p : κ → ProfileWithHeight)
    (𝒰 : Ultrafilter ℝ≥0) :
    ∃ g : LabelledMatrixFun O ProfileWithHeight,
      TendstoDegree (fun T : ℝ≥0 => twistDegree f k out (T • p)) 𝒰 g ∧ IsConvexDegree g ∧
        ∀ q, pairDegree g q 0 = pairDegree f q 0 := by
  have tail' (g a) : pairDegree f (frame g a) 0 ≤ laplace a := (tail g a).trans_eq (one_mul _)
  have convex : ∀ᶠ T : ℝ≥0 in 𝒰, IsConvexDegree (twistDegree f k out (T • p)) :=
    .of_forall fun T => isConvexDegree_twistDegree hf tail' h _
  have lim := tendstoDegree_ultralimitDegree (F := fun T : ℝ≥0 => twistDegree f k out (T • p)) 𝒰 1 convex
    (.of_forall fun T g a => (pairDegree_twistDegree hf tail' h _ _).trans_le (tail g a))
  exact ⟨_, lim, lim.isConvexDegree convex, fun q =>
    tendsto_nhds_unique_of_eventuallyEq (lim.tendsto_pairDegree q 0) tendsto_const_nhds
      (.of_forall fun T => pairDegree_twistDegree hf tail' h _ q)⟩

theorem Family.Tame.exists_twist [Nonempty n] {X : Family K} (tame : X.Tame)
    {k : Matrix ε κ (𝓞 K)} {out : Matrix n κ (𝓞 K)} (h : (fromRows k out).mulVec.Surjective)
    (p : κ → ProfileWithHeight) (𝒰 : Ultrafilter ℝ≥0) (h𝒰 : (𝒰 : Filter ℝ≥0) ≤ atTop) :
    ∃ Y : Family K, nu Y.J = nu X.J ∧
      TendstoDegree (fun T : ℝ≥0 =>
        twistDegree X.J (k.mapAlgebraMap K) (out.mapAlgebraMap K) (T • p)) 𝒰 Y.J ∧
      (∀ 𝔭, TendstoDegree (fun T : ℝ≥0 =>
        twistDegree (X.Δ 𝔭) (k.mapAlgebraMap _) (out.mapAlgebraMap _) (T • p)) 𝒰 (Y.Δ 𝔭)) ∧
      ∀ {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {N : Matrix ρ' κ' (𝓞 K)}, N.mulVec.Surjective →
        ∀ B : ℝ, (∀ P ℓ, X.defect P (twistRows k out N) ℓ ≤ B) → ∀ P₀ P q,
          card n * Y.defect P N q ≤
            B - (card κ' - card ρ') * X.defect P₀ k p - card ρ' * X.defect P₀ (fromRows k out) p := by
  classical
  obtain ⟨C, hC⟩ := tame
  have hk := surjective_of_fromRows_left h
  have pos : (0 : ℝ) < card n := by exact_mod_cast Fintype.card_pos
  have onto (R : Type) [CommRing R] [Algebra (𝓞 K) R] :
      (fromRows (k.mapAlgebraMap R) (out.mapAlgebraMap R)).mulVec.Surjective := by
    simpa only [fromRows_map] using mulVec_surjective_map (algebraMap _ R) h
  obtain ⟨J, hJ, convJ, pairJ⟩ :=
    exists_tendsto_twistDegree X.thin.toIsConvexDegree X.tail (onto K) p 𝒰
  choose Δ hΔ convΔ _ using fun 𝔭 =>
    exists_tendsto_twistDegree (X.convex 𝔭) (X.tailAt 𝔭) (onto _) p 𝒰
  have lim (P) {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {N : Matrix ρ' κ' (𝓞 K)}
      (hN : N.mulVec.Surjective) (q) : Tendsto (fun T : ℝ≥0 =>
        X.defect P (twistRows k out N) (joinLabels (T • p) q) -
          (card κ' - card ρ') * X.defect P k (T • p) -
          card ρ' * X.defect P (fromRows k out) (T • p)) 𝒰 (𝓝 (card n * defectOf J Δ P N q)) := by
    simp only [← defectOf_twistDegree]
    exact (tendsto_finset_sum _ fun 𝔭 _ => ((hJ (mulVec_surjective_map _ hN) q).sub
      (hΔ 𝔭 (mulVec_surjective_map _ hN) q)).const_mul _).const_mul _
  have corank {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {N : Matrix ρ' κ' (𝓞 K)}
      (hN : N.mulVec.Surjective) : (0 : ℝ) ≤ card κ' - card ρ' :=
    sub_nonneg.2 (by exact_mod_cast card_le_of_surjective hN)
  have thin : IsThinDegree J :=
    { toIsConvexDegree := convJ
      homogeneous := fun hN c hc q => homogeneous_of_tendsto_twistDegree X.thin.toIsConvexDegree
        X.thin.pairDegree_zero_le X.thin.homogeneous (onto K) p hN h𝒰 (hJ hN) hc q
      pairDegree_zero_le := fun g a => (pairJ _).trans_le (X.thin.pairDegree_zero_le g a) }
  have le (𝔭) {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {N : Matrix ρ' κ' (𝓞 K)}
      (hN : N.mulVec.Surjective) (q) :
      Δ 𝔭 (N.mapAlgebraMap _) q ≤ J (N.mapAlgebraMap K) q := by
    let D : ℝ := (card κ' - card ρ') * (size k + C * card κ) +
      card ρ' * (size (fromRows k out) + C * card κ)
    have weight := mul_pos pos 𝔭.normalizedLogNorm_pos
    refine le_of_le_add_const (convΔ 𝔭) (mulVec_surjective_map _ hN)
      (J := J (N.mapAlgebraMap K)) (thin.homogeneous (mulVec_surjective_map _ hN))
      (C := D / (card n * 𝔭.normalizedLogNorm)) (fun q => ?_) q
    have bound : -D ≤ card n * defectOf J Δ {𝔭} N q := by
      refine ge_of_tendsto' (lim {𝔭} hN q) fun T => ?_
      have h₁ := X.defect_nonneg {𝔭} (surjective_twistRows h hN) (joinLabels (T • p) q)
      have h₂ := mul_le_mul_of_nonneg_left (hC {𝔭} hk (T • p)) (corank hN)
      have h₃ := mul_le_mul_of_nonneg_left (hC {𝔭} h (T • p)) (Nat.cast_nonneg (α := ℝ) (card ρ'))
      simp only [D]
      linarith
    rw [defectOf, Finset.sum_singleton] at bound
    rw [← sub_le_iff_le_add', le_div_iff₀ weight]
    linarith
  let Y : Family K :=
    { J := J
      Δ := Δ
      thin := thin
      convex := convΔ
      hasOrderGE := fun 𝔭 a => (hΔ 𝔭).hasOrderGE (.of_forall fun T =>
        hasOrderGE_twistDegree (X.convex 𝔭) (onto _) _ (X.hasOrderGE 𝔭 a))
      le := le }
  refine ⟨Y, by simp only [Y, nu, pairJ], hJ, hΔ, ?_⟩
  intro ρ' κ' _ _ N hN B hB P₀ P q
  refine (mul_le_mul_of_nonneg_left
    (Y.defect_mono (Finset.subset_union_left (s₂ := P₀)) hN q) pos.le).trans ?_
  refine le_of_tendsto (lim (P ∪ P₀) hN q) ?_
  filter_upwards [h𝒰 (eventually_ge_atTop 1)] with T hT
  have h₂ := mul_le_mul_of_nonneg_left ((X.defect_mono (Finset.subset_union_right (s₁ := P) (s₂ := P₀))
    hk p).trans (X.defect_le_defect_smul _ hk hT p)) (corank hN)
  have h₃ := mul_le_mul_of_nonneg_left ((X.defect_mono (Finset.subset_union_right (s₁ := P) (s₂ := P₀))
    h p).trans (X.defect_le_defect_smul _ h hT p)) (Nat.cast_nonneg (α := ℝ) (card ρ'))
  linarith [hB (P ∪ P₀) (joinLabels (T • p) q)]

end ExactProducts
