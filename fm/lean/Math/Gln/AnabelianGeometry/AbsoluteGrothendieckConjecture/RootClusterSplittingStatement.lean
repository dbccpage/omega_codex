import Mathlib

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

def normRootRadius {K : Type*} [NormedField K] (c : K) (m : ℕ) : ℝ := ‖c‖ ^ ((1 : ℝ) / (m : ℝ))

def subScalarContinuousLinearMap {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]
    (U : B →L[K] B) (a : K) : B →L[K] B :=
  U - algebraMap K (B →L[K] B) a

def limsupGrowthLeSubspace {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]
    (U : B →L[K] B) (a : K) (r : ℝ) : Submodule K B where
  carrier := {v | ∀ s : ℝ, r < s → ∃ C : ℝ, ∀ n : ℕ, ‖((subScalarContinuousLinearMap U a) ^ n) v‖ ≤ C * s ^ n}
  zero_mem' := by
    intro s _
    exact ⟨0, fun n => by simp⟩
  add_mem' := by
    intro v w hv hw s hs
    obtain ⟨C₁, h₁⟩ := hv s hs
    obtain ⟨C₂, h₂⟩ := hw s hs
    refine ⟨C₁ + C₂, fun n => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))
  smul_mem' := by
    intro x v hv s hs
    obtain ⟨C, h⟩ := hv s hs
    refine ⟨‖x‖ * C, fun n => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

def geometricGrowthSubspace {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]
    (U : B →L[K] B) (a : K) (r : ℝ) : Submodule K B where
  carrier := {v | ∃ C : ℝ, ∀ n : ℕ, ‖((subScalarContinuousLinearMap U a) ^ n) v‖ ≤ C * r ^ n}
  zero_mem' := ⟨0, fun n => by simp⟩
  add_mem' := by
    intro v w ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    refine ⟨C₁ + C₂, fun n => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))
  smul_mem' := by
    intro x v ⟨C, h⟩
    refine ⟨‖x‖ * C, fun n => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

def approxPolynomialRelation {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]
    (U V : B →L[K] B) (P : K[X]) (c : K) : Prop :=
  ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧ U * V = V * U ∧ P.Monic ∧ (∀ a ∈ P.roots, ‖a‖ ≤ 1) ∧ ‖c‖ < 1 ∧
    aeval U P = c • V

def isRootClusterRepresentatives {K : Type*} [NormedField K] (P : K[X]) (r : ℝ) (R : Finset K) : Prop :=
  (∀ b ∈ R, b ∈ P.roots) ∧ (∀ a ∈ P.roots, ∃ b ∈ R, ‖a - b‖ ≤ r) ∧
    (∀ b ∈ R, ∀ b' ∈ R, ‖b - b'‖ ≤ r → b = b')

open Classical in
def rootClusterSplitting : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (B : Type) [NormedAddCommGroup B] [NormedSpace K B] [IsUltrametricDist B] [CompleteSpace B]
    (U V : B →L[K] B) (P : K[X]) (c : K), approxPolynomialRelation U V P c →
    ∀ R : Finset K, isRootClusterRepresentatives P (normRootRadius c P.natDegree) R →
      DirectSum.IsInternal (fun b : R => limsupGrowthLeSubspace U (b : K) (normRootRadius c P.natDegree)) ∧
        ∀ b ∈ R, IsClosed (limsupGrowthLeSubspace U b (normRootRadius c P.natDegree) : Set B)

def rootClusterRepresentativesExist : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (P : K[X]) (r : ℝ),
    0 ≤ r → ∃ R : Finset K, isRootClusterRepresentatives P r R

def rootClusterSummandsStable : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (B : Type) [NormedAddCommGroup B] [NormedSpace K B] [IsUltrametricDist B] [CompleteSpace B]
    (U V : B →L[K] B) (P : K[X]) (c : K), approxPolynomialRelation U V P c → ∀ a ∈ P.roots,
      ∀ v ∈ limsupGrowthLeSubspace U a (normRootRadius c P.natDegree),
        U v ∈ limsupGrowthLeSubspace U a (normRootRadius c P.natDegree) ∧
          V v ∈ limsupGrowthLeSubspace U a (normRootRadius c P.natDegree)

def rootClusterSummandsPowerGrowth : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (B : Type) [NormedAddCommGroup B] [NormedSpace K B] [IsUltrametricDist B] [CompleteSpace B]
    (U V : B →L[K] B) (P : K[X]) (c : K), approxPolynomialRelation U V P c → c ≠ 0 → ∀ a ∈ P.roots,
      limsupGrowthLeSubspace U a (normRootRadius c P.natDegree) = geometricGrowthSubspace U a (normRootRadius c P.natDegree)

def twoClusterExample : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K],
    ∃ (U V : (Fin 2 → K) →L[K] (Fin 2 → K)) (P : K[X]) (c : K) (a b : K),
      approxPolynomialRelation U V P c ∧ c ≠ 0 ∧ aeval U P ≠ 0 ∧ a ∈ P.roots ∧ b ∈ P.roots ∧
        normRootRadius c P.natDegree < ‖a - b‖ ∧
        limsupGrowthLeSubspace U a (normRootRadius c P.natDegree) ≠ ⊥ ∧ limsupGrowthLeSubspace U b (normRootRadius c P.natDegree) ≠ ⊥

end

end AbsoluteGrothendieck
