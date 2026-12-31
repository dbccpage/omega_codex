import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.DisjointProfiles
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Rotation.CommutativeMonoid
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Rotation.UpperBound

open Gaussian Discrete Discrete.PartitionProfile Products
open scoped NNReal

noncomputable section

namespace ExactProducts

def ProfileClass (κ : Type) : Type :=
  Quotient (⟨Alike, Alike.refl, Alike.symm, Alike.trans⟩ : Setoid (κ → PartitionProfile))

namespace ProfileClass

variable {κ : Type}

def mk (x : κ → PartitionProfile) : ProfileClass κ := Quotient.mk _ x

theorem sound {x y : κ → PartitionProfile} (h : Alike x y) : mk x = mk y := Quotient.sound h

theorem mk_surjective : Function.Surjective (mk (κ := κ)) := Quotient.mk_surjective

instance instZero : Zero (ProfileClass κ) := ⟨mk fun _ => 0⟩

instance instAdd : Add (ProfileClass κ) :=
  ⟨Quotient.map₂ (fun x y i => join (x i) (y i)) fun _ _ h _ _ h' => Alike.join h h'⟩

instance : SMul ℝ≥0 (ProfileClass κ) :=
  ⟨fun c => Quotient.map (fun x i => c • x i) fun _ _ h => Alike.smul c h⟩

theorem mk_zero : mk (fun _ : κ => 0) = 0 := rfl

theorem mk_add (x y : κ → PartitionProfile) : mk x + mk y = mk fun i => join (x i) (y i) := rfl

theorem smul_mk (c : ℝ≥0) (x : κ → PartitionProfile) : c • mk x = mk fun i => c • x i := rfl

variable [Finite κ]

instance instAddCommMonoid : AddCommMonoid (ProfileClass κ) where
  add_assoc := mk_surjective.forall₃.2 fun x y z => sound (alike_assoc x y z)
  zero_add := mk_surjective.forall.2 fun x => sound (alike_zero_join x).symm
  add_zero := mk_surjective.forall.2 fun x => sound (alike_join_zero x).symm
  add_comm := mk_surjective.forall₂.2 fun x y => sound (alike_comm x y)
  nsmul := nsmulRec

instance : DistribMulAction ℝ≥0 (ProfileClass κ) where
  one_smul := mk_surjective.forall.2 fun x => sound (.of_eq fun i => one_smul _ (x i))
  mul_smul c d := mk_surjective.forall.2 fun x => sound (.of_eq fun i => mul_smul c d (x i))
  smul_zero c := sound (.of_eq fun _ => smul_zero c)
  smul_add c := mk_surjective.forall₂.2 fun x y => sound (.of_eq fun i => smul_join c (x i) (y i))

def VarianceLE (m : ProfileClass κ) (s : ℝ) : Prop :=
  ∃ (g : κ → LocalPerm) (ξ : κ → Site →₀ ℝ),
    (mk fun i => g i • ofCoeffs (ξ i)) = m ∧ ∀ i, siteVariance (ξ i) ≤ s

theorem isVarianceBound : IsVarianceBound (VarianceLE (κ := κ)) where
  mono := fun ⟨g, ξ, eq, le⟩ h => ⟨g, ξ, eq, fun i => (le i).trans h⟩
  exists_bound m := by
    obtain ⟨x, rfl⟩ := mk_surjective m
    choose g ξ eq using fun i => (x i).exists_eq
    obtain ⟨s, hs⟩ := (Set.finite_range fun i => siteVariance (ξ i)).bddAbove
    exact ⟨s, g, ξ, congrArg mk (funext eq), fun i => hs ⟨i, rfl⟩⟩
  zero := ⟨fun _ => 1, fun _ => 0, congrArg mk (funext fun _ => one_smul _ _),
    fun _ => by simp [siteVariance]⟩
  add := by
    rintro _ _ s s' ⟨g, ξ, rfl, le⟩ ⟨g', ξ', rfl, le'⟩
    choose k hk using fun i => exists_smul_join (g i) (g' i)
    refine ⟨k, fun i => joinCoeffs (ξ i, ξ' i), congrArg mk (funext fun i => ?_), fun i => ?_⟩
    · exact ((hk i _ _).trans (by rw [join_ofCoeffs])).symm
    · rw [siteVariance_joinCoeffs]
      exact add_le_add (le i) (le' i)
  smul := by
    rintro _ s t ⟨g, ξ, rfl, le⟩
    refine ⟨g, fun i => t • ξ i, congrArg mk (funext fun i => ?_), fun i => ?_⟩
    · exact (congrArg _ (ofCoeffs_smul t (ξ i))).trans (localPerm_nnreal_smul_comm ..)
    · exact (siteVariance_smul (t : ℝ)).trans_le (mul_le_mul_of_nonneg_left (le i) (sq_nonneg _))

theorem exchange {φ : ProfileClass κ → ℝ} {S B ε : ℝ}
    (convex : ∀ g : κ → LocalPerm,
      ConvexOn ℝ .univ fun ξ : κ → Site →₀ ℝ => φ (mk fun i => g i • ofCoeffs (ξ i)))
    (bound : ∀ m, VarianceLE m (S + 2) → φ m ≤ B) (pos : 0 < ε) (le : ε ≤ 1)
    (w z z' : ProfileClass κ) (hw : VarianceLE w S) (hz : VarianceLE z (ε ^ 2))
    (hz' : VarianceLE z' (ε ^ 2)) : φ (w + z) ≤ (1 - ε) * φ (w + z') + ε * B := by
  obtain ⟨g, A, rfl, hA⟩ := hw
  obtain ⟨h, Z, rfl, hZ⟩ := hz
  obtain ⟨h', Z', rfl, hZ'⟩ := hz'
  choose k' hk' using fun i => exists_smul_join (h i) (h' i)
  choose k hk using fun i => exists_smul_join (g i) (k' i)
  let point (a b : ℝ) (i : κ) := joinCoeffs (A i, joinCoeffs (a • Z i, b • Z' i))
  have split (a b : ℝ) : (mk fun i => k i • ofCoeffs (point a b i)) =
      (mk fun i => g i • ofCoeffs (A i)) +
        ((mk fun i => h i • ofCoeffs (a • Z i)) + mk fun i => h' i • ofCoeffs (b • Z' i)) := by
    simp only [mk_add, hk', hk, join_ofCoeffs, point]
  have mean : (1 - ε) • point 0 1 + ε • point ε⁻¹ (-((1 - ε) * ε⁻¹)) = point 1 0 := by
    funext i
    have first : (1 - ε) * 0 + ε * ε⁻¹ = 1 := by field_simp; ring
    have second : (1 - ε) * 1 + ε * -((1 - ε) * ε⁻¹) = 0 := by field_simp; ring
    simp only [point, Pi.add_apply, Pi.smul_apply, ← map_smul, ← map_add, Prod.smul_mk,
      Prod.mk_add_mk, smul_smul, ← add_smul, sub_add_cancel, first, second]
    rw [one_smul]
  have far : φ (mk fun i => k i • ofCoeffs (point ε⁻¹ (-((1 - ε) * ε⁻¹)) i)) ≤ B := by
    refine bound _ ⟨k, _, rfl, fun i => ?_⟩
    have first : ε⁻¹ ^ 2 * siteVariance (Z i) ≤ 1 := by
      rw [inv_pow]
      exact inv_mul_le_one_of_le₀ (hZ i) (sq_nonneg _)
    have second : ε⁻¹ ^ 2 * siteVariance (Z' i) ≤ 1 := by
      rw [inv_pow]
      exact inv_mul_le_one_of_le₀ (hZ' i) (sq_nonneg _)
    have third : (1 - ε) ^ 2 * (ε⁻¹ ^ 2 * siteVariance (Z' i)) ≤ 1 :=
      (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) siteVariance_nonneg) (by nlinarith)).trans
        second
    simp only [point, siteVariance_joinCoeffs, siteVariance_smul, neg_sq, mul_pow, mul_assoc]
    linarith [hA i]
  have key := (convex k).2 (Set.mem_univ (point 0 1))
    (Set.mem_univ (point ε⁻¹ (-((1 - ε) * ε⁻¹)))) (sub_nonneg.2 le) pos.le (sub_add_cancel 1 ε)
  rw [mean] at key
  beta_reduce at key
  rw [split 1 0, split 0 1] at key
  simp only [one_smul, zero_smul, ofCoeffs_zero, PartitionProfile.smul_zero, mk_zero, add_zero,
    zero_add, smul_eq_mul] at key
  exact key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left far pos.le))

end ProfileClass

open ProfileClass in
theorem apply_join_smul {κ : Type} [Finite κ] {F : (κ → PartitionProfile) → ℝ}
    (invariant : ∀ (g : Symmetry) x, F (fun i => g • x i) = F x)
    (convex : ∀ g : κ → LocalPerm,
      ConvexOn ℝ .univ fun ξ : κ → Site →₀ ℝ => F fun i => g i • ofCoeffs (ξ i))
    (bounded : ∀ S, ∃ B, ∀ (g : κ → LocalPerm) (ξ : κ → Site →₀ ℝ),
      (∀ i, siteVariance (ξ i) ≤ S) → F (fun i => g i • ofCoeffs (ξ i)) ≤ B)
    (g g' : Symmetry) (x y : κ → PartitionProfile) :
    F (fun i => join (g • x i) (g' • y i)) = F fun i => join (x i) (y i) := by
  let φ : ProfileClass κ → ℝ := Quotient.lift F fun x y ⟨k, hk⟩ =>
    (invariant (.ofLocalPerm k) x).symm.trans (congrArg F (funext hk))
  have turn {c : Fin 2 → ℝ≥0} (unit) (x : κ → PartitionProfile) :
      (mk fun i => Symmetry.rotation (c := c) unit • x i) = c 0 • mk x + c 1 • mk x :=
    congrArg mk (funext fun i => rotate_eq_join c (x i))
  have rotated (d₀ d₁ : ℝ≥0) (unit : d₀ ^ 2 + d₁ ^ 2 = 1) (m) : φ (d₀ • m + d₁ • m) = φ m := by
    obtain ⟨x, rfl⟩ := mk_surjective m
    exact (congrArg φ (turn (c := ![d₀, d₁]) unit x)).symm.trans (invariant _ x)
  have exchangedPairs (S : ℝ) : ∃ B, ∀ ε, 0 < ε → ε ≤ 1 → ∀ w z z', VarianceLE w S →
      VarianceLE z (ε ^ 2) → VarianceLE z' (ε ^ 2) → φ (w + z) ≤ (1 - ε) * φ (w + z') + ε * B := by
    obtain ⟨B, hB⟩ := bounded (S + 2)
    refine ⟨B, fun ε => exchange (φ := φ) convex ?_⟩
    rintro _ ⟨k, ξ, rfl, le⟩
    exact hB k ξ le
  have left (g : Symmetry) : ∀ (x : κ → PartitionProfile) (m : ProfileClass κ),
      φ ((mk fun i => g • x i) + m) = φ (mk x + m) := by
    refine g.induction_on (fun k x m => ?_) (fun c unit x m => ?_) fun a b ha hb x m => ?_
    · rw [sound (x := x) (y := fun i => Symmetry.ofLocalPerm k • x i) ⟨k, fun _ => rfl⟩]
    · rw [turn]
      exact apply_rotate_add isVarianceBound rotated exchangedPairs unit _ _
    · simp only [mul_smul]
      exact (ha _ m).trans (hb x m)
  change φ ((mk fun i => g • x i) + mk fun i => g' • y i) = φ (mk x + mk y)
  rw [left, add_comm, left, add_comm]

open Matrix ValuedModule

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  {f : LabelledMatrixFun O (PartitionProfile × ℝ)}

theorem join_smul_of_bounded (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (β : κ → ℝ) (bounded : ∀ S, ∃ B : ℝ, ∀ (g : κ → LocalPerm) (ξ : κ → Site →₀ ℝ),
      (∀ i, siteVariance (ξ i) ≤ S) → f v (frames g fun i => (ξ i, β i)) ≤ B)
    (g g' : Symmetry) (x y : κ → PartitionProfile) :
    f v (fun i => (join (g • x i) (g' • y i), β i)) = f v fun i => (join (x i) (y i), β i) := by
  refine apply_join_smul (F := fun x => f v fun i => (x i, β i))
    (fun k x => hf.invariant k hv fun i => (x i, β i)) (fun k => ⟨convex_univ, ?_⟩) bounded g g' x y
  intro ξ _ η _ a b ha hb sum
  have key := (hf.convexOn hv k).2 (Set.mem_univ fun i => (ξ i, β i))
    (Set.mem_univ fun i => (η i, β i)) ha hb sum
  have mean : (a • fun i => (ξ i, β i)) + (b • fun i => (η i, β i)) =
      fun i => ((a • ξ + b • η) i, β i) := by
    funext i
    simp [← add_mul, sum]
  rw [mean] at key
  exact key

theorem join_smul_of_tail (hf : IsConvexDegree f)
    (tail : ∀ g a, pairDegree f (frame g a) 0 ≤ laplace a) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (g g' : Symmetry) (x y : κ → PartitionProfile) (β : κ → ℝ) :
    f v (fun i => (join (g • x i) (g' • y i), β i)) = f v fun i => (join (x i) (y i), β i) :=
  join_smul_of_bounded hf hv β (exists_bound hf tail hv β) g g' x y

end ExactProducts
