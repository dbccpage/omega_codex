module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Presentation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

def transversalPoly {η : Type} (σ : Characteristic g 2 → Characteristic g M) :
    MvPolynomial (Characteristic g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def chPoly {η : Type} (n : (Characteristic g 2 → Characteristic g M) → ℤ) :
    MvPolynomial (Characteristic g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * transversalPoly σ

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

private theorem card_characteristic_two : Fintype.card (Characteristic g 2) = 4 ^ g := by
  simp only [Characteristic, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem isFractionOfDegree_allGen (i : P.Index) : IsFractionOfDegree (P.weight i) (P.allGen i) := by
  rcases i with a | y
  · exact isFractionOfDegree_algebraMap (isFormOfDegree_thetaNull M a)
  · exact P.isFraction y

private theorem thetaField_mem_modularSub (a : Characteristic g M) : thetaField M a ∈ modularSub g M :=
  Subalgebra.mem_map.2 ⟨thetaNull M a, thetaNull_mem_modularRing M a, rfl⟩

private theorem allGen_mem_modularField (i : P.Index) : P.allGen i ∈ modularField g M := by
  rcases i with a | y
  · exact modularSub_le_modularField g M (thetaField_mem_modularSub a)
  · exact P.mem_field y

private theorem isIntegral_allGen (i : P.Index) : IsIntegral (modularSub g M) (P.allGen i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨thetaField M a, thetaField_mem_modularSub a⟩ : modularSub g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (Characteristic g M) ℤ →+* modularSub g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨thetaField M a, thetaField_mem_modularSub a⟩
    have hφ : (algebraMap (modularSub g M) (BaseField g)).comp φ =
        eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem exists_aeval_int_eq (Q : MvPolynomial P.Index ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.Index ℤ), 0 < n ∧ aeval P.allGen G = n * aeval P.allGen Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (BaseField g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem isWeightedHomogeneous_chPoly (n : (Characteristic g 2 → Characteristic g M) → ℤ) :
    (chPoly (η := P.η) n).IsWeightedHomogeneous P.weight (4 ^ g) := by
  unfold chPoly
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.weight) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.Index ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.weight (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, card_characteristic_two, smul_eq_mul, mul_one] at h
  exact h

theorem aeval_transversalPoly (σ : Characteristic g 2 → Characteristic g M) :
    aeval P.allGen (transversalPoly (η := P.η) σ) =
      algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1 := by
  simp [transversalPoly, transversalElement, allGen, thetaField, map_prod]

theorem aeval_chPoly (n : (Characteristic g 2 → Characteristic g M) → ℤ) :
    aeval P.allGen (chPoly (η := P.η) n) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n) := by
  simp only [chPoly, chiCombinationForm, map_sum, map_mul, aeval_transversalPoly, eq_intCast, map_intCast]

theorem weightedHomogeneousComponent_mem_ideal {G : MvPolynomial P.Index ℤ} (hG : G ∈ P.ideal) (m : ℕ) :
    weightedHomogeneousComponent P.weight m G ∈ P.ideal := by
  exact RingHom.mem_ker.2 (weightedHomogeneousComponent_mem_ker P.isFractionOfDegree_allGen (RingHom.mem_ker.1 hG) m)

theorem isFractionOfDegree_aeval {G : MvPolynomial P.Index ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.weight d) : IsFractionOfDegree d (aeval P.allGen G) := by
  exact _root_.AbcNumberFields.ThetaHeights.isFractionOfDegree_aeval P.isFractionOfDegree_allGen hG

theorem exists_aeval_eq {F : BaseRing g} (hF : F ∈ modularRing g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.Index ℤ), 0 < n ∧
      aeval P.allGen G = n * algebraMap (BaseRing g) (BaseField g) F := by
  have hmem : algebraMap (BaseRing g) (BaseField g) F ∈ P.ring :=
    P.le_adjoin (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.exists_aeval_int_eq Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem exists_aeval_eq_of_isFormOfDegree {F : BaseRing g} (hF : F ∈ modularRing g M) {d : ℕ}
    (hd : IsFormOfDegree d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.Index ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.weight d ∧
      aeval P.allGen G = n * algebraMap (BaseRing g) (BaseField g) F := by
  obtain ⟨n, G, hn, e⟩ := P.exists_aeval_eq hF
  refine ⟨n, weightedHomogeneousComponent P.weight d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (BaseRing g) (BaseField g) F
  let s := insert d (Finset.range (weightedTotalDegree P.weight G + 1))
  let x : ℕ → BaseField g := fun m => aeval P.allGen (weightedHomogeneousComponent P.weight m G) +
    if m = d then ((-1 : ℤ) : BaseField g) * (((n : ℤ) : BaseField g) * y) else 0
  have hx : ∀ m ∈ s, IsFractionOfDegree m (x m) := by
    intro m _
    have hc := P.isFractionOfDegree_aeval
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.weight) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((isFractionOfDegree_algebraMap hd).intCast_mul n).intCast_mul (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.weight m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.weight m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have hzero : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := IsFractionOfDegree.eq_zero_of_sum_eq_zero hx hzero d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem aeval_mem_ring (G : MvPolynomial P.Index ℤ) : aeval P.allGen G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem aeval_mem_modularField (G : MvPolynomial P.Index ℤ) :
    aeval P.allGen G ∈ modularField g M ∧ IsIntegral (modularSub g M) (aeval P.allGen G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.allGen_mem_modularField i)
  · suffices h : aeval P.allGen G ∈ integralClosure (modularSub g M) (BaseField g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.isIntegral_allGen i)

end ThetaPresentation

end AbcNumberFields.ThetaHeights
