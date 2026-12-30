import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.StepWeights
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.Additivity
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.Splitting

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace MultisetEulerProduct

open SupportedGroupRingBracket BracketAtFixedPoints UnitMultisetProductFrobeniusPow PointwiseUnitMultisets PointExtensionValues ExtendedPointFrobenius BracketSumWeights

theorem eulerP {F : Type} [Field F] (M : Multiset Fˣ) :
    EulerProductSignedSet.euler (Finsupp.mapDomain (fun a : Fˣ => (a : F)) ((M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff) =
      ((M.map fun r : Fˣ => EulerProductSignedSet.oneSubU (r : F)).prod)⁻¹ := by
  induction M using Multiset.induction_on with
  | empty => simp [EulerProductAdditivity.euler_zero]
  | cons r M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, EulerProductAdditivity.euler_add, ih,
      MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, EulerProductAdditivity.euler_single, Multiset.map_cons,
      Multiset.prod_cons, mul_inv, zpow_neg, zpow_one]

theorem eulerM {F : Type} [Field F] (M : Multiset Fˣ) :
    ((EulerProductSignedSet.euler (Finsupp.mapDomain (fun a : Fˣ => (a : F))
        (-(M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff) : (PowerSeries F)ˣ) : PowerSeries F) =
      (M.map fun r : Fˣ => (1 - PowerSeries.C (r : F) * PowerSeries.X : PowerSeries F)).prod := by
  rw [MonoidAlgebra.coeff_neg, show Finsupp.mapDomain (fun a : Fˣ => (a : F))
      (-((M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff) =
      -Finsupp.mapDomain (fun a : Fˣ => (a : F)) ((M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff
      from map_neg (Finsupp.mapDomain.addMonoidHom _) _, EulerProductSplitting.euler_neg, eulerP, inv_inv,
    ← Units.coeHom_apply, map_multiset_prod, Multiset.map_map]
  congr 1

theorem rescale_C' {R : Type*} [CommRing R] (c a : R) : PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by
  ext m
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

variable (X : ExponentCalculusContext p l n π)

theorem finite_fixedPoints_point_frobenius_pow {M : ℕ} (hH : (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).HasPeriodicPoints) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) :
    ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ j)).Finite := by
  intro j hj
  have hdj : t.1.2.1 * j ∈ (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).Dg t.1.1 := hH.1.2.1 _ _ _ ht.1.1 hj
  have hF : {z | (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).fr t.1.1 (t.1.2.1 * j) z = z}.Finite := hH.1.2.2.2 _ _ hdj
  have hS : {z : CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1 | ((frA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1 t.1.2.1) ^ j) z = z}.Finite := by
    apply ((Set.finite_range (Sum.inl : Fin n → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1)).union (hF.image Sum.inr)).subset
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    rcases z with a | b
    · left; exact ⟨a, rfl⟩
    · right
      refine ⟨b, ?_, rfl⟩
      have h2 := hz
      rw [show frA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1 t.1.2.1 = Equiv.sumCongr 1 ((CurveFamilyPointData X.C X.PL X.Gla X.m X.b).fr t.1.1 t.1.2.1) from rfl, sumCongr_pow,
        ← hH.1.2.2.1 _ _ _ ht.1.1 hj] at h2
      exact Sum.inr_injective h2
  refine (Set.Finite.preimage (f := fun y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1 => y 0)
    (fun y _ y' _ h => funext fun i => by rw [Subsingleton.elim i 0]; exact h) hS).subset ?_
  intro y hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have h3 := congrFun hy 0
  rw [← piPow]
  exact h3

variable {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)
  (rh : ι → KKs (l := l) X.b X.q' → ℕ)

open Classical in
theorem extendedValue_ext (i : ι) {N : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (jj : ℕ)
    (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) :
    stepPlaceValue X H i be (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y)) =
      be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) *
        (if plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0) = Sum.elim (X.C.S t.1.1.s) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (pre X t)) X.c then 0 else
          valAt (plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0)) (H i (tsub X.C X.PL X.Gla X.m X.b (pre X t)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (pre X t)))) := by
  have e1 : ∀ j, furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y) (Fin.castSucc j) = furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t j := fun j => by
    show plH X.C X.PL X.Gla X.m X.b t.1.1 ((extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y).2 (Fin.castSucc j)) = plH X.C X.PL X.Gla X.m X.b t.1.1 (t.2 j)
    rw [ext_left]
  have e2 : ∀ j, furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y) (Fin.castAdd (N + 1) j) = furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (pre X t) j := fun j => by
    show plH X.C X.PL X.Gla X.m X.b t.1.1 ((extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y).2 (Fin.castAdd (N + 1) j)) = plH X.C X.PL X.Gla X.m X.b t.1.1 (t.2 (Fin.castAdd N j))
    rw [ext_pre]
  have e3 : furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y) (Fin.last (X.r₀ + N)) = plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0) := by
    show plH X.C X.PL X.Gla X.m X.b t.1.1 ((extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y).2 (Fin.last (X.r₀ + N))) = _
    rw [ext_last]
  simp only [stepPlaceValue, e1, e2, e3]
  rfl

open Classical in
theorem zw (hB : ExponentCalculusHypotheses X) (hZA : WeightZetaRules) (is : List ι) (i : ι) {N : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (hq : X.q' ∣ p ^ t.1.2.1 - 1)
    (hne : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ≠ 0) (k : KKs (l := l) X.b X.q')
    (hP : ∃ α, P5 X H rh (pre X t) i k α) (a : Fin ((is.map fun i => rh i k).prod)) :
    weightedOrbitZeta (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t) (ww X H rh i is be t ⟨k, a⟩) =
      ((al X H rh (pre X t) i k).map fun α : (kF (K := K) p)ˣ => (1 - PowerSeries.C ((ResidueUnitProductAt X H rh is t ⟨k, a⟩ : (IsLocalRing.ResidueField X.PP)) *
        ((chR X be t ^ (k : ℕ) : (IsLocalRing.ResidueField X.PP)ˣ) : (IsLocalRing.ResidueField X.PP)) * X.io t.1.1.s (α : kF (K := K) p)) * PowerSeries.X :
          PowerSeries (IsLocalRing.ResidueField X.PP))).prod := by
  have hex := ex_pos X hB t ht hq
  have hk := kpos X k
  have hm : (k : ℕ) * ((p ^ t.1.2.1 - 1) / X.q') ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  let G : (Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) → kF (K := K) p := fun y =>
    if plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0) = Sum.elim (X.C.S t.1.1.s) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (pre X t)) X.c then 0 else
      valAt (plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0)) (H i (tsub X.C X.PL X.Gla X.m X.b (pre X t)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (pre X t))) ^
        ((k : ℕ) * ((p ^ t.1.2.1 - 1) / X.q'))
  have hw : ww X H rh i is be t ⟨k, a⟩ = fun y => ((ResidueUnitProductAt X H rh is t ⟨k, a⟩ : (IsLocalRing.ResidueField X.PP)) *
      ((chR X be t ^ (k : ℕ) : (IsLocalRing.ResidueField X.PP)ˣ) : (IsLocalRing.ResidueField X.PP))) * (X.io t.1.1.s ∘ G) y := by
    funext y
    simp only [ww, Function.comp_apply, G]
    rw [extendedValue_ext X H i be t 1 y, Units.val_pow_eq_pow_val, chR_val X be t hne, mul_pow]
    split_ifs with hc
    · simp [zero_pow hm]
    · rw [map_mul, ← map_pow, ← pow_mul, mul_comm ((p ^ t.1.2.1 - 1) / X.q') (k : ℕ), mul_assoc]
  have hfin := finite_fixedPoints_point_frobenius_pow X (curveFamilyPointData_hyp2_of_HB X hB) t ht
  have s0 := (pointMultiset_spec X H rh (pre X t) i k hP).2.2 1 le_rfl
  rw [pow_one, mul_one] at s0
  have s : weightedOrbitZeta (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t) G = _ := s0
  rw [hw, (hZA (IsLocalRing.ResidueField X.PP) _ (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t) hfin).1 (X.io t.1.1.s ∘ G) _,
    ← (hZA (kF (K := K) p) _ (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t) hfin).2.2.2.2.1 _ (X.io t.1.1.s) G, s, multiset_bind_pure_coe_eq_map, Multiset.map_map,
    map_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  simp only [Function.comp_apply, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, rescale_C',
    PowerSeries.rescale_X, pow_one]
  ring

end MultisetEulerProduct
end HR
end G
end PadicSections
