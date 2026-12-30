import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem exists_place_over_point₃ (b : K) : ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O (algebraMap K Ω b) := by
  obtain ⟨V, hV⟩ := FunctionFieldAdelesRiemannRoch.in_exists_zero (k := AA K Ω) (algebraMap K (AA K Ω) b)
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (M := RatFunc (AA K Ω)) (Ω := Ω) V.1
  have hm : ∀ f : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω f ∈ O ↔
      f ∈ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := fun f => Iff.rfl
  have hc : ∀ c : K, algebraMap K Ω c ∈ O := fun c => by
    have e : algebraMap K Ω c = algebraMap (RatFunc (AA K Ω)) Ω
        (algebraMap (AA K Ω) (RatFunc (AA K Ω)) (algebraMap K (AA K Ω) c)) := by
      rw [← IsScalarTower.algebraMap_apply (AA K Ω) (RatFunc (AA K Ω)) Ω,
        ← IsScalarTower.algebraMap_apply K (AA K Ω) Ω]
    rw [e, hm, hO]; exact V.2.1 _
  refine ⟨O, isAlgebraic_algebraMap b, hc, ?_⟩
  have e : algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω b =
      algebraMap (RatFunc (AA K Ω)) Ω (xm (algebraMap K (AA K Ω) b)) := by
    rw [algebraMap_xm_eq_X_sub, ← IsScalarTower.algebraMap_apply K (AA K Ω) Ω]
  rw [e, ValuationSubring.mem_nonunits_iff, FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O ((map_ne_zero _).2 (xm_ne_zero _)), ← map_inv₀, hm, hO,
    FunctionFieldAdelesRiemannRoch.mem_iff_ord, FunctionFieldAdelesRiemannRoch.ord_inv]
  have : 0 < FunctionFieldAdelesRiemannRoch.ord V (xm (algebraMap K (AA K Ω) b)) := hV
  omega

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] in
theorem exists_pow_apply_eq_self₂ (ν : Ω ≃ₐ[RatFunc K] Ω) (z : Ω) : ∃ n : ℕ, 0 < n ∧ (ν ^ n) z = z := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  have hint : IsIntegral (RatFunc K) z := Algebra.IsIntegral.isIntegral z
  have hp : minpoly (RatFunc K) z ≠ 0 := minpoly.ne_zero hint
  have : Finite ((minpoly (RatFunc K) z).rootSet Ω) := (Polynomial.rootSet_finite _ Ω).to_subtype
  let f : ℕ → (minpoly (RatFunc K) z).rootSet Ω := fun i => ⟨(ν ^ i) z, by
    rw [Polynomial.mem_rootSet]; refine ⟨hp, ?_⟩
    rw [show (ν ^ i) z = (ν ^ i).toAlgHom z from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have key : ∀ i j : ℕ, i < j → f i = f j → ∃ n : ℕ, 0 < n ∧ (ν ^ n) z = z := fun i j hij h => by
    have h' : (ν ^ i) z = (ν ^ j) z := congrArg Subtype.val h
    refine ⟨j - i, Nat.sub_pos_of_lt hij, (ν ^ i).injective ?_⟩
    rw [← AlgEquiv.mul_apply, pow_mul_pow_sub ν hij.le, h']
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j h hij
  · exact key j i h hij.symm

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem pow_apply_eq_pow_mul_of_apply_eq_mul {γ : Ω ≃ₐ[RatFunc K] Ω} {u r : Ω} (hu : γ u = u) (hr : γ r = u * r) (j : ℕ) :
    (γ ^ j) r = u ^ j * r ∧ (γ ^ j) u = u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih.1, ih.2, map_mul, map_pow, hu, hr, pow_succ,
      mul_assoc]
    exact ⟨rfl, rfl⟩

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem zpow_apply_eq_zpow_mul {γ : Ω ≃ₐ[RatFunc K] Ω} {u r : Ω} (hu0 : u ≠ 0) (hu : γ u = u) (hr : γ r = u * r) (m : ℤ) :
    (γ ^ m) r = u ^ m * r := by
  cases m with
  | ofNat j => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact (pow_apply_eq_pow_mul_of_apply_eq_mul hu hr j).1
  | negSucc j =>
    rw [zpow_negSucc, zpow_negSucc]
    obtain ⟨h1, h2⟩ := pow_apply_eq_pow_mul_of_apply_eq_mul hu hr (j + 1)
    apply (γ ^ (j + 1)).injective
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, map_mul, map_inv₀, map_pow, h2, h1,
      inv_mul_cancel_left₀ (pow_ne_zero _ hu0)]

end
end
end AbsoluteGrothendieck.GenusZeroProLGluing
