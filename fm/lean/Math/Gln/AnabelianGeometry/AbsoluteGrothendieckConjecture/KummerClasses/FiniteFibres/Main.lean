import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FiniteFibres.Nullstellensatz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FiniteFibres.SmallValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FiniteFibres.ValuationBound
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
open NumberField IsDedekindDomain MvPolynomial
noncomputable section

theorem finiteFibreResidues_holds : FiniteFibreResidues := by
  classical
  intro K0 _ _ e m c s0 i0 j0 hij hZ
  obtain ⟨t, yΩ, N, q, hy0, hid⟩ := pow_prod_eq_sum_fibreEquations c s0 i0 j0 hij hZ
  set T : Finset (AlgebraicClosure K0) := Finset.univ.image yΩ ∪ Finset.univ.biUnion (fun a => (q a).coeffs)
  set K := IntermediateField.adjoin K0 (T : Set (AlgebraicClosure K0))
  haveI : FiniteDimensional K0 K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : NumberField K := NumberField.of_module_finite K0 K
  have hT : ∀ x ∈ T, x ∈ K := fun x hx =>
    IntermediateField.subset_adjoin K0 _ (Finset.mem_coe.mpr hx)
  have hlift : ∀ a, ∃ qK : MvPolynomial (Fin e × Fin (m + 2)) K,
      map (algebraMap K (AlgebraicClosure K0)) qK = q a := by
    intro a
    have : q a ∈ Set.range (map (algebraMap K (AlgebraicClosure K0))) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      exact ⟨⟨x, hT x (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩))⟩, rfl⟩
    exact this
  choose qK hqK using hlift
  let yK : Fin t → Kˣ := fun ν => Units.mk0 ⟨yΩ ν, hT _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ ν)))⟩
    (fun h => hy0 ν (congrArg Subtype.val h))
  have hy : ∀ ν, algebraMap K (AlgebraicClosure K0) ((yK ν : Kˣ) : K) = yΩ ν := fun ν => rfl
  have hc : ∀ x : K0, algebraMap K (AlgebraicClosure K0) (algebraMap K0 K x) = algebraMap K0 (AlgebraicClosure K0) x := fun x =>
    (IsScalarTower.algebraMap_apply K0 K (AlgebraicClosure K0) x).symm
  have hidK : (∏ ν, (X (s0, j0) - X (s0, i0) - C ((yK ν : Kˣ) : K))) ^ N =
      ∑ a, qK a * fibreEquations₂ (fun i j => algebraMap K0 K (c i j)) a := by
    apply map_injective (algebraMap K (AlgebraicClosure K0)) (algebraMap K (AlgebraicClosure K0)).injective
    simp only [map_pow, map_prod, map_sub, map_X, map_C, map_sum, map_mul, hqK, map_fibreEquations,
      hy, hc]
    exact hid
  obtain ⟨B, hB, hBv⟩ := valuation_eval_lt_one_of_pow_eq_sum _ qK _ N hidK
  refine ⟨K, inferInstance, inferInstance, algebraMap K0 K, t, yK,
    (fun R => Ideal.absNorm R.asIdeal) '' B, hB.image _, ?_⟩
  intro R hR p h01 hv
  have hRB : R ∉ B := fun h => hR ⟨R, h, rfl⟩
  have h1 := hBv R hRB (fun q => p q.1 q.2) (valuation_eval_fibreEquations_lt_one _ R p h01 hv)
  simp only [map_prod, map_sub, eval_X, eval_C] at h1
  by_contra hno
  refine absurd h1 (not_lt.mpr (Finset.one_le_prod' fun ν _ => ?_))
  have := not_lt.mp fun h => hno ⟨ν, h⟩
  rw [Valuation.map_sub_swap] at this
  push_cast at this
  exact this
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
