import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LinearDisjointness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtension

namespace AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
open AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial

section
variable {k k' : Type} [Field k] [Field k'] [CharZero k] [CharZero k'] [IsAlgClosed k] [Algebra k k']

theorem irreducible_map_constExt (P : (RatFunc k)[X]) (hP : P.Monic) (hirr : Irreducible P) :
    Irreducible (P.map (constExt k k')) := by
  let : Algebra (RatFunc k) (RatFunc k') := (constExt k k').toAlgebra
  have hinj : Function.Injective (constExt k k') := (constExt k k').injective
  have hdeg : (P.map (constExt k k')).natDegree = P.natDegree := natDegree_map_eq_of_injective hinj P
  have hPpos : 0 < P.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  have hnu : ¬ IsUnit (P.map (constExt k k')) :=
    not_isUnit_of_natDegree_pos _ (by rw [hdeg]; exact hPpos)
  have hne : P.map (constExt k k') ≠ 0 := (hP.map _).ne_zero
  obtain ⟨Q, hQi, hQd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  have hQ0 : Q ≠ 0 := hQi.ne_zero
  have hu : IsUnit (C (Q.leadingCoeff)⁻¹) :=
    isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hQ0)))
  have hQ1m : (Q * C (Q.leadingCoeff)⁻¹).Monic := monic_mul_leadingCoeff_inv hQ0
  have hQ1i : Irreducible (Q * C (Q.leadingCoeff)⁻¹) := (irreducible_mul_isUnit hu).2 hQi
  have hQ1d : Q * C (Q.leadingCoeff)⁻¹ ∣ P.map (constExt k k') :=
    (associated_mul_unit_left Q _ hu).dvd.trans hQd
  have hcoef : ∀ n, (Q * C (Q.leadingCoeff)⁻¹).coeff n ∈ Set.range (constExt k k') := fun n =>
    disj_ratfunc _ (isIntegral_coeff_of_dvd P _ hP hQ1m hQ1d n)
  obtain ⟨Q0, hyp257, hyp256, hQ0m⟩ :=
    lifts_and_natDegree_eq_and_monic (lifts_iff_coeff_lifts _ |>.2 hcoef) hQ1m
  have hdvd : Q0 ∣ P := (map_dvd_map (constExt k k') hinj hQ0m).1 (hyp257 ▸ hQ1d)
  have hQ0notUnit : ¬ IsUnit Q0 := not_isUnit_of_natDegree_pos _ (by
    rw [hyp256]; exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hQ1i))
  obtain ⟨r, hr⟩ := hdvd
  have hru : IsUnit r := (hirr.isUnit_or_isUnit hr).resolve_left hQ0notUnit
  have hass : Associated Q0 P := ⟨hru.unit, hr.symm⟩
  have heq : Q0 = P := eq_of_monic_of_associated hQ0m hP hass
  rw [← heq, hyp257]
  exact hQ1i
end

theorem constantClassDimensionBound_holds₃ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] : ConstantClassDimensionBound k M := by
  intro k' _ _ _ _
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) M
  have hint : IsIntegral (RatFunc k) pb.gen := IsIntegral.of_finite _ _
  have hPm : (minpoly (RatFunc k) pb.gen).Monic := minpoly.monic hint
  have hirr := irreducible_map_constExt (k' := k') _ hPm (minpoly.irreducible hint)
  have : Fact (Irreducible ((minpoly (RatFunc k) pb.gen).map (constExt k k'))) := ⟨hirr⟩
  let : Algebra (RatFunc k) (AdjoinRoot ((minpoly (RatFunc k) pb.gen).map (constExt k k'))) :=
    ((algebraMap (RatFunc k') _).comp (constExt k k')).toAlgebra
  have hroot : aeval (AdjoinRoot.root ((minpoly (RatFunc k) pb.gen).map (constExt k k')))
      (minpoly (RatFunc k) pb.gen) = 0 := by
    rw [aeval_def]
    have e : eval₂ (algebraMap (RatFunc k) (AdjoinRoot ((minpoly (RatFunc k) pb.gen).map (constExt k k'))))
        (AdjoinRoot.root _) (minpoly (RatFunc k) pb.gen) =
        eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _) ((minpoly (RatFunc k) pb.gen).map (constExt k k')) := by
      rw [eval₂_map]
      rfl
    rw [e, AdjoinRoot.eval₂_root]
  have hne : (minpoly (RatFunc k) pb.gen).map (constExt k k') ≠ 0 := hirr.ne_zero
  have : FiniteDimensional (RatFunc k') (AdjoinRoot ((minpoly (RatFunc k) pb.gen).map (constExt k k'))) :=
    (AdjoinRoot.powerBasis hne).finite
  refine ⟨AdjoinRoot ((minpoly (RatFunc k) pb.gen).map (constExt k k')), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, (pb.lift _ hroot).toRingHom, ⟨?_, ?_, ?_⟩⟩
  · intro g
    exact (pb.lift _ hroot).commutes g
  · intro c
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) M c]
    change (pb.lift _ hroot) (algebraMap (RatFunc k) M (algebraMap k (RatFunc k) c)) = _
    rw [(pb.lift _ hroot).commutes]
    change algebraMap (RatFunc k') _ (constExt k k' (algebraMap k (RatFunc k) c)) = _
    rw [ext_constExt_C, ← IsScalarTower.algebraMap_apply]
  · rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_map_eq_of_injective (constExt k k').injective, pb.finrank, pb.natDegree_minpoly]

end AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
