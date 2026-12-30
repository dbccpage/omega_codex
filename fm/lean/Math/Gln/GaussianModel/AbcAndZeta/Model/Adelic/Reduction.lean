import Gln.ForMathlib.Field.MonicRoots
import Gln.ForMathlib.NumberField.Prime.Large
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Degree.Convexity
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Defs

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule IntegralStructure

variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K) (v : ResiduePoint (𝓞 K))

theorem PlaceModule.exists_ringHom_comp_eq_algebraMap (P : PlaceModule (𝓞 (AlgebraicClosure K)))
    [P.IsValuedBy fun a : 𝓞 K => v.ideal.ord (a : K)] :
    ∃ ℓ : _ →+* _ ⧸ (P.ballInterval 1).annihilator, ℓ.comp v.toResidue = algebraMap .. := by
  let I := (P.ballInterval 1).annihilator
  have proper : 1 ∉ I := fun mem => by
    have le : P.ball 0 Unit ≤ P.ball (1 : ℕ) Unit :=
      Sub.one_mem_hom_iff_le.1 (by simpa only [one_smul] using! mem Unit Unit 1)
    simpa [val_ball, one_pos.not_ge] using MetricLattice.val_mono le
  have above : v.ideal.asIdeal ≤ RingHom.ker ((Ideal.Quotient.mk I).comp (algebraMap ..)) :=
    fun c zero => by
    obtain rfl | ne := eq_or_ne c 0
    · simp
    refine Ideal.Quotient.eq_zero_iff_mem.2 fun ι κ _ _ t => ?_
    have order : 1 ≤ v.ideal.ord (c : K) := (v.ideal.one_le_ord_algebraMap_iff ne).2 zero
    change _ ∈ (P.ball 0 ι).hom (P.ball (1 : ℕ) κ)
    exact Sub.hom_mono le_rfl
      (ball_antitone (by simpa using mod_cast order)) (smul_mem_ball_hom c t 0)
  let := v.toResidue.toAlgebra
  have over_int : Algebra.IsIntegral ℤ (AlgebraicClosure (ZMod v.p)) := .trans (ZMod v.p)
  have : Algebra.IsIntegral (𝓞 K) (AlgebraicClosure (ZMod v.p)) := .tower_top ℤ
  exact RingHom.exists_extension_quotient_ringOfIntegers (I.ne_top_iff_one.2 proper) _ above

namespace AdelicModel

local notation "r" => reductionAlong (LocalLattices.toIntegralStructure (A.lattices v.ideal)) 1
  (Exists.choose_spec (exists_ringHom_comp_eq_algebraMap v _))

noncomputable def fibre : GaussianModel (AlgebraicClosure (ZMod v.p)) where
  M := _
  action := (A.lattices v.ideal).placeAction.onAdicQuotientOver _
  filtration x := (r).mapFiltration (A.filtration x)
  filtration_smul g x := by
    rw [A.filtration_smul,
      (r).mapFiltration_action (isEquivariant_reductionAlong 1 _ (A.lattices _).isEquivariant)]
  filtration_nnreal_smul c x := by rw [A.filtration_nnreal_smul, (r).mapFiltration_smul]
  filtration_ofCoeffs_add ξ η := RealFiltration.eq_coneAdd_of_step_mem_uIcc fun a b =>
    Set.mem_uIcc_of_apply Subquotient.coe_le_coe (A.lattice_step_mem_uIcc _ ξ η a b)
  tail_le x t := by
    simpa only [Reduction.mapFiltration, RealFiltration.layerCakeIntegrand_val_map,
      RealFiltration.norm_map] using A.tail_le x t

noncomputable def reductionAt : A.M.Reduction v.toResidue (A.fibre v).M := r

theorem isEquivariant_reductionAt : (A.reductionAt v).IsEquivariant A.action (A.fibre v).action :=
  isEquivariant_reductionAlong 1 _ (A.lattices v.ideal).isEquivariant

theorem dist_reductionAt_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 K)) (S) :
    dist ((A.reductionAt v).app (S.map (t.mapAlgebraMap K)))
      (((A.reductionAt v).app S).map (t.map v.toResidue)) =
        (A.lattices v.ideal).truncatedIndex t S 1 := by
  simpa using! (A.lattices v.ideal).mul_dist_map 1 _ t S

end AdelicModel
