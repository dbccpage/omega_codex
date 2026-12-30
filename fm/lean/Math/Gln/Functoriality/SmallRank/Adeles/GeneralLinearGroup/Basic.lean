import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
open MeasureTheory
noncomputable section
namespace SimpleTraceFormula
theorem soft : AdelicGroupProperties := fun _ _ _ _ =>
  { lgA := Soft.locallyCompactGroup_adelicGL, lgI := Soft.locallyCompactGroup_archimedeanGL, lgF := Soft.locallyCompactGroup_finiteAdelicGL, lgS := Soft.locallyCompactGroup_glAwayFromS, hasCompactOpenSubgroupBasis_local := Soft.locallyCompactGroup_localGL
    uhA := fun μ _ => Soft.isTwoSidedHaarMeasure_adelicGL μ, uhI := fun μ _ => Soft.isTwoSidedHaarMeasure_archimedeanGL μ, uhF := fun μ _ => Soft.isTwoSidedHaarMeasure_finiteAdelicGL μ
    uhS := fun S μ _ => Soft.isTwoSidedHaarMeasure_glAwayFromS S μ, localHaarTwoSided := fun v μ _ => Soft.isTwoSidedHaarMeasure_localGL v μ
    tdF := Soft.locallyProfinite_finiteAdelicGL, tdS := Soft.locallyProfinite_glAwayFromS, spl := Soft.exists_isSplitting_finiteAdelicGL, continuousLocalComponent := Soft.cpC, ext := Soft.finiteAdelicGL_ext_component
    ae := Soft.ae_K, glue := Soft.exists_finiteAdelicGL_component_eq, cptS := Soft.isCompact_restrictedProduct_set, one_locConstCompact := Soft.locConstCompact_unit_indicator, nhd := Soft.exists_product_nhds_one_subset
    cnt := Soft.countable_rationalLattice, disc := Soft.finite_isCompact_inter_rationalLattice, mem := Soft.mem_rationalLattice_iff_existsUnique, fd := fun hn c hc μ _ => Soft.fdX hn c hc μ
    closed := Soft.closedX, bump := Soft.exists_smooth_bump_archimedeanGL, smoothInverse := Soft.smooth_arch_continuous_conj_translate, cuspFn := Soft.cuspFnX
    aut := fun hn c hc μ _ σ => Soft.galoisConj_isAutomorphism_adelicGL hn c hc μ σ, wa := Soft.waX }
end SimpleTraceFormula
