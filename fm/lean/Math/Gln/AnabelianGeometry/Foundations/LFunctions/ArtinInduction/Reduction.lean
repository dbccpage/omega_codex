import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem nonempty_algEquiv_closure_fixedField (K : Type) [Field K] (H : Subgroup (HE.GK K)) :
    Nonempty (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K) := by
  have : IsAlgClosure (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)⟩
  exact ⟨IsAlgClosure.equiv (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (HE.Cl K)⟩

theorem isIdDiv_piE {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) (D : B.HDiv ka K) :
    IsIdDiv (piE pi D) D := by
  intro V t ht
  have he : V.1.valuation (pi V : K) = V.1.valuation t :=
    le_antisymm (ht.2 _ (hpi V).1) ((hpi V).2 _ ht.1)
  show V.1.valuation ((pi V ^ D V : Kˣ) : K) = _
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, he]

theorem artinReductionToFixedField_of (hFld : FixedFieldIsFunctionField₂) (hEnvP : ArtEnv) (hCh : ExistsTwistedNormPullback) (hInd : ArtinInductionPowerSumFormula) (hurwitzStatement : UnramifiedHurwitzFormula)
    (hGs : EpsilonRatioRootOfUnity) (hDeg1 : ExistsDivisorDegreeOne) : ArtinReductionToFixedField := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M x0 ch hx0 hx0d hH hT
  obtain ⟨ka', _, _, i, hK', hcard, hfin⟩ := hFld l p hp hlp ka K hEnv.1 N hNo hlN C
  obtain ⟨g', K0', om', ψ', pi', hEnv'⟩ := hEnvP l ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK'
  obtain ⟨j⟩ := nonempty_algEquiv_closure_fixedField K (preimageSubgroupGalois N C)
  have hpi' := hEnv'.2.2.2
  obtain ⟨M', ch', a, hOK, hord⟩ := hCh l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi'
  have hI := hInd l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' M' ch' hOK
  have hU := hurwitzStatement l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' M' ch' hOK
  obtain ⟨k, hk0, hk⟩ := hGs l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' M' ch' hOK
  obtain ⟨D1, hD1⟩ := hDeg1 ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK'
  exact ⟨ka', OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g', K0', om', ψ', pi', hEnv', M', ch', i, a, hOK.1, hcard,
    fun m hm => (hI m hm).1, fun m hm => (hI m hm).2, hU, ⟨k, hk0, hk⟩, hord,
    piE pi' D1, D1, isIdDiv_piE pi' hpi' D1, hD1⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
