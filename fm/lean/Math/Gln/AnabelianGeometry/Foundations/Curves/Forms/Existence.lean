import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import Gln.AnabelianGeometry.Foundations.Curves.Forms.SeparableClosure
import Gln.AnabelianGeometry.Foundations.Curves.Forms.FrobeniusTwist
import Gln.AnabelianGeometry.Foundations.Curves.Forms.Properties
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Composition
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.FiniteExtension

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FormExistence

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def phi (K'' : IntermediateField K Ω) (hK : K'' ≤ k0 K k Ω) : K'' →+* k :=
  let f := IsScalarTower.toAlgHom K k Ω
  let ψ : K'' →+* f.range :=
    { toFun := fun x => ⟨x.1, (AlgHom.mem_range _).2 (AlgHom.mem_fieldRange.1 (hK x.2))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  ((AlgEquiv.ofInjectiveField f).symm : f.range →+* k).comp ψ

theorem phi_spec (K'' : IntermediateField K Ω) (hK : K'' ≤ k0 K k Ω) (x : K'') :
    algebraMap k Ω (phi K'' hK x) = x.1 := by
  let f := IsScalarTower.toAlgHom K k Ω
  have key : ∀ z : f.range, f ((AlgEquiv.ofInjectiveField f).symm z) = z := fun z =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField f).apply_symm_apply z)
  exact key _

theorem curveForm_existence_of_curveMapExistence (hGx : PadicSections.G.ZarhinThetaJacobians.FunctionFieldBecomesCurve) (hEx2 : CurveMapExistence) (hUpJ : UpJ) (hGnB : GnB) : FmE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hfg hU hU' Fk _ _ M F₀ hM hKf
  obtain ⟨hFF, hMd, hLk⟩ := hM
  have hg := hGnB p k Ω hp hU' Fk M ⟨hFF, hMd, hLk⟩
  obtain ⟨K', hK'k, hK'fin, hK'⟩ := hGx p K k Ω hp hU Fk F₀ M.C.g hFF hg hMd.1.2.2.1 hKf
  obtain ⟨C'', j, e, hC'', -, hLk''⟩ := hK' K' hK'k le_rfl hK'fin
  letI : Algebra K' k := (phi K' hK'k).toAlgebra
  haveI : IsScalarTower K' k Ω := IsScalarTower.of_algebraMap_eq fun x => (phi_spec K' hK'k x).symm
  haveI : IsScalarTower K K' k := IsScalarTower.of_algebraMap_eq fun c => by
    apply (algebraMap k Ω).injective
    rw [← IsScalarTower.algebraMap_apply K k Ω]
    show _ = algebraMap k Ω (phi K' hK'k _)
    rw [phi_spec]
    rfl
  have hU'' : IsUniversalDomain p K' k Ω := PadicSections.G.ZarhinThetaJacobians.universalDomainFiniteExtension_holds p K K' k Ω hU hK'fin
  have hfg' := PadicSections.G.ZarhinThetaJacobians.zKOfFg_holds K K' hK'fin hfg
  have hk0 : k0 K' k Ω = IntermediateField.extendScalars hK'k := by
    ext x
    simp only [k0, AlgHom.mem_fieldRange, IntermediateField.mem_extendScalars,
      IsScalarTower.coe_toAlgHom']
  obtain ⟨hUp1, -, -, hUp4⟩ := hUpJ p K' k Ω hp hU'' C''
  have hupk := hUp1 hC''.1
  have hLkU := hUp4 hC''.1 M.C.g Fk j e (hk0 ▸ hLk'')
  have hFmG := PadicSections.G.Mv.curveForm_properties_of_hypothesis hUpJ p K' k Ω hp hU'' C'' hC''.1
  obtain ⟨J, hJ1, -, -, -, -⟩ := hEx2 p k Ω hp hU' M.C (Cv.curveAlgebraicBaseChange k C'') hMd.1 hupk M.C.g M.C.g Fk Fk
    hFF hFF M.j M.e j e hLk hLkU (AlgHom.id k Fk)
  have hJc : (J : M.C.F →+* (Cv.curveAlgebraicBaseChange k C'').F).comp M.j = j := (hJ1 J).2 rfl
  have hg2 : (Cv.curveAlgebraicBaseChange k C'').g = M.C.g := hLkU.2.1
  have hLkU' : ZarhinThetaJacobians.CarriesFunctionFieldToCurve (Cv.curveAlgebraicBaseChange k C'') (k0 k k Ω) (Cv.curveAlgebraicBaseChange k C'').g j e := by rw [hg2]; exact hLkU
  have hTw := (PadicSections.G.Mv.frobeniusTwistComposition_of_curveMapExistence hEx2).2.1 p k Ω hp hU' M.C (Cv.curveAlgebraicBaseChange k C'') hMd.1 hupk Fk hFF
    M.j M.e j e hLk hLkU' J hJc
  have : CharP K' p := hU''.1
  have : IsAlgClosure K' k := hU''.2.1
  have hSL := SeparableClosureProperties.sl_sep (K₂ := K') (k := k) hp
  have hAr := SeparableClosureProperties.ar_separableClosure_of_fg (K₂ := K') (k := k) hfg'
  have hle : Lpw p 0 (separableClosure K' k).toSubfield ≤ (separableClosure K' k).toSubfield := by
    rw [Lpw, Subfield.closure_le]
    rintro x ⟨c, hc, rfl⟩
    simpa using hc
  obtain ⟨F₂, hF₂⟩ := PadicSections.G.Mv.InverseFrobeniusTwist.curveFormOfPairProperty_holds p k Ω hp hU' M.C (Cv.curveAlgebraicBaseChange k C'') hMd.1 hupk _ _ _ 0 J
    hSL hSL hFmG hle hTw
  exact ⟨_, F₂, hSL, hAr, hF₂⟩

end FormExistence

end PadicSections.G.Mv
