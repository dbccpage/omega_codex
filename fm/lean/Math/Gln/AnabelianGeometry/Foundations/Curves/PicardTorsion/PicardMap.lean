import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.DegreeInvariance
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension

noncomputable section
namespace PadicSections
namespace G
namespace PicardMapConstantExtension
open PadicSections.B UltralimitFunctionField

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def ext (hM : IsModel k1 KK F1 F) (x : HPlace k1 F1) : HPlace KK F :=
  ((place_extension_of_linearDisjoint (fun ι b hb => linearIndependent_algebraMap_model hM ι b hb) hM).1 x).exists.choose

theorem ext_over (hM : IsModel k1 KK F1 F) (x : HPlace k1 F1) : Over x (ext hM x) :=
  ((place_extension_of_linearDisjoint (fun ι b hb => linearIndependent_algebraMap_model hM ι b hb) hM).1 x).exists.choose_spec

theorem principal_iff_mapDomain_principal (hM : IsModel k1 KK F1 F) (D : HDiv k1 F1) (hD : HDiv.deg D = 0) :
    D ∈ Prin k1 F1 ↔ D.mapDomain (ext hM) ∈ Prin KK F := by
  obtain ⟨hk1, hKK, hF1, hF, -, -⟩ := id hM
  have := hk1
  have := hKK
  obtain ⟨⟨g, hg⟩, -, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k1 F1 hF1
  obtain ⟨-, -, -, -, -, hd2, -⟩ := PadicSections.V.CBaseT_base KK F hF
  have hC2 := (finrank_and_genus_eq_of_constant_extension (k1 := k1) (KK := KK) (F1 := F1) (F := F) hM (ext hM) (ext_over hM)).1
  haveI hfd : FiniteDimensional k1 (LSp D) := (hg.1 D).1
  obtain ⟨hfd2, hrk⟩ := hC2 D hfd
  have hD2 : HDiv.deg (D.mapDomain (ext hM)) = 0 := by
    rw [PadicSections.G.DegreeZeroPrincipalCriterion.deg_mapDomain hd1 hd2, hD]
  rw [PadicSections.G.DegreeZeroPrincipalCriterion.principal_iff_riemannRochSpace_ne_bot hF1 hD, PadicSections.G.DegreeZeroPrincipalCriterion.principal_iff_riemannRochSpace_ne_bot hF hD2]
  rw [Ne, Ne, ← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, hrk]

theorem deg_ext (hM : IsModel k1 KK F1 F) (D : HDiv k1 F1) :
    HDiv.deg (D.mapDomain (ext hM)) = HDiv.deg D := by
  obtain ⟨hk1, hKK, hF1, hF, -, -⟩ := id hM
  have := hk1
  have := hKK
  obtain ⟨-, -, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k1 F1 hF1
  obtain ⟨-, -, -, -, -, hd2, -⟩ := PadicSections.V.CBaseT_base KK F hF
  exact PadicSections.G.DegreeZeroPrincipalCriterion.deg_mapDomain hd1 hd2 _ D

def extendDegreeZeroDivisor (hM : IsModel k1 KK F1 F) : DegreeZeroDivisors k1 F1 →+ DegreeZeroDivisors KK F where
  toFun D := ⟨(D : HDiv k1 F1).mapDomain (ext hM), by
    show HDiv.deg _ = 0
    rw [deg_ext hM]
    exact D.2⟩
  map_zero' := Subtype.ext (Finsupp.mapDomain_zero (f := ext hM))
  map_add' a b := Subtype.ext Finsupp.mapDomain_add

theorem deg0 {k F : Type} [Field k] [Field F] [Algebra k F] (D : DegreeZeroDivisors k F) :
    HDiv.deg (D : HDiv k F) = 0 := D.2

theorem coe_extendDegreeZeroDivisor (hM : IsModel k1 KK F1 F) (D : DegreeZeroDivisors k1 F1) :
    ((extendDegreeZeroDivisor hM D : DegreeZeroDivisors KK F) : HDiv KK F) = (D : HDiv k1 F1).mapDomain (ext hM) := rfl

def picMap (hM : IsModel k1 KK F1 F) : PicardZero k1 F1 →+ PicardZero KK F :=
  QuotientAddGroup.map _ _ (extendDegreeZeroDivisor hM) (by
    intro D hD
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    rw [coe_extendDegreeZeroDivisor]
    exact (principal_iff_mapDomain_principal hM D (deg0 D)).1 hD)

theorem picMap_mk (hM : IsModel k1 KK F1 F) (D : DegreeZeroDivisors k1 F1) :
    picMap hM (QuotientAddGroup.mk D) = QuotientAddGroup.mk (extendDegreeZeroDivisor hM D) := rfl

theorem picMap_inj (hM : IsModel k1 KK F1 F) : Function.Injective (picMap hM) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [picMap_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    rw [coe_extendDegreeZeroDivisor] at hx
    exact (principal_iff_mapDomain_principal hM D (deg0 D)).2 hx

theorem picMap_range (hM : IsModel k1 KK F1 F) (D : DegreeZeroDivisors KK F)
    (hZ : ∀ V ∈ (D : HDiv KK F).support, ¬ Off (F1 := F1) V) :
    QuotientAddGroup.mk D ∈ Set.range (picMap hM) := by
  classical
  have hC1 := place_extension_of_linearDisjoint (fun ι b hb => linearIndependent_algebraMap_model hM ι b hb) hM
  obtain ⟨hk1, -, hF1, -, -, -⟩ := id hM
  have := hk1
  obtain ⟨-, -, -, -, hinf, -, -⟩ := PadicSections.V.CBaseT_base k1 F1 hF1
  haveI : Nonempty (HPlace k1 F1) := Infinite.nonempty _
  let r : HPlace KK F → HPlace k1 F1 := fun V => Classical.epsilon (fun x => Over x V)
  have hr : ∀ V ∈ (D : HDiv KK F).support, ext hM (r V) = V := by
    intro V hV
    have hex : ∃ x, Over x V := (hC1.2 V).resolve_left (hZ V hV)
    have hov : Over (r V) V := Classical.epsilon_spec hex
    exact ((hC1.1 (r V)).unique (ext_over hM (r V)) hov)
  let D1 : HDiv k1 F1 := (D : HDiv KK F).mapDomain r
  have hD1 : D1.mapDomain (ext hM) = (D : HDiv KK F) := by
    rw [← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
    intro V hV
    exact hr V hV
  have hdeg : D1 ∈ DegreeZeroDivisors k1 F1 := by
    show HDiv.deg D1 = 0
    rw [← deg_ext hM, hD1]
    exact deg0 D
  refine ⟨QuotientAddGroup.mk ⟨D1, hdeg⟩, ?_⟩
  rw [picMap_mk]
  congr 1
  exact Subtype.ext (by rw [coe_extendDegreeZeroDivisor]; exact hD1)

end PicardMapConstantExtension
end G
end PadicSections
