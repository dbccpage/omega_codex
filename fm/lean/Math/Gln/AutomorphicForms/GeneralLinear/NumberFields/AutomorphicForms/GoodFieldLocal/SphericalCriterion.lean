import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.CharacterRestrictions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.UnramifiedCriterion

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.Local.Well hiding isChar
open GeneralLinearForms.GoodFieldModel.Well

theorem s_sph (M : Model) (R : M.Rules) (N : M.EmbeddingsMatchPlaces) (W : M.Well) (G : M.Good) (K : Type) [Field K] [NumberField K] (gd : GoodField K) :
    Spherical K M.fam := by
  intro γ wa
  obtain ⟨A, -, T, L⟩ := R K
  obtain ⟨Y, hY, full⟩ := A.full γ wa
  obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨wa, .inl gd⟩
  refine ⟨Y, hY, fun p t v hv a => ⟨G K Y γ hY (.inl gd) p t v a hv, fun h => ?_⟩⟩
  obtain ⟨dg, s⟩ := ((N K).2 p t).2 v hv
  simp only [W K φ γ hφ] at h
  obtain ⟨rfl, c, n⟩ := UnramifiedCriterion.roots ((L p).1.isOpen t).1 dg (isChar (L p).1 t (T.dim φ γ Y hφ hY).1) (s φ γ hφ) h
  exact (full v).2 c n

end GeneralLinearForms.GoodFieldModel
