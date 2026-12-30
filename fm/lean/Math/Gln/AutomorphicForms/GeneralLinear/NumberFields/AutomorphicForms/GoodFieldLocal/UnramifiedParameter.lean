import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.CharacterRestrictions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.UnramifiedParameter

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.Local.Well hiding isChar
open GeneralLinearForms.GoodFieldModel.Well

theorem s_good (M : Model) (R : M.Rules) (N : M.EmbeddingsMatchPlaces) (W : M.Well) : M.Good := by
  intro K _ _ Y γ hY ok p t v a hv ha
  obtain ⟨A, -, T, L⟩ := R K
  obtain ⟨wa, e⟩ := A.sat Y γ hY
  obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨wa, ok⟩
  obtain ⟨dg, s⟩ := ((N K).2 p t).2 v hv
  rw [W K φ γ hφ]
  have hL := e v a ha ▸ s φ γ hφ
  obtain ⟨b, hb, e⟩ := ha
  simp only [hY.1 _, neg_zero, Real.rpow_zero, ofReal_one, mul_one, Multiset.map_id'] at e
  refine Good.unr ((L p).1.isOpen t).1 dg ?_ hL fun z hz => ?_
  · convert isChar (L p).1 t (T.dim φ γ Y hφ hY).1
    rw [e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => (hb i).1
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 (e ▸ hz)
    exact Descent.unr K _ v _ (hb i) z hi

end GeneralLinearForms.GoodFieldModel
