import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.CharacterRestrictions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.Local.Well hiding isChar
open GeneralLinearForms.GoodFieldModel.Well

theorem s_well (M : Model) (R : M.Rules) (N : M.EmbeddingsMatchPlaces) : M.Well := by
  intro K _ _ φ γ hφ p t
  obtain ⟨-, -, T, L⟩ := R K
  replace L := (L p).1
  have ex : ∃ φ, M.Tr φ γ := ⟨φ, hφ⟩
  rw [Model.fam, dite_eq_left ex]
  have hψ := ex.choose_spec
  generalize ex.choose = ψ at *
  obtain ⟨⟨v, hv⟩, s⟩ := (N K).2 p t
  obtain ⟨dg, s⟩ := s v hv
  obtain ⟨_, ν, _, _, m⟩ := exists_mean (L.isOpen t).1
  obtain ⟨J, hJ⟩ := L.hom t
  have e := s_pos p (CompletionLanglandsSubgroup t) _ _ _ _ (isChar L t hψ.1.choose_spec) (isChar L t hφ.1.choose_spec)
    (dg.2.imp fun g h => ⟨h.1, (Int.natCast_pos.2 (deg_pos v)).trans_eq (And.right h).symm⟩) fun g hg => by
    obtain ⟨j, hj⟩ := exists_mul dg g hg
    have four := fun a b ha hb => m v _ _ (s _ _ (T.mul a (star b) γ _ ha (T.star b γ hb))) g j hj
    have int : ∀ a : C(M.H K, ℂ), Integrable (fun τ => a (J (g * ι τ))) ν := fun a => Factors.integrable ν (by fun_prop)
    have sq : ∀ u, (((ψ - φ) * star (ψ - φ)) u).re = normSq (ψ u - φ u) := fun u => congrArg re (mul_conj _)
    simp only [hJ] at four ⊢
    have := re_eq_zero ν (f := fun τ => ((ψ - φ) * star (ψ - φ)) (J (g * ι τ))) (by fun_prop) (fun τ => sq _ ▸ normSq_nonneg _) (by
      simp only [star_sub, mul_sub, sub_mul]
      simp only [ContinuousMap.sub_apply, integral_sub ((int _).sub' (int _)) ((int _).sub' (int _)), integral_sub (int _) (int _), four, hφ, hψ, sub_self]) ⟨1, (CompletionLanglandsSubgroup t).one_mem⟩
    rwa [show ι (t := t) ⟨1, (CompletionLanglandsSubgroup t).one_mem⟩ = 1 from rfl, mul_one, sq, normSq_eq_zero, sub_eq_zero] at this
  ext g
  by_cases h : g ∈ CompletionLanglandsSubgroup t
  · exact congrFun e ⟨g, h⟩
  · rw [L.off t _ g h, L.off t _ g h]

end GeneralLinearForms.GoodFieldModel
