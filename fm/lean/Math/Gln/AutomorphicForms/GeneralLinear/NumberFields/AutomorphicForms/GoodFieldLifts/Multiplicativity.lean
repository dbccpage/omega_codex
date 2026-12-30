import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.Signs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.AutomorphicInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.LocalBaseChange

open NumberField Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

theorem isRecAt (M : Model) (A : ArchFamily) (h : GoodFieldModelHypotheses M) (K : Type) [Field K] [NumberField K] (gK : GoodField K) (i : LocalInductionOnAdmissible K M.fam A) : IsRecAt K M.fam := by
  refine ⟨fun p t Y γ hY => h.char K p t Y γ hY (.inl gK), fun p t v γ wa => h.factor K p t v γ wa (.inl gK), fun γ δ a b => ?_, fun E _ _ _ => ?_⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨a, .inl gK⟩
    obtain ⟨ψ, hψ⟩ := (M.aut K δ).1 ⟨b, .inl gK⟩
    have m := (h.rules K).2.2.1.mul _ _ _ _ hφ hψ
    refine ⟨((M.aut K _).2 ⟨_, m⟩).1, fun p t g hg => ?_⟩
    obtain ⟨J, hJ⟩ := ((h.rules K).2.2.2 p).1.hom t
    beta_reduce
    rw [h.well K _ _ m, h.well K _ _ hφ, h.well K _ _ hψ]
    exact (hJ _ ⟨g, hg⟩).trans (congrArg₂ (· * ·) (hJ _ ⟨g, hg⟩) (hJ _ ⟨g, hg⟩)).symm
  · have o := (h.rules E).2.2.1.one
    obtain ⟨wa, ok⟩ := (M.aut E _).2 ⟨_, o⟩
    obtain ⟨wi, e, -⟩ := i E _ wa ok
    refine ⟨wi, fun p t g hg => (e p t g hg).trans ?_⟩
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    obtain ⟨J, hJ⟩ := ((h.rules E).2.2.2 p).1.hom t'
    beta_reduce
    rw [h.well E _ _ o, Nat.cast_one]
    exact hJ _ ⟨g, (Finset.mem_filter.1 ht').2.2⟩

theorem s_lifts_of (fn : St_infty → ∀ M (P : RealPlace M) (A : ArchFamily), GoodFieldModelHypotheses M → P.Natural → P.Gives A → IsArchOnAdmissible A → ∀ (K : Type) [Field K] [NumberField K], GoodField K →
    FunctorialOnAdmissible K M.fam ∧ FunctorialInfOnAdmissible K A ∧ LiftsRec K M.fam ∧ LGroupLiftsOnAdmissible K M.fam) : St_lifts := fun l M P A h n g a K _ _ gK =>
  have f := fn l M P A h n g a K gK
  have i := localInduction M A h a K gK f.1 f.2.1
  ⟨f, s_signs M.fam A K f.1 f.2.1, i, fun E _ _ _ gE => localBaseChange M P A h n g K E gK gE, isRecAt M A h K gK i⟩

end GeneralLinearForms.GoodFieldModel
