import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility

open Complex

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open GeneralLinearForms.LocalBijection

namespace Good
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ H V}

theorem irred_iff : SymplecticTransfer.Irred π ↔ π.IsIrreducible := by
  constructor
  · rintro ⟨_, h⟩
    exact { exists_pair_ne := ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule e)⟩
            eq_bot_or_eq_top W := (h W.toSubmodule fun g _ hx => W.apply_mem_toSubmodule g hx).imp Subrepresentation.ext Subrepresentation.ext }
  · refine fun h => ⟨by_contra fun z => ?_, fun W hW => (eq_bot_or_eq_top (⟨W, fun g x => hW g x⟩ : Subrepresentation π)).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)⟩
    have := not_nontrivial_iff_subsingleton.1 z
    exact bot_ne_top (α := Subrepresentation π) (Subrepresentation.ext (Subsingleton.elim _ _))

end Good

theorem s_good : St_good := fun x n => by
  refine ⟨fun hn ρ g => ⟨⟨⟨ρ.Y, ρ.π, g.1, fun U => ?_⟩, hn, Good.irred_iff.1 g.2⟩, rfl⟩,
    fun π π' => ⟨⟨π.adm.1, Good.irred_iff.2 π.irr⟩, fun ⟨e⟩ => ⟨e.toLinearEquiv, fun g y => LinearMap.congr_fun (e.isIntertwining' g) y⟩, fun s ⟨e, he⟩ => ⟨e, fun g y => ?_⟩⟩⟩
  · obtain ⟨W, _, hW⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL _ ρ.π g.1 g.2).2 U U.isOpen
    exact Submodule.finiteDimensional_of_le (Submodule.span_le.2 hW)
  · have pos : 0 < ‖g.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det g).ne_zero
    refine (map_smul e _ _).trans (Eq.trans ?_ (he g y).symm)
    congr 1
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 pos.ne'), ← ofReal_log pos.le, mul_comm]
    rfl

end GeneralLinearForms.LocalLanglandsComparisonSteps
