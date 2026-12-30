import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Compositum
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.IntermediateFieldCriterion
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Subfields

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B

theorem intermediateField_fg_of_finiteDimensional₃ {L A : Type} [Field L] [Field A] [Algebra L A] (E : IntermediateField L A)
    [FiniteDimensional L E] : E.FG := by
  refine IntermediateField.fg_of_fg_toSubalgebra E (Subalgebra.fg_of_fg_toSubmodule ?_)
  have : Module.Finite L (Subalgebra.toSubmodule E.toSubalgebra) := inferInstanceAs (Module.Finite L E)
  exact Module.Finite.iff_fg.1 this

theorem one_mem_inertia {L A : Type} [Field L] [Field A] [Algebra L A] (E : IntermediateField L A)
    (W : ValuationSubring E) : (1 : E ≃ₐ[L] E) ∈ galoisInertiaSet L E W :=
  ⟨fun _ => Iff.rfl, fun a _ => by simp⟩

theorem towerUnramifiedOutside_holds : TowerUnramifiedOutside := by
  intro k L A _ _ _ _ _ l S hb
  obtain ⟨hk, hF, -, halg, -, -⟩ := hb
  haveI := hk
  haveI := halg
  set ι := {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} with hι
  let Ei : ι → IntermediateField L A := fun E => E.1
  have hT : twT k L A l S = ⨆ i, Ei i := rfl
  have hn : ∀ i : ι, Normal L (Ei i) := fun i => i.2.2.1.to_normal
  have hu : ∀ i : ι, twUnramOff k L A S (Ei i) := fun i => i.2.2.2.2
  refine ⟨fun E hE hfin => ?_, fun W hW => ?_, fun E hfin hgal => ?_⟩
  · haveI := hfin
    obtain ⟨s0, hs0, hadj⟩ := IntermediateField.fg_def.1 (intermediateField_fg_of_finiteDimensional₃ E)
    have hc : IsCompactElement E := hadj ▸ IntermediateField.adjoin_finite_isCompactElement hs0
    obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup (IntermediateField L A) hc Ei
      (hT ▸ hE)
    let Ej : t → IntermediateField L A := fun j => Ei j.1
    set M := ⨆ j, Ej j with hM
    have hEM : E ≤ M := by
      refine ht.trans (iSup₂_le fun i hi => ?_)
      exact le_iSup Ej ⟨i, hi⟩
    haveI : ∀ j, FiniteDimensional L (Ej j) := fun j => j.1.2.1
    haveI : ∀ j, Normal L (Ej j) := fun j => hn j.1
    haveI : ∀ j, Algebra.IsSeparable L (Ej j) := fun j => j.1.2.2.1.to_isSeparable
    haveI : FiniteDimensional L M := IntermediateField.finiteDimensional_iSup_of_finite
    haveI : IsGalois L M := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
    have hUM : twUnramOff k L A S M := by
      intro W hW hk hS
      ext σ
      rw [Set.mem_singleton_iff]
      refine ⟨fun hσ => ?_, fun h1 => h1 ▸ one_mem_inertia M W⟩
      exact eq_one_of_mem_galoisInertiaSet_iSup S Ej M rfl (fun j => hn j.1) (fun j => hu j.1) σ W hW hk hS hσ
    exact unramifiedOff_and_parameterOff_of_le hF S E M hEM hUM ((unramifiedOff_iff_parameterOff_of_isGalois hF S M).1 hUM)
  · ext σ
    rw [Subgroup.mem_bot]
    refine ⟨fun hσ => ?_, fun h1 => h1 ▸ (twStab W).one_mem⟩
    letI : Algebra k (twT k L A l S) := ((algebraMap L _).comp (algebraMap k L)).toAlgebra
    haveI : IsScalarTower k L (twT k L A l S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hI := mem_galoisInertiaSet_of_stabilizes₂ (trdeg_le_one_of_isAlgebraic hF) ⟨W.1, fun c => W.2.2 c, W.2.1⟩ σ hσ
    exact eq_one_of_mem_galoisInertiaSet_iSup S Ei _ hT hn hu σ W.1 W.2.1 W.2.2 hW hI
  · haveI := hfin
    haveI := hgal
    exact unramifiedOff_iff_parameterOff_of_isGalois hF S E

end G
end PadicSections
