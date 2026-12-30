import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.DegreeOneLifts
import Gln.AutomorphicForms.GeneralLinear.InducedSystems.Main

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DegreeOneWeakLiftProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SolubleTowerLemmas

theorem main : NumberFieldPlaces.St_up → WeakLiftsDegreeOne := by
  intro hup F k _ _ _ _ _ h1 f hf
  have hfin : {v : Pl F | ¬ ∃ a, Sat v f.φ a}.Finite := hf
  obtain ⟨S', hS'⟩ := (hup F k).1 hfin.toFinset
  let a : Sys F := fun v => if h : ∃ a, Sat v f.φ a then h.choose else 0
  have haS : ∀ v ∉ hfin.toFinset, Sat v f.φ (a v) := by
    intro v hv
    have hx : ∃ a, Sat v f.φ a := by
      by_contra hc
      exact hv (hfin.mem_toFinset.2 hc)
    simp only [a, dif_pos hx]
    exact hx.choose_spec
  have hc : satakeSystemTheory.Cusp hfin.toFinset a := ⟨f, haS⟩
  obtain ⟨e, he⟩ := (GeneralLinearForms.InducedSystems.s_DegreeOneExtensions_St_iso F k h1 hfin.toFinset S' a hS').1 hc
  refine ⟨⟨1, fun _ => e, fun _ => 0⟩, ?_⟩
  refine (S'.finite_toSet.subset fun w hw => ?_)
  by_contra hcw
  apply hw
  have hu : w.under (𝓞 F) ∉ hfin.toFinset := fun h => hcw ((hS' w).2 h)
  refine ⟨a (w.under (𝓞 F)), haS _ hu, fun _ => res k a w, fun _ => he w hcw, ?_⟩
  simp [res]

end GeneralLinearForms.Proofs₂.DegreeOneWeakLiftProof
