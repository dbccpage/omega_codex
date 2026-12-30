import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.CuspGroupPreserved

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame TowerPeriodicPlaces FrobeniusPowerConjugation FrobeniusTranslateConjugation CuspClassPreservation

theorem towerBasicProperties_holds : TowerBasicProperties := TowerRestrictionLift.twB

theorem witnessBasicProperties_holds : WitnessBasicProperties := by
  intro l n hl G E _ _ _ _ π c C S lab Q al ph e hW
  obtain ⟨hinj, hran, hS, hfr, hfix, hcu, hcj⟩ := hW
  have hb : twBase C.k C.L C.A l :=
    ⟨C.hyp.1, C.hyp.2.2.2.2.1, C.hyp.2.2.2.2.2.1, C.hyp.2.2.2.2.2.2, hl, C.hyp.2.2.2.1⟩
  have hQ : 0 < Q := by
    obtain ⟨d, -, hQ⟩ := hfr.1
    rw [hQ]; exact pow_pos C.hyp.2.1.pos d
  refine ⟨fun s hs => ⟨hinj, hran, hS, frob_pow hfr s hs, fun i => phFix_pow hfr (hfix i) s, hcu,
      conj_pow hfr (⇑al) e hcj s⟩,
    fun δ => ⟨hinj, hran, hS, frob_tr hfr δ, fun i => phFix_tr hfr δ (hfix i), hcu,
      conj_tr hfr al.toMulEquiv e hcj δ⟩,
    fun i => ?_, fun G' E' _ _ _ _ π' c' be e' hK hE => ?_⟩
  · obtain ⟨W, hWl, f0, hf0⟩ := hcu i
    exact cuspKeep hb hQ hfr (hfix i) W hWl π (GenusZeroNumberField.KernelMarkedClosure π.ker c i) al.toMulEquiv f0 hf0 e hcj
  · refine ⟨hinj, hran, hS, hfr, hfix, fun i => ?_, fun σ σ' h => hE (al σ) (al σ') (hcj σ σ' h)⟩
    obtain ⟨W, hWl, f0, hf0⟩ := hcu i
    obtain ⟨f', hf'⟩ := hK i
    refine ⟨W, hWl, be f0 * f', ?_⟩
    have e1 : (twStab W).map (al.trans be).toMulEquiv.toMonoidHom =
        ((twStab W).map al.toMulEquiv.toMonoidHom).map be.toMulEquiv.toMonoidHom := by
      rw [Subgroup.map_map]; rfl
    rw [e1, hf0, map_conj, hf', map_mul, mul_smul]
    rfl

end MultiplicityOne₂
end G
end PadicSections
