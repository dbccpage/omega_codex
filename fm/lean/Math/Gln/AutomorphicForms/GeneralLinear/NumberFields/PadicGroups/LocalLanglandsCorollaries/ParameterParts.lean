import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SpecialUnitaryMean

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

theorem c_parts (hp : PlaceOf t v) : St_parts t := by
  refine ⟨PartsLc.isChar_sym, fun n φ h => ?_, fun φ σ h => ⟨fun e k => ?_, fun e => ?_⟩, fun φ => ⟨PartsLc.of_irred, ?_⟩, fun σ σ' k k' z a b e => ?_⟩
  · obtain ⟨σ, a, -⟩ := PartsLc.induction (M := fun _ _ => True) (((s_slopes hp).1 n φ).1 h).2 trivial (fun _ _ _ _ _ _ => trivial) fun _ _ _ _ _ => trivial
    exact ⟨σ, a, fun _ b => PartsLc.unique b a⟩
  · exact PartsLc.part_eq h k ▸ PartsLc.avg_eff (e.mul (PartsLc.eff_sym k))
  · exact h.2 ▸ Finset.sum_induction _ _ (fun _ _ => Eff.add) Cuspidal.eff_zero fun k _ => (e k).mul (PartsLc.eff_sym k)
  · rintro ⟨σ, k, a, b, rfl⟩
    exact PartsLc.irred_mul a b k
  · have := PartsLc.avg_part b k' k
    rw [← e, PartsLc.avg_part a, ite_eq_left rfl] at this
    split_ifs at this with c
    exacts [⟨this, c.symm⟩, (z this).elim]

end GeneralLinearForms.LocalBijection
