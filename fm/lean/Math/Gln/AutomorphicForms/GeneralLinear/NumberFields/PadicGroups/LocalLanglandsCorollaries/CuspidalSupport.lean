import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SupercuspidalNotInduced

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

theorem c_cuspidal (H : Ctx L R a ε par) (J : St_induce v) : St_cuspidal v := by
  intro n I S ρ P a b
  cases P with
  | leaf ρ' _ => exact ⟨ρ', rfl, (J.simple n ρ' ρ).1 b⟩
  | node h _ J₁ J₂ ℓ S₁ S₂ c P₁ P₂ =>
    obtain ⟨σ, i, f, hi, hf⟩ := Adm.subquotient_iff.1 b
    have p₁ := InduceLc.product_pos P₁
    have p₂ := InduceLc.product_pos P₂
    obtain ⟨z, d, e⟩ := CuspidalLc.exists_zero a L p₁ (by omega) f hf (ℓ ∘ₗ i.toLinearMap) fun u hu x =>
      (congrArg ℓ (i.isIntertwining _ _ u x)).trans (InduceLc.upper_fixes c hu _)
    exact (d (hi ((InduceLc.eq_zero_of_maximalCompact_values c fun κ k => (congrArg ℓ (i.isIntertwining _ _ κ z)).symm.trans (e κ k)).trans (map_zero i).symm))).elim

end GeneralLinearForms.LocalBijection
