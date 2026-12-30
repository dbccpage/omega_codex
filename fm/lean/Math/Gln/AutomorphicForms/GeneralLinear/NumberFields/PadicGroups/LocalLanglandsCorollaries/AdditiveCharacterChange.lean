import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.AdditiveCharacterGodementJacquet
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.AdditiveCharacterPairs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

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

theorem c_character [Footing] (H : Ctx L R a ε par) : ChangesCharacter a par := by
  intro μ μ' ψ ψ' δ' hs h'
  obtain ⟨δ, h⟩ := hs.2
  refine ⟨CharacterLc.exists_shift h h', ?_⟩
  rintro g rfl d r n π β P
  obtain ⟨ρ, hρ, rfl⟩ := CharacterLc.measure_eq h h'
  have one {k} (σ : Irr v k) : par σ (g ^ 0) = k := by
    obtain ⟨r, -, e⟩ := H.loc.correspondence.parameter σ
    simp [← e]
  have dt {k} (σ : Irr v k) := BijectionDeterminantsTwists.det H.set H.loc.artin H.built g σ
  have dr := BijectionDeterminantsTwists.isDet_matrix (r g) (s := fun j => (r (g ^ j)).trace) fun j => by rw [map_pow]
  have d1 : (d : ℂ) = (r (g ^ 0)).trace := by simp
  refine ⟨fun β' e k => ?_, fun m le π' ϖ u e ⟨x, hx, k⟩ => ⟨x, hx, ?_⟩⟩ <;> simp only [e, one] at dr d1
  · rw [dr.unique (dt π), d1]
    exact CharacterLc.standard h hρ π k
  · rw [dr.unique (CharacterLc.isDet_mul (one π) (one π') (dt π) (dt π')), d1, ← Nat.cast_mul]
    simpa only [mul_left_comm _ (x ^ (n - 1))] using CharacterLc.pairs ⟨μ, ψ, δ, ϖ, h, u⟩ hρ le π π' k

end GeneralLinearForms.LocalBijection
