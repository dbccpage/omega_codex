import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistCharacterPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem char_pow (χ : (Ad k)ˣ →* ℂ) (h : IsChar χ) (r : ℕ) : IsChar (χ ^ r) where
  cont := by
    have : (⇑(χ ^ r)) = fun z => χ z ^ r := funext fun z => MonoidHom.pow_apply χ r z
    rw [this]; exact h.cont.pow r
  abs z := by rw [MonoidHom.pow_apply, norm_pow, h.abs, one_pow]
  triv x := by rw [MonoidHom.pow_apply, h.triv, one_pow]

theorem main : AdelicAnalysis.CharacterWeakApproximation → AdelicAnalysis.St_char → St_chi := by
  intro hwa hch k _ _ S e ⟨f, hf⟩
  obtain ⟨η, hη, -, hs⟩ := (hch k).1 f
  have h1 : ∀ v ∉ S, IsUnramifiedWithValueAt η v (e v) := fun v hv => by
    have := (hs v _ (hf v hv)).1
    simpa [ch] using this
  refine ⟨η, hη, h1, fun r hr => hwa k (η ^ r) S (char_pow η hη r) fun v hv t j ht => ?_⟩
  rw [MonoidHom.pow_apply, h1 v hv t j ht, one_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    hr v hv, one_zpow]

end GeneralLinearForms.Proofs₂.TwistCharacterPowers
