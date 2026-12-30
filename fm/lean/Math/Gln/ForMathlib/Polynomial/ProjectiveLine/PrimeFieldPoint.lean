import Gln.ForMathlib.Compatibility02.Lemmas

namespace ModP

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

noncomputable def primeFieldPoint (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    OnePoint (ZMod p) ↪ OnePoint K :=
  ⟨OnePoint.map (ZMod.castHom (dvd_refl p) K),
    Option.map_injective (ZMod.castHom (dvd_refl p) K).injective⟩

theorem map_pow_primeFieldPoint (f : ℕ) (s : OnePoint (ZMod p)) :
    (primeFieldPoint p K s).map (· ^ p ^ f) = primeFieldPoint p K s :=
  s.rec rfl fun a => congrArg OnePoint.some ((map_pow ..).symm.trans (by rw [ZMod.pow_card_pow]))

end ModP
