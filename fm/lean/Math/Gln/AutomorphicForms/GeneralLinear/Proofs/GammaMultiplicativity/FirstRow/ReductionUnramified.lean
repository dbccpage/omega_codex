import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowRadicalInvariant

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.FirstRowReductionUnramified

theorem partialScalar_one₄ {R : Type} [CommRing R] (n i : ℕ) : (blockScalarDiagonal i (1 : Rˣ) : GL (Fin n) R) = 1 := by
  apply Units.ext
  show Matrix.diagonal (fun a : Fin n => if a.val < i then ((1 : Rˣ) : R) else 1) = 1
  simp

theorem main : FirstRowOperatorRadicalInvariant → FirstRowOperatorAsIntegral := by
  intro h k _ _ v μ _ m t ht ht1
  filter_upwards [h k v μ m t ht ht1] with R hR
  obtain ⟨c₁, hc₁, hf⟩ := hR
  refine ⟨c₁, hc₁, fun f hLj hu e => hf f hLj (fun x g => ?_) e⟩
  have := hu x 1 g (by simp)
  rwa [partialScalar_one₄, mul_one] at this

end GeneralLinearForms.Proofs₂.FirstRowReductionUnramified
