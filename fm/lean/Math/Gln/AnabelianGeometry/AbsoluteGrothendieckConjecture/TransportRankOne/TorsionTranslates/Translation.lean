import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.CommutesWithPushforward

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem torsionTranslationRingHom_holds : TorsionTranslationRingHom p := by
  intro h
  refine ⟨Hd_iA, shift_one_eq_self, Hd_log₂, fun i f hf => Hd_invariantDerivation hf i,
    fun h' σ M f hf => Hd_pshC σ M hf, fun ζ hζ => ⟨fun f hf => ⟨Hd_shift₂ hζ hf, constantCoeff_shift₂ ζ f⟩,
      fun f g hf hg => ⟨torsionShift_add hζ hf hg, torsionShift_mul hζ hf hg⟩, torsionShift_C ζ, torsionShift_iA_th hζ,
      fun ψ hψ hζψ a => ?_, torsionShift_log hζ, fun i f hf => shift_invariantDerivation hζ i hf,
      fun h0 σ M ζ0 hσ => torsionShift_pshC_comm σ M hζ ζ0 hσ⟩⟩
  obtain ⟨n, hn⟩ := hζ
  exact evZ_iA_th_eq_addChar hn ψ hψ hζψ a

end
end AbsoluteGrothendieck.TransportRankOne.Res
