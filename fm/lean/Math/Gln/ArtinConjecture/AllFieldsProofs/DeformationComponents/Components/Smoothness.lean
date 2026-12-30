import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ComponentAsQuotient.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5_smooth : ST.componentCompletionPowerSeries (p := p) := by
  intro C w 𝒦 _ E kr hs X ρ hX x L hL hx
  obtain ⟨φ, hsurj, hker⟩ := ArtinAllFieldsProofs.ComponentAsKisinQuotient.comp_eq_quot kr X ρ hX
  obtain ⟨d, ψ, hmin, hcst⟩ := hs L hL ((ptAlg x).comp φ) fun a => hx (φ a)
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨𝔮, h𝔮, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal kr.R)) (J := RingHom.ker φ) bot_le
  have h0 : 𝔮 ≤ RingHom.ker ((ptAlg x).comp φ) := hle.trans fun a ha => by
    show x.f (φ a) = 0
    rw [show φ a = 0 from ha, map_zero]
  have heq : RingHom.ker φ = RingHom.ker ψ :=
    le_antisymm ((hker x 𝔮 h𝔮 hle).trans ((hmin 𝔮 h𝔮).1 h0).le) (((hmin 𝔮 h𝔮).1 h0).ge.trans hle)
  let ψ' : X →+* MvPowerSeries (Fin d) L := RingHom.liftOfSurjective (φ : kr.R →+* X) hsurj ⟨ψ, heq.le⟩
  have hψ' : ∀ a, ψ' (φ a) = ψ a := RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ, heq.le⟩
  refine ⟨d, ψ', (injective_iff_map_eq_zero ψ').2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj c
    exact heq.ge (show ψ a = 0 by rw [← hψ']; exact hc)
  · obtain ⟨a, rfl⟩ := hsurj c
    rw [hψ']; exact hcst a

end ArtinAllFieldsProofs.CrystallinePath
