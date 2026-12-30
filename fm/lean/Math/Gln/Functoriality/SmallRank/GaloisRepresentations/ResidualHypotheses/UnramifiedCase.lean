import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
noncomputable section
namespace ModularityOverCMFields
open ResidualHypothesesTransfer in
theorem resOfU (hI : ImIrr) : ResOfU := by
  refine ⟨5, fun l _ F _ _ E U R bs lrg tg ov => ?_⟩
  have h5 : 5 < l := lrg.lt
  have cm := bs.1.1
  have hom : IsHom (Gal F) (red R) := ov.1
  have d1 : ∀ g ∈ Gal F ⊓ Gal (cyc l), (red R g).val.det = 1 := fun g hg => by
    have := residualCyclotomic_mul_det_eq_one₂ (tg.det g hg.1)
    rwa [residualCyclotomic_eq_one_of_mem_gal hg.2, one_mul] at this
  have ir : Irr (Gal F) (red R) := fun V hV => hI l F (red R) h5 hom d1 tg.img V fun g hg => hV g hg.1
  have hle : Gal F ≤ Gal (PolarisedDeformation.kp F) := Gal_anti cm.le
  have cF : ∀ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F → ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F := fun s hs hn g hg =>
    cm.two _ (mul_mem hs (hle hg)) _ (inv_mem hs) (fun e => hn (by simpa using mul_mem e (inv_mem hg)))
      fun e => hn (by simpa using inv_mem e)
  have cF' : ∀ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F → ∀ g ∈ Gal F, s⁻¹ * g * s ∈ Gal F := fun s hs hn g hg => by
    have := cF s⁻¹ (inv_mem hs) (fun e => hn (by simpa using inv_mem e)) g hg
    simpa using this
  refine ⟨⟨big_fields bs, by obtain ⟨_, u⟩ := PolarisedDeformation.fd_cm F bs.1; exact u, cm⟩, ov, ir, fun g hg => ?_,
    fun P hP hl => ⟨R, ⟨(tg.box P hP hl).1.1.2.2.2, fun g _ => rfl⟩, tg.box P hP hl, hts tg.det (tg.box P hP hl)⟩,
    fun s hs hn => ?_, ?_⟩
  · rw [residue_cyclotomicCharacter]
    exact residualCyclotomic_mul_det_eq_one₂ (tg.det g hg)
  · rcases tg.img with ⟨X, h1, h2⟩ | ⟨M, θ, qd, nm, mon, -, g₀, g₀M, og⟩
    · obtain ⟨h, hh, a, b⟩ := big_A (H := Gal F ⊓ Gal (cyc l)) h5 (fun a ha b hb => hom a ha.1 b hb.1) d1 X h1 h2 (s := s)
        (fun g hg => ⟨cF s hs hn g hg.1, cyc_conj s hg.2⟩)
        (fun g hg => ⟨cF' s hs hn g hg.1, by simpa using cyc_conj s⁻¹ hg.2⟩)
      exact ⟨h, Subgroup.commutator_mono inf_le_left inf_le_left hh, a, b⟩
    · exact big_B h5 hom d1 (Gal_anti qd.le) mon (cF s hs hn) (nm s hs)
        (fun g hg => by simpa using nm s⁻¹ (inv_mem hs) g hg) g₀M og
  · obtain ⟨σ, a, b, c⟩ := tg.gen
    refine ⟨σ, a, by rw [residue_cyclotomicCharacter]; exact b, fun x s α β α' β' hs hn e1 e2 => ?_⟩
    rw [residue_cyclotomicCharacter]
    exact c x s α β α' β' ⟨hs, hn⟩ e1 e2
end ModularityOverCMFields
