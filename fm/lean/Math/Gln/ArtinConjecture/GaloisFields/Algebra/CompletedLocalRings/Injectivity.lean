import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.IdempotentFactor
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly

variable {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T]
  [Module.Finite S T] {𝔮 : Ideal S} [𝔮.IsPrime] {𝔭 : Ideal T} [𝔭.IsPrime]

theorem part_inj (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) [IsDomain S] [IsDomain T]
    (hinj : Function.Injective (algebraMap S T)) [IsDomain (Hat 𝔮)] : Function.Injective F := by
  obtain ⟨e, he, he0, G, H', hG, hGF, -, -, -, -⟩ := core F hF
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  have h0 := RingHom.congr_fun hGF r
  rw [RingHom.comp_apply, hr, map_zero, ← Ideal.Quotient.mk_algebraMap] at h0
  have h1 := Ideal.Quotient.eq_zero_iff_mem.1 h0.symm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  have h2' : algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r * e = 0 := by
    rw [← hc, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have h2 : r • e = 0 := by rw [← h2']; exact Algebra.smul_def r e
  have htf : ∀ (s : S) (t : T), s ≠ 0 → s • t = 0 → t = 0 := by
    intro s t hs h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.1 h).resolve_left ((map_ne_zero_iff _ hinj).2 hs)
  obtain ⟨n, f, hf⟩ := exists_embedding (S := S) (V := T) htf
  haveI : Module.Flat S (Hat 𝔮) := Module.Flat.trans S (Localization.AtPrime 𝔮) _
  exact he0 (tensor_eq_zero f hf r e hr0 h2)

end ArtinGaloisProofs.AdicCompletionFacts
