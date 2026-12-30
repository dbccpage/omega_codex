import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.Main
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerUnits.Main

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem kummerClauseHolds (RP : RepresentationClauseType) : KummerClauseStatement RP := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl _ hk _
  obtain ⟨S', hS'f, hSS', hcl⟩ := SUnitKummerRepresentation.classStatement₂_holds p hp ka K hK S hS
  obtain ⟨t, h, hh0, hhu, hgen⟩ := SUnitKummerRepresentation.sUnitsFinitelyGenerated₂_holds p hp ka K hK S' hS'f
  refine ⟨S', t, h, ⟨hS'f, hSS', hh0, fun s hs hsi i => hhu i s hs hsi⟩, fun x hx c => ?_⟩
  obtain ⟨h1, hN, hcr, hin, -⟩ := hk.1 x hx c
  have hM : 0 < l ^ c := pow_pos hl.pos c
  have hpM : ¬ p ∣ l ^ c := fun hd =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd))
  obtain ⟨f, hf0, w, hwf, hkw⟩ := SUnitKummerRepresentation.hilbertNinetyRootsOfUnity_holds p hp ka K hK (l ^ c) hM hpM (kl x c) h1 hN hcr
  have hw0 : w ≠ 0 := by
    rintro rfl
    apply hf0
    rw [zero_pow hM.ne'] at hwf
    exact (FaithfulSMul.algebraMap_eq_zero_iff K (HE.Cl K)).1 hwf.symm
  have hord : ∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S → SUnitKummerRepresentation.OrdDvd v (l ^ c) f := by
    intro v hv hvS
    refine SUnitKummerRepresentation.kummer_radicand_order_dvd_holds p hp ka K hK (l ^ c) hM hpM f hf0 w hwf v hv ?_
    intro W hW g hg
    have hWt : W ≠ ⊤ := by
      rintro rfl
      apply hv
      rw [← hW]
      ext a
      simp [HE.below]
    have h2 := hin W hWt (by rw [hW]; exact hvS) g hg
    rw [hkw] at h2
    exact (div_eq_one_iff_eq hw0).1 h2
  obtain ⟨g0, hg0, hu⟩ := hcl (l ^ c) hM f hf0 hord
  obtain ⟨e, he⟩ := hgen (f / g0 ^ (l ^ c)) (div_ne_zero hf0 (pow_ne_zero _ hg0)) hu
  have ha0 : algebraMap K (HE.Cl K) g0 ≠ 0 := (map_ne_zero _).2 hg0
  refine ⟨1, e, w / algebraMap K (HE.Cl K) g0, div_ne_zero hw0 ha0, ?_, ?_⟩
  · rw [div_pow, hwf, ← map_pow, ← map_div₀, he, map_prod]
    simp [map_zpow₀]
  · intro g
    rw [hkw g, map_div₀, AlgEquiv.commutes, div_div_div_cancel_right₀ ha0]

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
