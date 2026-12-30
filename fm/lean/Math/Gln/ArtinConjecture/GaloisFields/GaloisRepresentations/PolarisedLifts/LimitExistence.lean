import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.SpanningValues

set_option autoImplicit false
set_option maxHeartbeats 800000

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton Filter IsLocalRing
open scoped Classical Pointwise

noncomputable section

namespace ArtinGaloisProofs.PolarizedExtensionReduction

theorem jet_pt {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
    (h : ArtinGalois.B8.Jet E A) : ∃ π : A →ₐ[E] E, ∀ a, π a = 0 ↔ a ∈ maximalIdeal A := by
  have hb : Function.Bijective (Algebra.ofId E (A ⧸ maximalIdeal A)) := by
    refine ⟨(Algebra.ofId E (A ⧸ maximalIdeal A)).toRingHom.injective, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨e, he⟩ := h.res a
    exact ⟨e, (Ideal.Quotient.eq.2 he).symm⟩
  refine ⟨(AlgEquiv.ofBijective _ hb).symm.toAlgHom.comp (Ideal.Quotient.mkₐ E (maximalIdeal A)), fun a => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem]

variable {p : ℕ} [Fact p.Prime] {E : Cf p} {δ : Qb} {F : Fld} {r₀ : G → GL (Fin p) (OE E)}

theorem near_total (hδ : ∃ d : ℚ, δ ^ 2 = algebraMap ℚ Qb d) (hr : IsTwistedGroupHom (chi δ) (Gal F) r₀)
    {c : G} (hc : c ∈ Gal F) (hcc : c * c = 1) (hcδ : chi δ c = -1)
    (h : ∀ g ∈ EventuallyGaloisSequences (kF δ F), ∃ X, Near r₀ g X) :
    ∃ rO : EventuallyGaloisSequences F → GL (Fin p) (OE E), (∀ g, Near r₀ g.1 (rO g)) ∧
      IsTwistedGroupHom (fun g : EventuallyGaloisSequences F => ultralimitQuadraticCharacter δ g.1) ⊤ rO := by
  have hcU : (fun _ => c : ℕ → G) ∈ EventuallyGaloisSequences F := Filter.Eventually.of_forall fun _ => hc
  have hcUδ : ultralimitQuadraticCharacter δ (fun _ : ℕ => c) = -1 := by
    obtain ⟨n, hn⟩ := (ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ (fun _ : ℕ => c)).exists
    rw [hn, hcδ]
  have hall : ∀ g : EventuallyGaloisSequences F, ∃ X, Near r₀ g.1 X := fun g => by
    by_cases h1 : ultralimitQuadraticCharacter δ g.1 = 1
    · exact h _ (mem_GU_kF_of_chiU_eq_one g.2 h1)
    · have hgc : g.1 * (fun _ => c) ∈ EventuallyGaloisSequences F := mul_mem g.2 hcU
      obtain ⟨X, hX⟩ := h _ (mem_GU_kF_of_chiU_eq_one hgc
        (by rw [ultralimitSign_mul_of_sq_rat hδ, (Int.units_eq_one_or _).resolve_left h1, hcUδ]; simp))
      have := Near.mul hr hgc hcU hX (Near.const c)
      rw [mul_assoc, show ((fun _ => c) * fun _ => c : ℕ → G) = 1 from funext fun _ => hcc, mul_one] at this
      exact ⟨_, this⟩
  choose rO hrO using hall
  exact ⟨rO, hrO, fun a _ b _ => (hrO (a * b)).unique (Near.mul hr a.2 b.2 (hrO a) (hrO b))⟩

end ArtinGaloisProofs.PolarizedExtensionReduction
