import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.AutomorphismExtension

noncomputable section

namespace PadicSections
namespace G

private lemma valuationSubring_pow_mem_iff₆ {L : Type} [Field L] (s : ValuationSubring L) (x : L) {m : ℕ}
    (hm : m ≠ 0) : x ^ m ∈ s ↔ x ∈ s := by
  rw [← s.valuation_le_one_iff, ← s.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hm

theorem valuationSubringsConjugate_holds : ValuationSubringsConjugate := by
  intro K _ E s s' hss
  obtain ⟨q, hq⟩ := ExpChar.exists E
  set Ks := separableClosure E (HE.Cl K) with hKs
  have hAlgE : Algebra.IsAlgebraic E (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) E
  have : IsAlgClosure E (HE.Cl K) := ⟨inferInstance, hAlgE⟩
  have : Normal E (HE.Cl K) := IsAlgClosure.normal E (HE.Cl K)
  have hG : IsGalois E Ks := separableClosure.isGalois E (HE.Cl K)
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main E Ks hG (s.comap Ks.val.toRingHom) (s'.comap Ks.val.toRingHom)
    (fun a => by
      have h := congrArg (fun V => a ∈ V) hss
      simpa using h)
  have hAlg : Algebra.IsAlgebraic Ks (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := E) Ks
  obtain ⟨τ, hτ⟩ := ringAut_extends_to_algClosed_holds Ks (HE.Cl K) inferInstance hAlg σ.toRingEquiv
  have hτE : ∀ a : E, τ (a : HE.Cl K) = a := by
    intro a
    have h1 := hτ (algebraMap E Ks a)
    have h2 : σ (algebraMap E Ks a) = algebraMap E Ks a := σ.commutes a
    simp only [AlgEquiv.coe_ringEquiv, h2] at h1
    exact h1
  let g : HE.GK K := AlgEquiv.ofRingEquiv (f := τ) (fun x => by
    have := hτE (algebraMap K E x)
    simpa using this)
  have hgx : ∀ x, g x = τ x := fun _ => rfl
  have hq0 : q ≠ 0 := by
    rcases hq with _ | ⟨hp⟩
    · exact one_ne_zero
    · exact hp.ne_zero
  have key : ∀ x : HE.Cl K, τ x ∈ s' ↔ x ∈ s := by
    intro x
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Ks q x
    have hn : q ^ n ≠ 0 := pow_ne_zero _ hq0
    rw [← valuationSubring_pow_mem_iff₆ s' _ hn, ← valuationSubring_pow_mem_iff₆ s _ hn, ← map_pow, ← hy]
    have h1 := hτ y
    simp only [AlgEquiv.coe_ringEquiv] at h1
    rw [h1]
    exact hσ y
  refine ⟨g, fun x hx => ?_, ?_⟩
  · exact hτE ⟨x, hx⟩
  · ext x
    simp only [HE.act, ValuationSubring.mem_comap]
    rw [← key]
    rw [← hgx]
    exact Iff.of_eq (congrArg (· ∈ s') (g.apply_symm_apply x))

end G
end PadicSections
