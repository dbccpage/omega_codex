import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.Points

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Classical

variable {K : Type} [Field K]

def twistedNonconstantTupleMatch {K1 : Type} [Field K1] (p l f0 : ℕ) (V : Ultrafilter ℕ) (S : Set (ValuationSubring K))
    (Si1 : Set (ValuationSubring K1)) {n : ℕ} (bU : PointsAtPlaces p K n) (ι : HE.Cl K1 ≃+* HE.Cl K)
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ) : Prop :=
  isExceptionalPlaceSet S Si1 ι ∧ HR.PtNorm z ∧
  (∀ i c, z i = some c → ∃ y : HE.Cl K1, ι y = c ∧ ∀ g : HE.GK K1, GenusZeroPrimeToP.FixesConstants₂ p g → g y = y) ∧
  (∃ c, z j0 = some c ∧ c ∉ HE.kSet (K := K) p) ∧
  (∀ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1, ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, (u1.comap ι.symm.toRingHom).valuation (GenusZeroPrimeToP.xOf z x) = 1) ∧
  ∃ de : ℚ, 0 < de ∧ ∀ᶠ b in (V : Filter ℕ), hasLargePlaceSet p l f0 b (M b) de Si1 bU z ι (fun _ => True) ∧
    ∀ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1, ∀ d : ℕ, HE.DegIs p u1 d → d ∣ lcmOrderModPrimePower p l f0 b → ∃ a : ℕ, ∀ x0 ∈ GenusZeroPrimeToP.finiteCuspTriples n, x0.1.1 = 0 → x0.2.1 = j0 → x0.2.2.1 = 1 →
      (if negOneIsPowerModPrimePowers p l ∧ Odd a then
        (u1.comap ι.symm.toRingHom).valuation ((GenusZeroPrimeToP.xOf z x0 ^ (p ^ M b)) ^ (powReducedOrder p l b ^ a) *
          ((GenusZeroPrimeToP.xOf (bU (u1.comap ι.symm.toRingHom)) x0 : HR.kF (K := K) p) : HE.Cl K) - 1) < 1
      else (u1.comap ι.symm.toRingHom).valuation ((GenusZeroPrimeToP.xOf z x0 ^ (p ^ M b)) ^ (powReducedOrder p l b ^ a) -
          ((GenusZeroPrimeToP.xOf (bU (u1.comap ι.symm.toRingHom)) x0 : HR.kF (K := K) p) : HE.Cl K)) < 1)

def twistedTupleMatchDichotomy : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU kl V K1 _ _ ι =>
    (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, tripleAlternativeOverExtension p l (Nat.log p (Nat.card ka)) V bU x ι) →
    ∃ Si1 : Set (ValuationSubring K1),
      constantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv ∨
      ∃ (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
        twistedNonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M

def kummerFormOfTwistedMatch : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU kl V K1 _ _ ι => ∀ (Si1 : Set (ValuationSubring K1))
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
    twistedNonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M →
    (∀ (g : HE.GK K) i, Option.map (⇑g) (z i) = z i) ∧
    ∀ c : ℕ, ∀ᶠ b in (V : Filter ℕ), ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ g : HE.GK K, GenusZeroPrimeToP.FixesConstants₂ p g →
      ∀ w : HE.Cl K, w ^ (l ^ c) = GenusZeroPrimeToP.xOf z x → ∃ ζ : HR.kF (K := K) p,
        ((ζ : HR.kF (K := K) p) : HE.Cl K) = g w / w ∧ ζ ^ (l ^ c) = 1 ∧
        kl x c g = ((ζ ^ (p ^ M b) : HR.kF (K := K) p) : HE.Cl K)

def alignmentOfTwistedMatch : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU _ V K1 _ _ ι => ∀ (Si1 : Set (ValuationSubring K1))
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
    twistedNonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M →
    ∃ Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p,
      (∃ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, u1.valuation (GenusZeroPrimeToP.xOf z x) = 1) ∧
        ∀ i, GenusZeroPrimeToP.RedEq p u1 (z i) ((bU u1 i).map Fb.symm)) ∧
      ∀ c : ℕ, ∀ᶠ b in (V : Filter ℕ), ∀ ζ : HR.kF (K := K) p, ζ ^ (l ^ c) = 1 → Fb ζ = ζ ^ (p ^ M b)

theorem pointsOfExtensionAlternatives_of_fr3 (hC : twistedTupleMatchDichotomy) (hKC : kummerConstantCaseOfConstantMatch) (hKN : kummerFormOfTwistedMatch) (hA : alignmentOfTwistedMatch) :
    pointsOfExtensionAlternatives := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hKf S hS bU kl hB hk V hV ka1 K1 _ _ _ _ _ _ hK1 hfd ha hz S1 hS1 ι
    hAll
  obtain ⟨Si1, hMC | ⟨z, j0, M, hMN⟩⟩ :=
    hC p l n hp hl hpl hn ka K hKf S hS bU kl hB hk V hV ka1 K1 hK1 hfd ha hz S1 hS1 ι hAll
  · exact Or.inl (hKC p l n hp hl hpl hn ka K hKf S hS bU kl hB hk V hV ka1 K1 hK1 hfd ha hz S1 hS1 ι Si1 hMC)
  · obtain ⟨hfix, hkum⟩ :=
      hKN p l n hp hl hpl hn ka K hKf S hS bU kl hB hk V hV ka1 K1 hK1 hfd ha hz S1 hS1 ι Si1 z j0 M hMN
    obtain ⟨Fb, ⟨u1, hu1, hun, hred⟩, hFb⟩ :=
      hA p l n hp hl hpl hn ka K hKf S hS bU kl hB hk V hV ka1 K1 hK1 hfd ha hz S1 hS1 ι Si1 z j0 M hMN
    refine Or.inr ⟨z, hMN.2.1, hfix, u1, hu1, hun, Fb, hred, ?_⟩
    intro x hx c g hg w hw
    obtain ⟨b, hb1, hb2⟩ := ((hkum c).and (hFb c)).exists
    obtain ⟨ζ, hζ, hζc, hkl⟩ := hb1 x hx g hg w hw
    exact ⟨ζ, hζ, by rw [hkl, hb2 ζ hζc]⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
