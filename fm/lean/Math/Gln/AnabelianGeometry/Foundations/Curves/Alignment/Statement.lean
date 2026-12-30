import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.PointsTwistedMatch
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.OnePlace

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Classical

variable {K : Type} [Field K]

def isGenericFrobeniusOrbit {F : Type} [Field F] (p d : ℕ) (β : F) : Prop :=
  β ^ (p ^ d) = β ∧ β ^ 2 ≠ 1 ∧ ∀ i : ℕ, 0 < i → i < d → β ^ (p ^ i) ≠ β ∧ β ^ (p ^ i) * β ≠ 1

def genericPlaceFacts {K1 : Type} [Field K1] (p l f0 : ℕ) (Si1 : Set (ValuationSubring K1)) {n : ℕ}
    (bU : PointsAtPlaces p K n) (ι : HE.Cl K1 ≃+* HE.Cl K) (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ)
    (b1 : ℕ) (u1 : ValuationSubring (HE.Cl K1)) (d d' : ℕ) (β : HR.kF (K := K) p) : Prop :=
  u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1 ∧ HE.DegIs p u1 d ∧ d ∣ lcmOrderModPrimePower p l f0 b1 ∧
    (∀ i, GenusZeroPrimeToP.RedEq p (u1.comap ι.symm.toRingHom) ((z i).map fun w => w ^ (p ^ M b1))
      (bU (u1.comap ι.symm.toRingHom) i)) ∧
    bU (u1.comap ι.symm.toRingHom) j0 = some β ∧ HE.DegIs p (u1.comap ι.symm.toRingHom) d' ∧
    isGenericFrobeniusOrbit p d' β

def existsGenericPlace : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU _ V K1 _ _ ι => ∀ (Si1 : Set (ValuationSubring K1))
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
    twistedNonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M →
    ∃ (b1 : ℕ) (u1 : ValuationSubring (HE.Cl K1)) (d d' : ℕ) (β : HR.kF (K := K) p),
      genericPlaceFacts p l (Nat.log p (Nat.card ka)) Si1 bU ι.toRingEquiv z j0 M b1 u1 d d' β

def limitFrobeniusAtGenericPlace : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU _ V K1 _ _ ι => ∀ (Si1 : Set (ValuationSubring K1))
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
    twistedNonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M →
    ∀ (b1 : ℕ) (u1 : ValuationSubring (HE.Cl K1)) (d d' : ℕ) (β : HR.kF (K := K) p),
      genericPlaceFacts p l (Nat.log p (Nat.card ka)) Si1 bU ι.toRingEquiv z j0 M b1 u1 d d' β →
      ∃ Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p,
        (∀ y : HR.kF (K := K) p, y ^ (p ^ d') = y → Fb y = y ^ (p ^ M b1)) ∧
        ∀ c : ℕ, ∀ᶠ b in (V : Filter ℕ), ∀ ζ : HR.kF (K := K) p, ζ ^ (l ^ c) = 1 → Fb ζ = ζ ^ (p ^ M b)

theorem alignmentOfTwistedMatch_of_genericPlace (hP : existsGenericPlace) (hF : limitFrobeniusAtGenericPlace) : alignmentOfTwistedMatch := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hKf S hS bU kl hB hk V hV ka1 K1 _ _ _ _ _ _ hK1 hfd ha hz S1 hS1 ι
    Si1 z j0 M hMN
  obtain ⟨b1, u1, d, d', β, hAt⟩ :=
    hP p l n hp hl hpl hn ka K hKf S hS bU kl hB hk V hV ka1 K1 hK1 hfd ha hz S1 hS1 ι Si1 z j0 M hMN
  obtain ⟨Fb, hFb1, hFbc⟩ :=
    hF p l n hp hl hpl hn ka K hKf S hS bU kl hB hk V hV ka1 K1 hK1 hfd ha hz S1 hS1 ι Si1 z j0 M hMN
      b1 u1 d d' β hAt
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP (HR.kF (K := K) p) p := ConstantFieldCharP.charP_constantField p
  obtain ⟨hu1, -, -, hRed, -, hd', -⟩ := hAt
  obtain ⟨⟨hSfin, hSi⟩, -, -, -, hun, -⟩ := hMN
  set u := u1.comap ι.toRingEquiv.symm.toRingHom with hu
  have hne : u ≠ ⊤ := by
    intro h
    apply hu1.1
    rw [eq_top_iff]
    intro a _
    have : ι.toRingEquiv a ∈ u := by rw [h]; trivial
    simpa [hu] using this
  have huS : u ∈ GenusZeroPrimeToP.closurePlacesOffSet S := ⟨hne, fun h => hu1.2 (hSi u1 hu1.1 h)⟩
  refine ⟨Fb, ⟨u, huS, hun u1 hu1, fun i => ?_⟩, hFbc⟩
  obtain ⟨⟨d'', hd'', hfix⟩, -, -⟩ := hB u huS
  have hdd : d'' = d' := Nat.pow_right_injective hp.two_le (hd''.symm.trans hd')
  subst hdd
  refine onePlace_red p u Fb (M b1) d'' hFb1 (z i) (bU u i) (fun γ hγ => ?_) (hRed i)
  have h1 := hfix i
  rw [hγ] at h1
  simpa using h1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
