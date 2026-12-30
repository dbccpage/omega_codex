import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.KunzHeightFormula.PrimeChains
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.TangentVectors.Basic
namespace ArtinAllFields.Space
open IsLocalRing ArtinSoluble

variable (p : ℕ) [Fact p.Prime] {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L] [FFinite p A]
include p

variable (A K) in
theorem finite_derivation [CharP K p] [Algebra A K] : Module.Finite K (Derivation ℤ A K) :=
  ArtinAllFieldsProofs.RTangent2.finite_derivation p A K (CharP.cast_eq_zero K p)

theorem tanDim_mono [CharP K p] {x : A →+* K} {y : A →+* L} (h : RingHom.ker x ≤ RingHom.ker y) : tanDim x ≤ tanDim y :=
  ArtinAllFieldsProofs.RTangent2.tanDim_mono (p := p) (CharP.cast_eq_zero K p) h

omit [FFinite p A] in
theorem tanDim_comp [CharP K p] {f : A →+* B} (h : PEtale p f) (x : B →+* K) : tanDim (x.comp f) = tanDim x :=
  ArtinAllFieldsProofs.RTangent2.tanDim_comp h x (CharP.cast_eq_zero K p)

theorem primeClosureDim_le_tanDim {P : Ideal A} [P.IsPrime] (hp : (p : A) ∈ P) {x : A →+* K} (h : P ≤ RingHom.ker x) :
    primeClosureDim P ≤ tanDim x :=
  ArtinAllFieldsProofs.RTangent2.primeClosureDim_le hp h

variable [IsNoetherianRing A]

theorem primeClosureDim_eq {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (hp : (p : A) ∈ P) (h : P ≤ Q) :
    (primeClosureDim P : ℕ∞) = primeClosureDim Q + (Q.map (Ideal.Quotient.mk P)).height := ArtinAllFieldsProofs.RTangent1.primeClosureDim_eq_main (p := p) hp h

theorem ringKrullDim_quotient [IsLocalRing A] [PerfectField (ResidueField A)] {P : Ideal A} [P.IsPrime] (hp : (p : A) ∈ P) :
    ringKrullDim (A ⧸ P) = primeClosureDim P := by
  have le : P ≤ maximalIdeal A := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  have e := primeClosureDim_eq p hp le
  rw [ArtinAllFieldsProofs.RTangent2.primeClosureDim_maximalIdeal (le hp), Nat.cast_zero, zero_add] at e
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  rw [← maximalIdeal_height_eq_ringKrullDim, ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← e]
  rfl

theorem tanDim_eq [CharP A p] {P : Ideal A} [P.IsPrime] {x : A →+* K} (h : RingHom.ker x = P) :
    tanDim x = primeClosureDim P + (maximalIdeal (Localization.AtPrime P)).spanFinrank :=
  ArtinAllFieldsProofs.RTangent2.tanDim_prime (p := p) h

theorem regular_iff [CharP A p] {P : Ideal A} [P.IsPrime] {x : A →+* K} (h : RingHom.ker x = P) :
    IsRegularLocalRing (Localization.AtPrime P) ↔ ∃ (Q : Ideal A) (_ : Q.IsPrime), Q ≤ P ∧ tanDim x ≤ primeClosureDim Q := by
  have p0 : (p : A) = 0 := CharP.cast_eq_zero A p
  have mem (Q : Ideal A) : (p : A) ∈ Q := p0 ▸ Q.zero_mem
  rw [ArtinAllFieldsProofs.RTangent2.regular_iff_height P, tanDim_eq p h]
  constructor
  · intro le
    obtain ⟨Q, hQ, QP, hh⟩ := ArtinAllFieldsProofs.RTangent2.exists_prime_height P
    refine ⟨Q, hQ, QP, ?_⟩
    rw [← ENat.natCast_le_natCast, Nat.cast_add, primeClosureDim_eq p (mem Q) QP]
    exact add_le_add le_rfl (le.trans hh)
  · rintro ⟨Q, hQ, QP, le⟩
    rw [← ENat.natCast_le_natCast, Nat.cast_add, primeClosureDim_eq p (mem Q) QP, ENat.add_le_add_iff_left (ENat.natCast_ne_top _)] at le
    exact le.trans (ArtinAllFieldsProofs.RTangent2.height_map_le QP)

theorem isOpen_regular [CharP A p] : IsOpen {P : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := by
  have p0 : (p : A) = 0 := CharP.cast_eq_zero A p
  have mem (Q : Ideal A) : (p : A) ∈ Q := p0 ▸ Q.zero_mem
  refine isOpen_iff_forall_mem_open.2 fun P hP => ?_
  let y := algebraMap A P.asIdeal.ResidueField
  have ky : RingHom.ker y = P.asIdeal := P.asIdeal.ker_algebraMap_residueField
  have q0 : (p : P.asIdeal.ResidueField) = 0 := (map_natCast y p).symm.trans (by rw [p0, map_zero])
  obtain ⟨Q, hQ, QP, le⟩ := (regular_iff p ky).1 hP
  obtain ⟨g, gy, hg⟩ := ArtinAllFieldsProofs.RTangent2.tanDim_spread (p := p) y q0
  obtain ⟨c, cP, below, near⟩ := ArtinAllFieldsProofs.RTangent2.exists_kernel P.asIdeal
  have gP : g ∉ P.asIdeal := fun m => gy (ky.ge m)
  refine ⟨PrimeSpectrum.basicOpen (g * c), fun R hR => ?_, PrimeSpectrum.isOpen_basicOpen,
    fun m => (P.isPrime.mem_or_mem m).elim gP cP⟩
  have gR : g ∉ R.asIdeal := fun m => hR (R.asIdeal.mul_mem_right c m)
  have cR : c ∉ R.asIdeal := fun m => hR (R.asIdeal.mul_mem_left g m)
  let z := algebraMap A R.asIdeal.ResidueField
  have kz : RingHom.ker z = R.asIdeal := R.asIdeal.ker_algebraMap_residueField
  let N := RingHom.ker (algebraMap A (Localization.AtPrime P.asIdeal))
  have : IsRegularLocalRing (Localization.AtPrime P.asIdeal) := hP
  have := RegularLocalRings.isDomain (Localization.AtPrime P.asIdeal)
  have : N.IsPrime := RingHom.ker_isPrime _
  refine (regular_iff p kz).2 ⟨N, this, near _ R.isPrime cR,
    ((hg _ z ((map_natCast z p).symm.trans (by rw [p0, map_zero])) fun e => gR (kz.le e)).trans le).trans ?_⟩
  rw [← ENat.natCast_le_natCast, primeClosureDim_eq p (mem N) (below Q hQ QP)]
  exact le_self_add

end ArtinAllFields.Space
