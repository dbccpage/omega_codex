import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.OccurrenceInvariance
set_option autoImplicit false
open scoped TensorProduct
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam

theorem res_lift {R K : Type} [CommRing R] [Field K] (I : Ideal R) [I.IsPrime] (z : R →+* K) (h : ∀ x, x ∈ I ↔ z x = 0) :
    ∃ ι : I.ResidueField →+* K, ι.comp (algebraMap R I.ResidueField) = z := by
  have h2 : I.primeCompl ≤ (IsUnit.submonoid K).comap z := fun x hx =>
    show z x ∈ IsUnit.submonoid K from (IsUnit.mem_submonoid_iff _).2 (isUnit_iff_ne_zero.2 fun e => hx ((h x).2 e))
  exact ⟨Ideal.ResidueField.lift I z (fun x hx => RingHom.mem_ker.2 ((h x).1 hx)) h2,
    RingHom.ext fun r => by rw [RingHom.comp_apply, Ideal.ResidueField.lift_algebraMap]⟩

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

theorem occurs_at_residueField_of_prime (b : Bse D c) {K : Type} [Field K] (z : b.T →+* K) (p : PrimeSpectrum b.T)
    (hp : RingHom.ker z = p.asIdeal) :
    C.OccursInDegree D.β (z.comp b.incl) ↔ C.OccursInDegree D.β (algebraMap (bT D c) (Ideal.comap b.incl p.asIdeal).ResidueField) := by
  obtain ⟨ι, hι⟩ := res_lift (Ideal.comap b.incl p.asIdeal) (z.comp b.incl) (fun x => by
    rw [Ideal.mem_comap, ← hp, RingHom.mem_ker]; rfl)
  rw [← hι, occurs_comp_iff_occurs]

theorem occurs_comp_incl_of_le_ker (hF : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (b : Bse D c) {K : Type} [Field K] (z : b.T →+* K)
    (h : b.OccurringPointsIdeal C ≤ RingHom.ker z) : C.OccursInDegree D.β (z.comp b.incl) := by
  set S : Set (PrimeSpectrum (bT D c)) :=
    {𝔯 | C.OccursInDegree D.β (algebraMap (bT D c) 𝔯.asIdeal.ResidueField)} with hSdef
  have hS : IsClosed S := hF B D c H C hC D.β
  have hS' : IsClosed (PrimeSpectrum.comap b.incl ⁻¹' S) := hS.preimage (PrimeSpectrum.continuous_comap b.incl)
  set Tt : Set (PrimeSpectrum b.T) := {p | ∃ (L : Type) (_ : Field L) (y : b.T →+* L),
    RingHom.ker y = p.asIdeal ∧ C.OccursInDegree D.β (y.comp b.incl)} with hTdef
  have hT : Tt ⊆ PrimeSpectrum.comap b.incl ⁻¹' S := by
    rintro p ⟨L, _, y, hy, ho⟩
    exact (occurs_at_residueField_of_prime C b y p hy).1 ho
  have hcl : (⟨RingHom.ker z, RingHom.ker_isPrime z⟩ : PrimeSpectrum b.T) ∈ closure Tt := by
    rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
    intro x hx
    rw [SetLike.mem_coe, PrimeSpectrum.mem_vanishingIdeal] at hx
    refine h (Ideal.mem_sInf.2 fun P hP => ?_)
    obtain ⟨L, hL, y, hy, ho⟩ := hP
    have hp : P.IsPrime := hy ▸ RingHom.ker_isPrime y
    exact hx ⟨P, hp⟩ ⟨L, hL, y, hy, ho⟩
  have := closure_minimal hT hS' hcl
  exact (occurs_at_residueField_of_prime C b z _ rfl).2 this

theorem etale_open (A A' X : Type) [CommRing A] [CommRing A'] [CommRing X] [Algebra A A'] [Algebra.Etale A A']
    [Algebra A X] : IsOpenMap (PrimeSpectrum.comap (algebraMap X (X ⊗[A] A'))) :=
  PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

end ArtinGaloisProofs.f6_63v
