import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.PrimitiveElement
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Defs
import Gln.ArtinConjecture.GaloisFields.Families.Bases.UnobstructedEtaleLocus
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial
namespace ArtinGaloisProofs.MinimalPrimeEtale
open ArtinGalois.Fam ArtinGalois.Fam.F12_three
open DworkFamily.St (Ql)

section conc
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)
  (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x)

abbrev etaleComponentAlgebra : Algebra (WeightDiamondIwasawaAlgebra D c) (XX C ls hls) :=
  (inferInstance : Algebra (ArtinGaloisProofs.F8F_rec.base ls hls).A ((ArtinGaloisProofs.F8F_rec.base ls hls).X C))

theorem mkX_levelwiseAlgebraMap (s : bS D c) : mkX C ls hls (levelwiseAlgebraMap D c s) = sX C ls hls (ls s) := by
  show Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base ls hls).incl (levelwiseAlgebraMap D c s)) =
    Ideal.Quotient.mk _ (algebraMap (ArtinGaloisProofs.F8F_rec.base ls hls).A (ArtinGaloisProofs.F8F_rec.base ls hls).T (ls s))
  rw [ArtinGaloisProofs.F8F_rec.incl_levelwiseAlgebraMap₂]
  rfl

theorem sep_pt (hU : Up) (hC : C.FamilyComplexHypotheses) (hsurj : Function.Surjective ls) {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor C.loci φ0) (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) (hsep : SeparatesAboveOrigin 𝓕 l) {χ : Arith D} (ho : χ.IsOrigin)
    (hov : LiesOverCharacter χ (𝓕.x0.comp 𝓕.π)) (y : XX C ls hls →+* Ql B.p) (hy : y.comp (mkX C ls hls) = 𝓕.x0.comp 𝓕.π)
    (z : XX C ls hls →+* Ql B.p) (hz : z.comp (sX C ls hls) = y.comp (sX C ls hls))
    (hzt : z (mkX C ls hls (tB l)) = y (mkX C ls hls (tB l))) : z = y := by
  have hzy : z.comp (mkX C ls hls) = 𝓕.x0.comp 𝓕.π := by
    refine hsep χ _ ho ?_ ?_ ?_
    · obtain ⟨fS, hfS, hf⟩ := hov
      refine ⟨fS, hfS, fun s x hx => ?_⟩
      rw [← hf s x hx, ← hy]
      show z (mkX C ls hls (levelwiseAlgebraMap D c s)) = y (mkX C ls hls (levelwiseAlgebraMap D c s))
      rw [mkX_levelwiseAlgebraMap]
      exact RingHom.congr_fun hz (ls s)
    · show C.OccursInDegree D.β _
      exact ArtinGaloisProofs.F8F_rec.occurs_of_supportIdeal_le_ker C hU.occurringPointsClosed₂ hC (ArtinGaloisProofs.F8F_rec.base ls hls) (z.comp (Ideal.Quotient.mk _))
        (fun a ha => by rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero])
    · show z (mkX C ls hls (tB l)) = _
      rw [hzt, ← RingHom.comp_apply y, hy]
      rfl
  have hy' : z.comp (mkX C ls hls) = y.comp (mkX C ls hls) := hzy.trans hy.symm
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
  obtain ⟨t', rfl⟩ := ArtinGaloisProofs.F8F_rec.incl_surj (ArtinGaloisProofs.F8F_rec.base ls hls) hsurj a
  exact RingHom.congr_fun hy' t'

theorem min_comap (P : Ideal (XX C ls hls)) (hP : P ∈ minimalPrimes (XX C ls hls)) :
    P.comap (Ideal.Quotient.mk _) ∈ ((ArtinGaloisProofs.F8F_rec.base ls hls).OccurringPointsIdeal C).minimalPrimes := by
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨P, hP, rfl⟩

theorem uniq_min (hU : Up) (hC : C.FamilyComplexHypotheses) {L : Type} [Field L] (y : XX C ls hls →+* L)
    (hg : C.Good (y.comp (mkX C ls hls))) (Q Q' : Ideal (XX C ls hls)) (hQ : Q ∈ minimalPrimes (XX C ls hls))
    (hQ' : Q' ∈ minimalPrimes (XX C ls hls)) (h1 : Q ≤ RingHom.ker y) (h2 : Q' ≤ RingHom.ker y) : Q' = Q := by
  have hu := ArtinGaloisProofs.f6_64.one_comp (ArtinGaloisProofs.F8F_rec.base ls hls) C hU.f63 hC C.EisensteinClosureIdeal (y.comp (Ideal.Quotient.mk _))
    (ArtinGaloisProofs.F8F_rec.goodAwayFromIdeal_of_good C _ hg)
  have hle : ∀ P : Ideal (XX C ls hls), P ≤ RingHom.ker y →
      P.comap (Ideal.Quotient.mk _) ≤ RingHom.ker (y.comp (Ideal.Quotient.mk _)) := fun P hP a ha => hP ha
  have e := hu.unique ⟨min_comap C ls hls Q' hQ', hle Q' h2⟩ ⟨min_comap C ls hls Q hQ, hle Q h1⟩
  exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective e

theorem etale_at (hU : Up) (hC : C.FamilyComplexHypotheses) (y : XX C ls hls →+* Ql B.p)
    (hg : C.Good (y.comp (mkX C ls hls))) (Q : Ideal (XX C ls hls)) (hQ : Q ∈ minimalPrimes (XX C ls hls))
    (hQy : Q ≤ RingHom.ker y) :
    letI := etaleComponentAlgebra C ls hls
    ∀ (P : Ideal (XX C ls hls ⧸ Q)) [P.IsPrime],
      P = RingHom.ker (Ideal.Quotient.lift Q y fun a ha => RingHom.mem_ker.1 (hQy ha)) →
      Algebra.IsEtaleAt (A := XX C ls hls ⧸ Q) (WeightDiamondIwasawaAlgebra D c) P := by
  letI := etaleComponentAlgebra C ls hls
  intro P _ hP
  have : Q.IsPrime := hQ.1.1
  let yZ : XX C ls hls ⧸ Q →+* Ql B.p := Ideal.Quotient.lift Q y fun a ha => RingHom.mem_ker.1 (hQy ha)
  have hgZ : C.IsUnobstructedOutside C.EisensteinClosureIdeal (((yZ.comp (Ideal.Quotient.mk Q)).comp
      (Ideal.Quotient.mk ((ArtinGaloisProofs.F8F_rec.base ls hls).OccurringPointsIdeal C))).comp (ArtinGaloisProofs.F8F_rec.base ls hls).incl) :=
    ArtinGaloisProofs.F8F_rec.goodAwayFromIdeal_of_good C _ hg
  let Z : (ArtinGaloisProofs.F8F_rec.base ls hls).GoodFamilyComponent C C.EisensteinClosureIdeal :=
    { Z := XX C ls hls ⧸ Q
      alg := by
        have i : Algebra (WeightDiamondIwasawaAlgebra D c) (XX C ls hls ⧸ Q) := Ideal.Quotient.algebra (WeightDiamondIwasawaAlgebra D c)
        exact i
      π := (Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk ((ArtinGaloisProofs.F8F_rec.base ls hls).OccurringPointsIdeal C))
      surj := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      hπ := fun _ => rfl
      comp := by
        rw [← RingHom.comap_ker, Ideal.mk_ker]
        exact min_comap C ls hls Q hQ
      good := ⟨Ql B.p, inferInstance, yZ, hgZ⟩ }
  obtain ⟨-, -, -, ⟨J', hJ', hJe⟩, -⟩ := (hU.f64 B D c H C hC C.EisensteinClosureIdeal (ArtinGaloisProofs.F8F_rec.base ls hls)).2 Z
  obtain ⟨a, ha, hya⟩ := (hJ' (Ql B.p) yZ).1 hgZ
  have := hJe a ha
  have hsub := (Algebra.basicOpen_subset_etaleLocus_iff (R := (ArtinGaloisProofs.F8F_rec.base ls hls).A) (A := Z.Z) (f := a)).2
    this.formallyEtale
  have hmem : (⟨P, inferInstance⟩ : PrimeSpectrum Z.Z) ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Z.Z)) := by
    show a ∉ P
    rw [hP, RingHom.mem_ker]
    exact hya
  exact Algebra.mem_etaleLocus_iff.1 (hsub hmem)

end conc
end ArtinGaloisProofs.MinimalPrimeEtale
