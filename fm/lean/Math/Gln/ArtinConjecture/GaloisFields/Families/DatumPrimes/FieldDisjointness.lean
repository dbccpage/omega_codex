import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.InducedRepresentationHypotheses
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.InvolutionRestriction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InertiaAtSmallPlaces
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Classical Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 LieOverSamePlace TotReal sqrtF)
noncomputable section
namespace ArtinGaloisProofs.F0L_fld

theorem natCast_mem_under_iff₂ {A : Fld} {Q : Ideal Zb} {m : ℕ} : (m : 𝓞 A) ∈ Q.under (𝓞 A) ↔ (m : Zb) ∈ Q := by
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem inf_bot {a : ℚ} (ha : a < 0) {F' : Fld} (hF : TotReal F') : sqrtF a ⊓ F' = ⊥ := by
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hxE, hxF⟩ := IntermediateField.mem_inf.1 hx
  refine IntermediateField.mem_bot.2 ((InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 fun g => ?_)
  rcases ArtinGaloisProofs.InducedHodgeTateWeightStep.apply_sqrt_eq_or_eq_neg₂ a g with h | h
  · exact ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (ArtinGaloisProofs.InducedHodgeTateWeightStep.mem_gal_sqrtField_iff₃.2 h) x hxE
  · have h2 : c * g ∈ Gal (sqrtF a) := ArtinGaloisProofs.InducedHodgeTateWeightStep.mem_gal_sqrtField_iff₃.2 (by
      rw [AlgEquiv.mul_apply, h, map_neg, ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_neg hc ha, neg_neg])
    have h3 := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 h2 x hxE
    rw [AlgEquiv.mul_apply] at h3
    exact c.injective (h3.trans (hF c hc x hxF).symm)

theorem ind_under {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {P : Ideal Zb} (hP : DworkFamily.St.Ind j P) {A : Fld}
    {e : RamanujanSelberg.Pl A} (he : ArtinGalois.Fam.Ind (j.comp (algebraMap A Qb)) e) : P.under (𝓞 A) = e.asIdeal := by
  ext x
  rw [Ideal.under_def, Ideal.mem_comap]
  exact (hP _).trans (he x).symm

end ArtinGaloisProofs.F0L_fld

theorem ArtinGalois.Fam.F0K_dat.pFld_holds : ArtinGalois.Fam.F0K_dat.FieldDisjointnessProperties := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 F' hF hle
  refine ⟨?_, ?_, ArtinGaloisProofs.FixedInfinitePlace.K_stab d9⟩
  · exact ArtinGaloisProofs.F0L_fld.inf_bot (neg_neg_of_pos (by exact_mod_cast d2.prime.1.pos)) hF
  · exact (ArtinGaloisProofs.B3pre1.frakK_le_compositum d9).trans (sup_le (hle.trans le_sup_right) le_sup_left)

theorem ArtinGalois.Fam.F0K_dat.pOut_holds : ArtinGalois.Fam.F0K_dat.ExistsPlaceAbovePOutside := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 F' hfd hkk vv hvv
  haveI : NumberField F' := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  haveI := d3.o1.1
  haveI := d3.o1.1.isPrime
  have hpm : (p : 𝓞 F') ∈ d3.v1.under (𝓞 F') := ArtinGaloisProofs.F0L_fld.natCast_mem_under_iff₂.2 d3.o1.2
  have hne : d3.v1.under (𝓞 F') ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hpm
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hpm)
  refine ⟨⟨d3.v1.under (𝓞 F'), inferInstance, hne⟩, hpm, ?_⟩
  rintro ⟨w, ⟨Q, hQ, hQw, hQv⟩, ⟨e, ⟨Q1, -, hQ1w, hQ1e⟩, hInd⟩, ⟨Q2, -, hQ2w, hQ2v⟩⟩
  have hQE : LieOverSamePlace d2.E Q d3.v1 :=
    ((ArtinGaloisProofs.F8E_8b.samePl_mono le_sup_left (hQw.trans hQ1w.symm)).trans hQ1e).trans
      ((ArtinGaloisProofs.F0L_fld.ind_under d3.hP hInd).symm.trans d3.e1.symm)
  have hQk : LieOverSamePlace d2.k Q d3.v0 := by
    refine Eq.trans ?_ d7.hfv.2
    refine ArtinGaloisProofs.F8E_8b.samePl_mono (le_sup_left : d2.k ≤ d7.kk) ?_
    exact ((ArtinGaloisProofs.F8E_8b.samePl_mono hkk (hQw.trans hQ2w.symm)).trans hQ2v).trans hvv.2.symm
  haveI := hQ.isPrime
  obtain ⟨g, hg, hgQ⟩ := CharactersWithLocalConditions.trans_primes F' d3.v1 Q hQv.symm
  obtain ⟨h, hh, hhQ⟩ := CharactersWithLocalConditions.trans_primes d2.E d3.v1 Q hQE.symm
  have hdec : h⁻¹ * g ∈ DecompositionGroupAt d3.v1 := by
    show (h⁻¹ * g) • d3.v1 = d3.v1
    rw [mul_smul, ← hgQ, hhQ, inv_smul_smul]
  have hgE : g ∈ Gal d2.E := by
    have hfix : h⁻¹ * g ∈ Gal d2.E := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.2 fun x hx =>
      d3.split d3.v1 d3.o1.1 d3.o1.2 _ hdec 1 x ((le_sup_left : d2.E ≤ _) hx)
    have := mul_mem hh hfix
    rwa [mul_inv_cancel_left] at this
  have hgk : g ∈ Gal d2.k :=
    ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le ((le_sup_left : d2.k ≤ d7.kk).trans hkk) (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨hgE, hg⟩)
  apply d3.ne
  refine hQk.symm.trans ?_
  rw [hgQ]
  exact ArtinGaloisProofs.F8E_8b.samePl_smul hgk d3.v1
