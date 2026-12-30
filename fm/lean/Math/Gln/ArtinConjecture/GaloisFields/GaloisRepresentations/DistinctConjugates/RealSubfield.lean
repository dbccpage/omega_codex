import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.Inertia
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.ConjugateValues
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.DistinctPlaces
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.SplitTotallyReal
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.AnticyclotomicAliases

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsAbelianProPQuotient₂ SmallV sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
noncomputable section
namespace ArtinGaloisProofs.InertiaIndexTwoSplitting
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ gal_sup gal_le gal_open cc_neg apply_sqrt_eq_or_eq_neg₂ same_smul)

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}

abbrev R (d7 : I7 d6) : Fld := d7.frakKPlus ⊔ d6.M

abbrev x1 (d2 : I2 d1) : Qb := ArtinGalois.Data.sq (-(d2.q1 : ℚ))

theorem x1_mem : x1 d2 ∈ d7.frakKCompositumM :=
  ArtinGaloisProofs.InertiaImageInvariantHom.subfieldE_le_compositum (d7 := d7) (IntermediateField.mem_adjoin_simple_self ℚ _)

theorem x1_ne : x1 d2 ≠ 0 := by
  have hq : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
  exact ArtinGaloisProofs.DecompositionGroupSplitting.sq_ne (by linarith)

theorem R_le : R d7 ≤ d7.frakKCompositumM :=
  sup_le ((le_sup_right : d7.frakKPlus ≤ d7.kk).trans le_sup_left) le_sup_right

theorem field_le_largerField : d2.kp ≤ d7.frakKPlus := d7.st2.1.1.trans le_sup_left

theorem mem_gal_kM_of_fix {b : AbsGaloisRat} (hb : b ∈ Gal (R d7)) (h1 : b (x1 d2) = x1 d2) : b ∈ Gal d7.frakKCompositumM := by
  obtain ⟨hkkp, hM⟩ := gal_sup.1 hb
  have hkp : b ∈ Gal d2.kp := gal_le (field_le_largerField (d7 := d7)) hkkp
  obtain ⟨hq, hl⟩ := gal_sup.1 hkp
  have hE : b ∈ Gal d2.E := mem_gal_sqrtField_iff₃.2 h1
  have h2 : b ∈ Gal (sqrtF (-(d2.q2 : ℚ))) := by
    rw [mem_gal_sqrtField_iff₃]
    refine ArtinGaloisProofs.DecompositionGroupSplitting.fix_of_prod (u := x1 d2) (w := ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2)) ?_ x1_ne h1
      (mem_gal_sqrtField_iff₃.1 hq)
    have := ArtinGaloisProofs.DecompositionGroupSplitting.prod_sq (-(d2.q1 : ℚ)) (-(d2.q2 : ℚ))
    rwa [neg_mul_neg] at this
  have hk : b ∈ Gal d2.k := gal_sup.2 ⟨gal_sup.2 ⟨hE, h2⟩, hl⟩
  exact gal_sup.2 ⟨gal_sup.2 ⟨hk, hkkp⟩, hM⟩

theorem mem_gal_or_mul_mem_gal {b c : AbsGaloisRat} (hb : b ∈ Gal (R d7)) (hcR : c ∈ Gal (R d7)) (hc1 : c (x1 d2) = -x1 d2) :
    b ∈ Gal d7.frakKCompositumM ∨ b * c ∈ Gal d7.frakKCompositumM := by
  rcases apply_sqrt_eq_or_eq_neg₂ (-(d2.q1 : ℚ)) b with h | h
  · exact Or.inl (mem_gal_kM_of_fix hb h)
  · right
    refine mem_gal_kM_of_fix (mul_mem hb hcR) ?_
    rw [AlgEquiv.mul_apply, hc1, map_neg, h, neg_neg]

theorem not_mem_gal_kM_of_neg {c : AbsGaloisRat} (hc1 : c (x1 d2) = -x1 d2) : c ∉ Gal d7.frakKCompositumM := fun h => by
  have e := gal_iff.1 h _ (x1_mem (d7 := d7))
  rw [hc1] at e
  have h2 : (2 : Qb) * x1 d2 = 0 := by linear_combination -e
  exact x1_ne ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

theorem c_facts (d9 : I9 d8) {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) : c ∈ Gal (R d7) ∧ c (x1 d2) = -x1 d2 := by
  refine ⟨gal_sup.2 ⟨gal_le (ArtinGaloisProofs.HodgeTateWeightRelation.F_facts d9).1 hc.1,
    gal_iff.2 fun x hx => hc.2.1 x ((le_sup_right : d6.M ≤ d1.L ⊔ d9.F ⊔ d6.M) hx)⟩, ?_⟩
  obtain ⟨c', hcc, hcc'⟩ := hc.2.2.1
  have hq : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
  have hneg := cc_neg hcc (a := -(d2.q1 : ℚ)) (by linarith)
  have hsk : x1 d2 ∈ d2.k ⊔ cyc p := (le_sup_left : d2.k ≤ d2.k ⊔ cyc p)
    ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k) (IntermediateField.mem_adjoin_simple_self ℚ _))
  rw [hcc' _ hsk]
  exact hneg

theorem cc_facts {τ : AbsGaloisRat} (hτ : RegularReciprocity.St.IsComplexConjugationElement τ) : τ ∈ Gal (R d7) ∧ τ ∉ Gal d7.frakKCompositumM := by
  have hq : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
  exact ⟨gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.mem_Gal_kkp_of_isCC d7 hτ, ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_M d6 hτ⟩,
    not_mem_gal_kM_of_neg (cc_neg hτ (a := -(d2.q1 : ℚ)) (by linarith))⟩

theorem relIndex_two {c : AbsGaloisRat} (hcR : c ∈ Gal (R d7)) (hc1 : c (x1 d2) = -x1 d2) :
    (Gal d7.frakKCompositumM).relIndex (Gal (R d7)) = 2 := by
  have hcM := not_mem_gal_kM_of_neg (d7 := d7) hc1
  rw [Subgroup.relIndex_eq_two_iff]
  refine ⟨c, hcR, fun b hb => ?_⟩
  rw [xor_iff_or_and_not_and]
  rcases mem_gal_or_mul_mem_gal hb hcR hc1 with h | h
  · exact ⟨Or.inr h, fun ⟨h1, _⟩ => hcM (by simpa using mul_mem (inv_mem h) h1)⟩
  · exact ⟨Or.inl h, fun ⟨_, h3⟩ => hcM (by simpa using mul_mem (inv_mem h3) h)⟩

theorem mem_gal_kM_of_mem_decomposition {Pv : Ideal Zb} (hO : Over p Pv) {g : AbsGaloisRat} (hd : g ∈ DecompositionGroupAt Pv) (hR : g ∈ Gal (R d7)) :
    g ∈ Gal d7.frakKCompositumM := by
  obtain ⟨hkkp, -⟩ := gal_sup.1 hR
  have hkp : g ∈ Gal d2.kp := gal_le (field_le_largerField (d7 := d7)) hkkp
  have h12 : g ∈ Gal (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) :=
    gal_iff.2 fun x hx => by simpa using d3.split Pv hO.1 hO.2 g hd 1 x hx
  have hk : g ∈ Gal d2.k := gal_sup.2 ⟨h12, (gal_sup.1 hkp).2⟩
  exact ArtinGaloisProofs.InducedRepresentationBreaks.mem_gal_compositum_of_mem_decomposition d7 hO hd (gal_sup.2 ⟨hk, hkkp⟩)

end ArtinGaloisProofs.InertiaIndexTwoSplitting
