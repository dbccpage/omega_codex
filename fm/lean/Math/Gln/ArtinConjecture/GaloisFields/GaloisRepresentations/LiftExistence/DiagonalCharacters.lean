import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.CocycleKernel
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift LocalLiftingRing

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def vertexCharacter (d8 : I8 d7) (x : Fin p) (g : AbsGaloisRat) : Ql p := (d8.ψ ((d8.s x)⁻¹ * g * d8.s x)).val 0 0

def H0 (d9 : I9 d8) : Subgroup AbsGaloisRat := Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F ⊔ d6.Mt)

def SeedDist (d9 : I9 d8) : Prop :=
  (∀ x y : Fin p, d6.c (d8.s y) = -d6.c (d8.s x) → d6.c (d8.s x) ≠ 0 → ∃ g ∈ H0 d9, vertexCharacter d8 x g ≠ vertexCharacter d8 y g) ∧
  ∀ x y x' y' : Fin p, d6.c (d8.s y) = -d6.c (d8.s x) → d6.c (d8.s y') = -d6.c (d8.s x') → d6.c (d8.s x) ≠ 0 →
    d6.c (d8.s x') ≠ 0 → d6.c (d8.s x) ≠ d6.c (d8.s x') →
    ∃ g ∈ H0 d9, vertexCharacter d8 x g * vertexCharacter d8 y' g ≠ vertexCharacter d8 x' g * vertexCharacter d8 y g

omit [Fact p.Prime] in
theorem gal_sup_iff {K L : Fld} {g : AbsGaloisRat} : g ∈ Gal (K ⊔ L) ↔ g ∈ Gal K ∧ g ∈ Gal L := by
  show g ∈ (K ⊔ L).fixingSubgroup ↔ _
  rw [IntermediateField.fixingSubgroup_sup]
  rfl

theorem cosetRep_mem_gal_realSubfield (x : Fin p) : d8.s x ∈ Gal d2.kp :=
  CharactersWithLocalConditions.Gal_anti (realSubfield_le_cmField.trans le_sup_left) (d8.cos.1 x)

theorem idx_inj : Function.Injective fun x : Fin p => d6.c (d8.s x) := by
  intro x y h
  apply d8.cos.2.1 x y
  have hx := cosetRep_mem_gal_realSubfield (d8 := d8) x
  have hy := cosetRep_mem_gal_realSubfield (d8 := d8) y
  show (d8.s x)⁻¹ * d8.s y ∈ Gal (d7.kk ⊔ d6.M)
  rw [gal_sup_iff]
  refine ⟨mul_mem (inv_mem (d8.cos.1 x)) (d8.cos.1 y), (mem_gal_iff_cocycle_eq_zero d6 (mul_mem (inv_mem hx) hy)).2 ?_⟩
  have h' : d6.c (d8.s x) = d6.c (d8.s y) := h
  rw [c_inv_mul d6 hx hy, h', sub_self, mul_zero]

theorem idx_bij : Function.Bijective fun x : Fin p => d6.c (d8.s x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨idx_inj, by simp⟩

variable (d9 : I9 d8)

theorem seed_mono {g : AbsGaloisRat} (hg : g ∈ Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F)) (x y : Fin p)
    (hne : d6.c (d8.s x) ≠ (d2.ω g : ZMod p) * d6.c (d8.s y) + d6.c g) : (d8.r0 g).val x y = 0 := by
  have hgk : g ∈ Gal d7.kk := CharactersWithLocalConditions.Gal_anti (frakK_le_compositum d9) hg
  have hgp : g ∈ Gal d2.kp := CharactersWithLocalConditions.Gal_anti (realSubfield_le_cmField.trans le_sup_left) hgk
  have hx := cosetRep_mem_gal_realSubfield (d8 := d8) x
  have hy := cosetRep_mem_gal_realSubfield (d8 := d8) y
  show (ArtinGalois.Data.IndRep d8.s d7.frakKCompositumM d8.ψ g).val x y = 0
  rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep d8.hψ.1 d8.cos hgk]
  show (if (d8.s x)⁻¹ * g * d8.s y ∈ Gal d7.frakKCompositumM then (d8.ψ ((d8.s x)⁻¹ * g * d8.s y)).val 0 0 else 0) = 0
  rw [if_neg]
  intro hmem
  have hM : (d8.s x)⁻¹ * (g * d8.s y) ∈ Gal d6.M := by
    rw [← mul_assoc]; exact ((gal_sup_iff (K := d7.kk)).1 hmem).2
  have h0 := (mem_gal_iff_cocycle_eq_zero d6 (mul_mem (inv_mem hx) (mul_mem hgp hy))).1 hM
  rw [c_inv_mul d6 hx (mul_mem hgp hy), d6.cocyc g hgp _ hy] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact omega_ne _ h1
  · exact hne (by linear_combination -h1)

theorem seed_onto (h9 : d9.Claims) (c0 : ZMod p) :
    ∃ g ∈ Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F), g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) ∧
      d6.c g = c0 := by
  obtain ⟨σ4, hσ4, hc4, hω4⟩ := d6.onto c0 1 (Or.inl rfl)
  obtain ⟨g, hg, -, hk, -, h4⟩ := h9.2.1 1 (one_mem _) 1 1 (one_mem _) σ4 hσ4
  have hgk : g ∈ Gal (d2.k ⊔ d9.F) :=
    gal_sup_iff.2 ⟨CharactersWithLocalConditions.mem_Gal.2 fun x hx => by simpa using hk x hx, hg⟩
  have hgp : g ∈ Gal d2.kp := CharactersWithLocalConditions.Gal_anti (realSubfield_le_admissibleField d9) hg
  refine ⟨g, (gal_eq d9) ▸ hgk, ?_, ?_⟩
  · rw [h4 _ (sqrt_mem_overfield_admissible (d6 := d6))]
    unfold I2.ω quad at hω4
    by_contra hne
    rw [if_neg hne] at hω4
    norm_num at hω4
  · have hm : σ4⁻¹ * g ∈ Gal d6.Mt := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
      show σ4⁻¹ (g x) = x
      rw [h4 x hx]
      exact AlgEquiv.symm_apply_apply σ4 x
    have h0 := ((d6.hMt _).1 hm).2.1
    rw [c_inv_mul d6 hσ4 hgp, hω4, Int.cast_one, one_mul, sub_eq_zero] at h0
    rw [h0, hc4]

theorem H0_le : H0 d9 ≤ Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) := fun g hg => (gal_sup_iff.1 hg).1

theorem seed_diag {g : AbsGaloisRat} (hg : g ∈ H0 d9) : (d8.r0 g).val = Matrix.diagonal fun x => vertexCharacter d8 x g := by
  obtain ⟨hgF, hgM⟩ := gal_sup_iff.1 hg
  have hgk : g ∈ Gal d7.kk := CharactersWithLocalConditions.Gal_anti (frakK_le_compositum d9) hgF
  obtain ⟨hgp, hc, hω⟩ := (d6.hMt g).1 hgM
  refine ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep_diag d8.hψ.1 d8.cos hgk fun x => ?_
  have hx := cosetRep_mem_gal_realSubfield (d8 := d8) x
  show (d8.s x)⁻¹ * g * d8.s x ∈ Gal (d7.kk ⊔ d6.M)
  refine gal_sup_iff.2 ⟨mul_mem (mul_mem (inv_mem (d8.cos.1 x)) hgk) (d8.cos.1 x), ?_⟩
  rw [mul_assoc, mem_gal_iff_cocycle_eq_zero d6 (mul_mem (inv_mem hx) (mul_mem hgp hx)), c_inv_mul d6 hx (mul_mem hgp hx),
    d6.cocyc g hgp _ hx, hc, hω, Int.cast_one, one_mul, zero_add, sub_self, mul_zero]

end data
end ArtinGaloisProofs.B3pre1
