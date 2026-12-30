import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
set_option autoImplicit false
open scoped NumberField Pointwise Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

lemma sq_spec (x : ℚ) : ArtinGalois.Data.sq x ^ 2 = algebraMap ℚ Qb x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb x) two_pos)

lemma mem_of_sq {K : Fld} {a b c : Qb} {q : ℚ} (hq : q ≠ 0) (ha : a ∈ K) (hb : b ∈ K)
    (h : (a * b) ^ 2 = (algebraMap ℚ Qb q * c) ^ 2) : c ∈ K := by
  have h' : (a * b - algebraMap ℚ Qb q * c) * (a * b + algebraMap ℚ Qb q * c) = 0 := by
    linear_combination h
  have hq' : algebraMap ℚ Qb q ≠ 0 := by simpa using hq
  have hinv : (algebraMap ℚ Qb q)⁻¹ ∈ K := by rw [← map_inv₀]; exact K.algebraMap_mem _
  rcases mul_eq_zero.1 h' with h1 | h1
  · have : c = (algebraMap ℚ Qb q)⁻¹ * (a * b) := by
      rw [eq_inv_mul_iff_mul_eq₀ hq']; linear_combination -h1
    rw [this]; exact K.mul_mem hinv (K.mul_mem ha hb)
  · have : c = (algebraMap ℚ Qb q)⁻¹ * -(a * b) := by
      rw [eq_inv_mul_iff_mul_eq₀ hq']; linear_combination h1
    rw [this]; exact K.mul_mem hinv (K.neg_mem (K.mul_mem ha hb))

lemma sq_mem (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.mem_adjoin_simple_self ℚ _

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

theorem t0_le_F : d9.t 0 ≤ d9.F := by
  have key : ∀ i ≤ d9.m, d9.t 0 ≤ d9.t i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (Nat.le_of_succ_le hi)).trans (d9.tower.2 i hi).1.1
  exact key _ le_rfl

theorem realSubfield_le_admissibleField : d2.kp ≤ d9.F := by
  have h0 : d9.t 0 = d7.frakKPlus ⊔ d1.Q' := d9.tower.1
  have : d2.kp ≤ d9.t 0 := by
    rw [h0]; exact (d7.st2.1.1.trans le_sup_left).trans le_sup_left
  exact this.trans (t0_le_F d9)

theorem cmField_le_quadraticExtension : d2.k ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F := by
  have hF : d9.F ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F := le_sup_left
  have hkp := (realSubfield_le_admissibleField d9).trans hF
  have ha : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F :=
    (le_sup_right : _ ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have hb : ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F :=
    hkp ((le_sup_left : sqrtF _ ≤ d2.kp) (sq_mem _))
  have hl : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F :=
    hkp ((le_sup_right : sqrtF _ ≤ d2.kp) (sq_mem _))
  have hq : (d2.q1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d2.prime.1.ne_zero
  have hc : ArtinGalois.Data.sq (-(d2.q2 : ℚ)) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F := by
    refine mem_of_sq hq ha hb ?_
    rw [mul_pow, mul_pow, sq_spec, sq_spec, sq_spec]
    simp only [map_neg, map_mul, map_natCast]
    ring
  show d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ _
  exact sup_le (sup_le (IntermediateField.adjoin_simple_le_iff.2 ha) (IntermediateField.adjoin_simple_le_iff.2 hc))
    (IntermediateField.adjoin_simple_le_iff.2 hl)

theorem gal_eq : Gal (d2.k ⊔ d9.F) = Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) :=
  le_antisymm (CharactersWithLocalConditions.Gal_anti (ArtinGaloisProofs.PolarizedExtensionReduction.adjoin_sqrt_neg_le_sup d9)) (CharactersWithLocalConditions.Gal_anti (sup_le (cmField_le_quadraticExtension d9) le_sup_left))

theorem sqrt_mem_overfield_admissible : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d6.Mt := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup d6.Mt]
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => ?_
  have hω := ((d6.hMt g).1 hg).2.2
  unfold I2.ω quad at hω
  split_ifs at hω with h
  exact h

theorem s_notin_F (hC : d9.Claims) : ArtinGalois.Data.sq (d2.l1 : ℚ) ∉ d9.F := by
  intro hs
  obtain ⟨σ4, hσ4, -, hω⟩ := d6.onto 0 (-1) (Or.inr rfl)
  obtain ⟨g, hg, -, -, -, h4⟩ := hC.2.1 1 (one_mem _) 1 1 (one_mem _) σ4 hσ4
  have e1 : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = σ4 (ArtinGalois.Data.sq (d2.l1 : ℚ)) := h4 _ (sqrt_mem_overfield_admissible (d6 := d6))
  have e2 : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := CharactersWithLocalConditions.mem_Gal.1 hg _ hs
  unfold I2.ω quad at hω
  rw [if_pos (e1.symm.trans e2)] at hω
  norm_num at hω

theorem admissible_largeField (hC : d9.Claims) :
    Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F := by
  obtain ⟨hr, hfd⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9
  refine ⟨ArtinGaloisProofs.ImageUnderFieldExtension.totallyReal_of_totReal hfd hr, ⟨d2.q1, Nat.cast_pos.2 d2.prime.1.pos, ?_⟩,
    ⟨d2.l1, Nat.cast_pos.2 d2.prime.2.2.1.pos, ?_⟩, s_notin_F d9 hC⟩
  · rw [sq_spec]; simp
  · rw [sq_spec]; simp

end data
end ArtinGaloisProofs.B3pre1
