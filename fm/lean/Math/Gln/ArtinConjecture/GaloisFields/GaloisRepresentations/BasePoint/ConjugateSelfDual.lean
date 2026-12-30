import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.InducedConjugateSelfDual

set_option autoImplicit false
set_option maxHeartbeats 800000

open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.InducedConjugateSelfDual

theorem cc_sq {c : AbsGaloisRat} (h : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  refine AlgEquiv.ext fun x => φ.injective ?_
  simp [AlgEquiv.mul_apply, hφ]

theorem cc_fix_sq {c : AbsGaloisRat} (h : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} (ha : 0 ≤ a) : c (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  obtain ⟨φ, hφ⟩ := h
  refine φ.injective ?_
  rw [hφ]
  have hs : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ two_pos)
  have h2 : φ (ArtinGalois.Data.sq a) ^ 2 = ((a : ℝ) : ℂ) := by rw [← map_pow, hs]; simp
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have : (φ (ArtinGalois.Data.sq a)).im = 0 := by
    rcases mul_eq_zero.1 (show (φ (ArtinGalois.Data.sq a)).re * (φ (ArtinGalois.Data.sq a)).im = 0 by linarith) with hr | hi
    · rw [hr] at hre
      nlinarith [sq_nonneg (φ (ArtinGalois.Data.sq a)).im]
    · exact hi
  exact Complex.conj_eq_iff_im.2 this

theorem map_sqrtField_le (c : AbsGaloisRat) (a : ℚ) : (sqrtF a).map (c : Qb →ₐ[ℚ] Qb) ≤ sqrtF a := by
  rw [sqrtF, IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
  have hs : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ two_pos)
  have e : c (ArtinGalois.Data.sq a) ^ 2 = ArtinGalois.Data.sq a ^ 2 := by rw [← map_pow, hs, AlgEquiv.commutes]
  have hm := IntermediateField.mem_adjoin_simple_self ℚ (ArtinGalois.Data.sq a)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · exact (congrArg (· ∈ IntermediateField.adjoin ℚ {ArtinGalois.Data.sq a}) h).mpr hm
  · exact (congrArg (· ∈ IntermediateField.adjoin ℚ {ArtinGalois.Data.sq a}) h).mpr (neg_mem hm)

theorem map_of_real {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {F : Fld} (hF : TotReal F) :
    F.map (c : Qb →ₐ[ℚ] Qb) ≤ F := by
  rintro _ ⟨x, hx, rfl⟩
  exact (congrArg (· ∈ F) (hF c hc x hx)).mpr hx

theorem conj_gal {c : AbsGaloisRat} (c2 : c * c = 1) {F : Fld} (hF : F.map (c : Qb →ₐ[ℚ] Qb) ≤ F) {h : AbsGaloisRat}
    (hh : h ∈ Gal F) : c * h * c ∈ Gal F := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  intro x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hh (c x) (hF ⟨x, hx, rfl⟩), ← AlgEquiv.mul_apply, c2]
  rfl

end ArtinGaloisProofs.InducedConjugateSelfDual

namespace ArtinGalois.BNodes
open ArtinGaloisProofs.InducedConjugateSelfDual

theorem seedConjugateSelfDual_holds : SeedConjugateSelfDual := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 c hc
  obtain ⟨hrep, -, -, hanti, -⟩ := d8.hψ
  have c2 := cc_sq hc
  have r2 : TotReal d7.s2 := d7.st2.1.2.2.2.1
  have r3 : TotReal d7.s3 := d7.st3.1.2.2.2.1
  have rp : TotReal d2.kp := d7.st2.1.2.2.1
  have hkk : d7.kk.map (c : Qb →ₐ[ℚ] Qb) ≤ d7.kk := by
    simp only [I7.kk, I7.frakKPlus, I2.k, I2.E, IntermediateField.map_sup]
    exact sup_le_sup (sup_le_sup (sup_le_sup (map_sqrtField_le c _) (map_sqrtField_le c _)) (map_sqrtField_le c _))
      (sup_le_sup (map_of_real hc r2) (map_of_real hc r3))
  have const_mem_plusField : c ∈ Gal d2.kp := by
    rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => rp c hc x hx
  have w1 : (d2.ω c : ZMod p) = 1 := by
    simp [I2.ω, quad, cc_fix_sq hc (show (0 : ℚ) ≤ (d2.l1 : ℚ) from Nat.cast_nonneg d2.l1)]
  have h1 : d6.c 1 = 0 := by
    simpa [I2.ω, quad] using d6.cocyc 1 (one_mem _) 1 (one_mem _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    have := d3.ge7
    omega
  have cc0 : d6.c c = 0 := by
    have h := d6.cocyc c const_mem_plusField c const_mem_plusField
    rw [c2, h1, w1, one_mul, ← two_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h2
  have hM : ∀ h ∈ Gal d7.frakKCompositumM, c * h * c ∈ Gal d7.frakKCompositumM := by
    intro h hh
    simp only [I7.frakKCompositumM, Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf] at hh ⊢
    refine ⟨conj_gal c2 hkk hh.1, ?_⟩
    have h0 := (d6.hM h).1 hh.2
    refine (d6.hM _).2 ⟨mul_mem (mul_mem const_mem_plusField h0.1) const_mem_plusField, ?_⟩
    rw [mul_assoc, d6.cocyc c const_mem_plusField _ (mul_mem h0.1 const_mem_plusField), d6.cocyc h h0.1 c const_mem_plusField, cc0, h0.2]
    simp
  exact indRep_conjugate_selfDual d8.s d8.cos d8.ψ hrep.1 c c2 (fun h hh => conj_gal c2 hkk hh) hM (fun h hh => hanti c hc h hh)

end ArtinGalois.BNodes
