import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.LogarithmsAndWeights

set_option autoImplicit false
noncomputable section
open scoped Classical
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
namespace ArtinGaloisProofs.HodgeTateWeightRelation
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem F_facts (d9 : I9 d8) : d7.frakKPlus ≤ d9.F ∧ FiniteDimensional ℚ d9.F := by
  have := ArtinGaloisProofs.LargeFieldExistence.finiteDimensional_kkp₂ d7
  have := d1.fdQ
  have h := ArtinGaloisProofs.LargeFieldExistence.tower_top (inferInstance : FiniteDimensional ℚ (d7.frakKPlus ⊔ d1.Q' : Fld)) d9.tower d9.m le_rfl
  exact ⟨le_sup_left.trans h.1, h.2⟩

theorem extensionField_le_base_sup_auxiliaryField (d9 : I9 d8) : d7.kk ≤ d2.k ⊔ d9.F :=
  sup_le le_sup_left ((F_facts d9).1.trans le_sup_right)

theorem compositum_le_base_sup_auxiliaryField_sup (d9 : I9 d8) : d7.frakKCompositumM ≤ d2.k ⊔ d9.F ⊔ d6.M :=
  sup_le ((extensionField_le_base_sup_auxiliaryField d9).trans le_sup_left) le_sup_right

theorem plusField_le_base_sup_auxiliaryField (d9 : I9 d8) : d2.kp ≤ d2.k ⊔ d9.F :=
  (ArtinGaloisProofs.LargeFieldExistence.field_le_largerField d7).trans ((F_facts d9).1.trans le_sup_right)

theorem kF_le_K (d9 : I9 d8) : d2.k ⊔ d9.F ≤ d9.K := by
  unfold ArtinGalois.Data.I9.K ArtinGalois.Data.Kf
  exact sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)

theorem finiteDimensional_K_sup_dihedralField (d9 : I9 d8) : FiniteDimensional ℚ (d9.K ⊔ d6.Mt : Fld) := by
  have := (F_facts d9).2
  have := d1.fdL
  have := ArtinGaloisProofs.LargeFieldExistence.fd_cyc p (Fact.out : p.Prime).pos
  have := ArtinGaloisProofs.LargeFieldExistence.dihedralField_finiteDimensional d6
  unfold ArtinGalois.Data.I9.K ArtinGalois.Data.Kf
  infer_instance

theorem inv_conj_mem_gal_dihedralField {t h : AbsGaloisRat} (ht : t ∈ Gal d2.kp) (hh : h ∈ Gal d6.Mt) : t⁻¹ * h * t ∈ Gal d6.Mt := by
  obtain ⟨hk, hc, hw⟩ := (d6.hMt h).1 hh
  have hti : t⁻¹ ∈ Gal d2.kp := inv_mem ht
  refine (d6.hMt _).2 ⟨mul_mem (mul_mem hti hk) ht, ?_, ?_⟩
  · have e1 := d6.cocyc t⁻¹ hti (h * t) (mul_mem hk ht)
    have e2 := d6.cocyc h hk t ht
    have e0 := d6.cocyc t⁻¹ hti t ht
    rw [inv_mul_cancel, ArtinGaloisProofs.LargeFieldExistence.c_one] at e0
    rw [mul_assoc, e1, e2, hc, hw, zero_add, Int.cast_one, one_mul]
    exact e0.symm
  · have h1 : h (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := by
      by_contra hne
      have : d2.ω h = -1 := by simp [ArtinGalois.Data.I2.ω, ArtinGalois.Data.quad, hne]
      rw [hw] at this; exact absurd this (by decide)
    have h2 := ArtinGaloisProofs.InducedHodgeTateWeightStep.conj_mem_gal_sqrtField t (ArtinGaloisProofs.InducedHodgeTateWeightStep.mem_gal_sqrtField_iff₃.2 h1)
    exact ArtinGaloisProofs.LargeFieldExistence.omega_one_of (ArtinGaloisProofs.InducedHodgeTateWeightStep.mem_gal_sqrtField_iff₃.1 h2)

theorem inv_conj_mem_gal_kM (d9 : I9 d8) {t h : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hh : h ∈ Gal (d9.K ⊔ d6.Mt)) :
    t⁻¹ * h * t ∈ Gal d7.frakKCompositumM := by
  obtain ⟨hK, hMt⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 hh
  have tk : t ∈ Gal d7.kk := gal_anti (extensionField_le_base_sup_auxiliaryField d9) ht
  have hk : h ∈ Gal d7.kk := gal_anti ((extensionField_le_base_sup_auxiliaryField d9).trans (kF_le_K d9)) hK
  refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨mul_mem (mul_mem (inv_mem tk) hk) tk, ?_⟩
  exact gal_anti (ArtinGaloisProofs.LargeFieldExistence.M_le_dihedralField d6) (inv_conj_mem_gal_dihedralField (gal_anti (plusField_le_base_sup_auxiliaryField d9) ht) hMt)

def v (d8 : I8 d7) (t h : AbsGaloisRat) : Ql p := (d8.ψ (t⁻¹ * h * t)).val 0 0

theorem v_near (d9 : I9 d8) {t h : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hh : h ∈ Gal (d9.K ⊔ d6.Mt)) :
    ‖v d8 t h - 1‖ < 1 :=
  d8.hψ.2.1 _ (inv_conj_mem_gal_kM d9 ht hh)

theorem v_mul (d9 : I9 d8) {t h1 h2 : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) (h1m : h1 ∈ Gal (d9.K ⊔ d6.Mt))
    (h2m : h2 ∈ Gal (d9.K ⊔ d6.Mt)) : v d8 t (h1 * h2) = v d8 t h1 * v d8 t h2 := by
  unfold v
  rw [show t⁻¹ * (h1 * h2) * t = (t⁻¹ * h1 * t) * (t⁻¹ * h2 * t) by group]
  exact ArtinGaloisProofs.LargeFieldExistence.val_mul d8.hψ.1 (inv_conj_mem_gal_kM d9 ht h1m) (inv_conj_mem_gal_kM d9 ht h2m)

theorem v_conj (d9 : I9 d8) {t t' g h : AbsGaloisRat} (hm : t'⁻¹ * g⁻¹ * t ∈ Gal d7.frakKCompositumM) (ht' : t' ∈ Gal (d2.k ⊔ d9.F))
    (hh : h ∈ Gal (d9.K ⊔ d6.Mt)) : v d8 t (g * h * g⁻¹) = v d8 t' h := by
  unfold v
  rw [show t⁻¹ * (g * h * g⁻¹) * t = (t'⁻¹ * g⁻¹ * t)⁻¹ * (t'⁻¹ * h * t') * (t'⁻¹ * g⁻¹ * t) by group,
    ArtinGaloisProofs.LargeFieldExistence.psi_conj d8.hψ.1 hm (inv_conj_mem_gal_kM d9 ht' hh)]

end ArtinGaloisProofs.HodgeTateWeightRelation
