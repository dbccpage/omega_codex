import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.ConclusionStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep

set_option autoImplicit false
open scoped Classical Pointwise
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf)
noncomputable section
namespace ArtinGaloisProofs.F0K_psi

theorem ground_le' {F Ω F' : Fld} (hFΩ : F ≤ Ω) (h : Ground F Ω F') : F ≤ F' ∧ F' ≤ Ω := by
  obtain ⟨m, t, h0, hm, hstep⟩ := h
  have key : ∀ i ≤ m, F ≤ t i ∧ t i ≤ Ω := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact ⟨le_rfl, hFΩ⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, -⟩ := ih (by omega)
      obtain ⟨hle, e, hc⟩ := hstep i (by omega)
      exact ⟨a.trans hc.1, hle⟩
  rw [← hm]; exact key m le_rfl

theorem isRep_mono {p n : ℕ} [Fact p.Prime] {A C : Fld} {ρ : Rep p n} (h : A ≤ C) (r : IsRep A ρ) :
    IsRep C ρ :=
  ⟨fun a ha b hb => r.1 a (gal_anti h ha) b (gal_anti h hb), r.2.mono fun g hg => gal_anti h hg⟩

theorem conj_psi {p : ℕ} [Fact p.Prime] {Mf : Fld} {ψ : Rep p 1} (hψ : IsRep Mf ψ) {s h : AbsGaloisRat}
    (hs : s ∈ Gal Mf) (hh : h ∈ Gal Mf) : ψ (s⁻¹ * h * s) = ψ h := by
  refine Units.ext (ArtinGaloisProofs.InducedHodgeTateWeightStep.one_ext ?_)
  have hs' : s⁻¹ ∈ Gal Mf := inv_mem hs
  rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul hψ (mul_mem hs' hh) hs, ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul hψ hs' hh]
  have e : (ψ s⁻¹).val 0 0 * (ψ s).val 0 0 = 1 := by
    rw [← ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul hψ hs' hs, inv_mul_cancel, ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_one hψ]
  calc (ψ s⁻¹).val 0 0 * (ψ h).val 0 0 * (ψ s).val 0 0
      = (ψ h).val 0 0 * ((ψ s⁻¹).val 0 0 * (ψ s).val 0 0) := by ring
    _ = (ψ h).val 0 0 := by rw [e, mul_one]

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

theorem kk_le_kF₂ {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) : d7.kk ≤ D.kF := by
  rw [← hD.2.2.1]; exact D.hkk

theorem kM_le_kF_sup {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) : d7.frakKCompositumM ≤ D.kF ⊔ (D.F ⊔ d6.M) :=
  sup_le ((kk_le_kF₂ hD).trans le_sup_left) ((le_sup_right : d6.M ≤ D.F ⊔ d6.M).trans le_sup_right)

theorem finiteDimensional_kF_sup_F_sup_M (D : ArtinGalois.Fam.Datum B) (d6 : I6 d5) : FiniteDimensional ℚ (D.kF ⊔ (D.F ⊔ d6.M) : Fld) := by
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.fd_M d6
  unfold ArtinGalois.Fam.Datum.kF; infer_instance

theorem F_le_and_le_omega {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) : d9.F ≤ D.F ∧ D.F ≤ d10.Ω :=
  ground_le' d10.hΩ.1 hD.1

theorem k_le {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) : d2.k ⊔ d9.F ≤ D.kF ⊔ (D.F ⊔ d6.M) :=
  sup_le ((le_sup_left : d2.k ≤ d7.kk).trans ((kk_le_kF₂ hD).trans le_sup_left))
    ((F_le_and_le_omega hD).1.trans ((le_sup_left : D.F ≤ D.F ⊔ d6.M).trans le_sup_right))

theorem crys_part {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) {P : Ideal Zb} (hP : Over B.p P)
    {j : Qb →+* Ql B.p} (hj : Ind j P) : IsCrystallineRep (localGaloisSubgroup j (D.kF ⊔ (D.F ⊔ d6.M)) P) (pullbackToLocalGalois j d8.ψ) := by
  have C := ctx B.p
  obtain ⟨a, ha⟩ := d8.cos.2.2 1 (one_mem _)
  have hs : d8.s a ∈ Gal d7.frakKCompositumM := by
    have := inv_mem ha
    simpa using this
  have hL := (d9.large.2.2.1 P hP j hj a).1
  refine (C.law.res 1 _ _ _ _ 1 1 (open_loc C _ hj (finiteDimensional_kF_sup_F_sup_M D d6)) (fun g hg => ?_) (fun g hg => ?_)).1 hL
  · simp only [inv_one, one_mul, mul_one]
    exact mem_locR.2 ⟨(mem_locR.1 hg).1, gal_anti (k_le hD) (mem_locR.1 hg).2⟩
  · simp only [inv_one, one_mul, mul_one]
    show d8.ψ (res j g) = d8.ψ ((d8.s a)⁻¹ * res j g * d8.s a)
    exact (conj_psi d8.hψ.1 hs (gal_anti (kM_le_kF_sup hD) (mem_locR.1 hg).2)).symm

theorem ht_part (hB : ArtinGalois.Fam.BaseOf B d4) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) {P : Ideal Zb}
    {j : Qb →+* Ql B.p} (hj : Ind j P) (hE : ∀ x ∈ B.E, j x = B.jp x) (γ : Γ B.p) :
    HasHodgeTateWeightMultiset (localGaloisSubgroup j (D.kF ⊔ (D.F ⊔ d6.M)) P) (pullbackToLocalGalois j d8.ψ) γ {-(d8.w ((γ : Ql B.p →+* Ql B.p).comp j))} := by
  have C := ctx B.p
  have e : ∀ x ∈ d2.E, j x = d3.j x := fun x hx => by
    rw [← hB.2.2.2.1]; exact hE x (by rw [hB.2.2.2.2]; exact hx)
  have h := ArtinGaloisProofs.InducedHodgeTateWeightStep.ht_pos d8 hj e
  exact (h.move (open_loc C _ hj (finiteDimensional_kF_sup_F_sup_M D d6))
    (fun g hg => mem_locR.2 ⟨(mem_locR.1 hg).1, gal_anti (kM_le_kF_sup hD) (mem_locR.1 hg).2⟩) (fun g _ => rfl)).2 γ

theorem first_part {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    IsRep (D.kF ⊔ (D.F ⊔ d6.M)) d8.ψ ∧
    (∀ g ∈ Gal (D.kF ⊔ (D.F ⊔ d6.M)), ‖(d8.ψ g).val 0 0 - 1‖ < 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (D.kF ⊔ (D.F ⊔ d6.M)), d8.ψ g = 1) ∧
    (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal (D.kF ⊔ (D.F ⊔ d6.M)), d8.ψ (c * g * c) = (d8.ψ g)⁻¹) := by
  have le := kM_le_kF_sup (d6 := d6) (d8 := d8) hD
  refine ⟨isRep_mono le d8.hψ.1, fun g hg => d8.hψ.2.1 g (gal_anti le hg), fun P hP hp g hg => ?_,
    fun c hc g hg => d8.hψ.2.2.2.1 c hc g (gal_anti le hg)⟩
  exact d8.hψ.2.2.1 P hP hp g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, gal_anti le (Subgroup.mem_inf.1 hg).2⟩)

end ArtinGaloisProofs.F0K_psi
