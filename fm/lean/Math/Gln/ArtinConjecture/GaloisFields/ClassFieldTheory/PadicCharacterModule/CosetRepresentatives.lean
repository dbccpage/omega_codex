import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RestrictionSurjective

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.B3axis
open DworkFamily.St ArtinGalois.Data

variable {p : ℕ} [hp : Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}

theorem memGal {K : Fld} {g : AbsGaloisRat} : g ∈ Gal K ↔ ∀ x ∈ K, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff K g

theorem galSup (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B := IntermediateField.fixingSubgroup_sup

theorem galLe {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := IntermediateField.fixingSubgroup_antitone h

theorem c_one (d6 : I6 d5) : d6.c 1 = 0 := by
  have e := d6.cocyc 1 (one_mem _) 1 (one_mem _)
  have hω : d2.ω 1 = 1 := by simp [I2.ω, quad]
  rw [one_mul, hω] at e
  simpa using e

theorem c_inv_mul (d6 : I6 d5) {a b : AbsGaloisRat} (ha : a ∈ Gal d2.kp) (hb : b ∈ Gal d2.kp) :
    d6.c (a⁻¹ * b) = (d2.ω a⁻¹ : ZMod p) * (d6.c b - d6.c a) := by
  have e1 := d6.cocyc a⁻¹ (inv_mem ha) b hb
  have e2 := d6.cocyc a⁻¹ (inv_mem ha) a ha
  rw [inv_mul_cancel, c_one] at e2
  rw [e1]
  linear_combination -e2

theorem omega_ne (d2 : I2 d1) (g : AbsGaloisRat) : ((d2.ω g : ℤ) : ZMod p) ≠ 0 := by
  unfold I2.ω quad
  split_ifs <;> simp

theorem exists_t (d9 : I9 d8) (z : ZMod p) :
    ∃ g ∈ Gal (d2.k ⊔ d9.F), g ∈ Gal d2.kp ∧ d6.c g = z := by
  obtain ⟨σ4, hσ4, hc4, hω4⟩ := d6.onto z 1 (Or.inl rfl)
  obtain ⟨g, hgF, -, hk, -, hMt⟩ :=
    ArtinGalois.BNodes6.i9Onto_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) 1 1 (one_mem _) σ4 hσ4
  have hgk : g ∈ Gal d2.k := memGal.2 fun x hx => by rw [hk x hx]; rfl
  have hgp : g ∈ Gal d2.kp := galLe (ArtinGaloisProofs.B3setup.kPlus_le_F_deformation d9) hgF
  have hmt : σ4⁻¹ * g ∈ Gal d6.Mt := memGal.2 fun x hx => by
    rw [AlgEquiv.mul_apply, hMt x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  obtain ⟨-, hc0, -⟩ := (d6.hMt _).1 hmt
  rw [c_inv_mul d6 hσ4 hgp] at hc0
  have h0 := (mul_eq_zero.1 hc0).resolve_left (omega_ne d2 _)
  refine ⟨g, ?_, hgp, ?_⟩
  · rw [galSup]
    exact ⟨hgk, hgF⟩
  · rw [← hc4]
    exact sub_eq_zero.1 h0

theorem cosets (d9 : I9 d8) : ∃ tt : Fin p → AbsGaloisRat, Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  choose t ht using fun a : Fin p => exists_t (d6 := d6) d9 ((a : ℕ) : ZMod p)
  refine ⟨t, fun a => (ht a).1, fun a b hab => ?_, fun g hg => ?_⟩
  · have hM : (t a)⁻¹ * t b ∈ Gal d6.M := galLe le_sup_right hab
    obtain ⟨-, h0⟩ := (d6.hM _).1 hM
    rw [c_inv_mul d6 (ht a).2.1 (ht b).2.1, (ht a).2.2, (ht b).2.2] at h0
    have e := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (omega_ne d2 _))
    apply Fin.ext
    have e2 := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at e2
    exact e2.symm
  · have hgp : g ∈ Gal d2.kp := galLe ((ArtinGaloisProofs.B3setup.kPlus_le_F_deformation d9).trans le_sup_right) hg
    refine ⟨⟨(d6.c g).val, ZMod.val_lt _⟩, ?_⟩
    have hta := ht ⟨(d6.c g).val, ZMod.val_lt _⟩
    have h1 : (t ⟨(d6.c g).val, ZMod.val_lt _⟩)⁻¹ * g ∈ Gal (d2.k ⊔ d9.F) := mul_mem (inv_mem hta.1) hg
    have h2 : (t ⟨(d6.c g).val, ZMod.val_lt _⟩)⁻¹ * g ∈ Gal d2.kp := mul_mem (inv_mem hta.2.1) hgp
    have h3 : (t ⟨(d6.c g).val, ZMod.val_lt _⟩)⁻¹ * g ∈ Gal d6.M := by
      refine (d6.hM _).2 ⟨h2, ?_⟩
      rw [c_inv_mul d6 hta.2.1 hgp, hta.2.2]
      simp
    rw [galSup]
    exact Subgroup.mem_inf.2 ⟨h1, h3⟩

theorem fd_G (d9 : I9 d8) : FiniteDimensional ℚ (d2.k ⊔ d9.F ⊔ d6.M : Fld) := by
  have := ArtinGaloisProofs.B3setup.fd_k d2
  have := ArtinGaloisProofs.B3setup.fd_F d9
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.fd_M d6
  infer_instance

end ArtinGaloisProofs.B3axis
