import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ cc_inv cc_pos complexConjugation_mem_gal_plusField gal_open gal_sup)
noncomputable section
namespace ArtinGaloisProofs.DihedralCocycleKernel
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

def Coc (d2 : I2 d1) (c : AbsGaloisRat → ZMod p) : Prop :=
  ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, c (a * b) = c a + (d2.ω a : ZMod p) * c b

theorem omega_one : d2.ω 1 = 1 := by simp [I2.ω, quad]

theorem omega_sq (a : AbsGaloisRat) : ((d2.ω a : ℤ) : ZMod p) * (d2.ω a : ZMod p) = 1 := by
  unfold I2.ω quad; split_ifs <;> simp

theorem omega_fix {a : AbsGaloisRat} (h : a ∈ Gal (sqrtF (d2.l1 : ℚ))) : d2.ω a = 1 := by
  unfold I2.ω quad; rw [if_pos (mem_gal_sqrtField_iff₃.1 h)]

theorem dihedralCocycle_one {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) : c 1 = 0 := by
  have e := h 1 (Gal d2.kp).one_mem 1 (Gal d2.kp).one_mem
  rw [omega_one, mul_one] at e
  simpa using e

theorem dihedralCocycle_mul {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) {a b : AbsGaloisRat} (ha : a ∈ Gal d2.kp) (ha' : a ∈ Gal (sqrtF (d2.l1 : ℚ)))
    (hb : b ∈ Gal d2.kp) : c (a * b) = c a + c b := by
  rw [h a ha b hb, omega_fix ha']; simp

theorem dihedralCocycle_inv {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) {a : AbsGaloisRat} (ha : a ∈ Gal d2.kp) (ha' : a ∈ Gal (sqrtF (d2.l1 : ℚ))) :
    c a⁻¹ = - c a := by
  have e := dihedralCocycle_mul h ha ha' ((Gal d2.kp).inv_mem ha)
  rw [mul_inv_cancel, dihedralCocycle_one h] at e
  linear_combination -e

theorem dihedralCocycle_pow {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) {a : AbsGaloisRat} (ha : a ∈ Gal d2.kp) (ha' : a ∈ Gal (sqrtF (d2.l1 : ℚ)))
    (n : ℕ) : c (a ^ n) = n * c a := by
  induction n with
  | zero => simp [dihedralCocycle_one h]
  | succ n ih =>
    rw [pow_succ', dihedralCocycle_mul h ha ha' ((Gal d2.kp).pow_mem ha n), ih]; push_cast; ring

def Ker (d2 : I2 d1) (c : AbsGaloisRat → ZMod p) (h : Coc d2 c) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal d2.kp ∧ c g = 0}
  one_mem' := ⟨(Gal d2.kp).one_mem, dihedralCocycle_one h⟩
  mul_mem' := fun {a b} ha hb => ⟨(Gal d2.kp).mul_mem ha.1 hb.1, by rw [h a ha.1 b hb.1, ha.2, hb.2]; simp⟩
  inv_mem' := fun {a} ha => ⟨(Gal d2.kp).inv_mem ha.1, by
    have e := h a ha.1 a⁻¹ ((Gal d2.kp).inv_mem ha.1)
    rw [mul_inv_cancel, dihedralCocycle_one h, ha.2, zero_add] at e
    have e2 := congrArg (fun x => ((d2.ω a : ℤ) : ZMod p) * x) e
    simp only [mul_zero, ← mul_assoc, omega_sq, one_mul] at e2
    exact e2.symm⟩

theorem mem_ker {c : AbsGaloisRat → ZMod p} (h : Coc d2 c) {g : AbsGaloisRat} : g ∈ Ker d2 c h ↔ g ∈ Gal d2.kp ∧ c g = 0 := Iff.rfl

theorem ker_open {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hc : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a) :
    IsOpen (Ker d2 c h : Set AbsGaloisRat) := by
  obtain ⟨F1, fd, hF⟩ := hc
  refine Subgroup.isOpen_mono (H₁ := Gal d2.kp ⊓ Gal F1) (fun g hg => ⟨hg.1, ?_⟩) ?_
  · have e := hF 1 (Gal d2.kp).one_mem g hg
    rwa [one_mul, dihedralCocycle_one h] at e
  · rw [Subgroup.coe_inf]; exact (gal_open inferInstance).inter (gal_open fd)

def M0 (d2 : I2 d1) (c : AbsGaloisRat → ZMod p) (h : Coc d2 c) : Fld := IntermediateField.fixedField (Ker d2 c h)

theorem gal_M0 {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hc : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a) :
    Gal (M0 d2 c h) = Ker d2 c h := by
  unfold Gal M0
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨Ker d2 c h, Subgroup.isClosed_of_isOpen _ (ker_open h hc)⟩

theorem fd_M0 {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hc : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a) :
    FiniteDimensional ℚ (M0 d2 c h) := by
  rw [← InfiniteGalois.isOpen_iff_finite]
  have e := gal_M0 h hc
  unfold Gal at e
  rw [e]; exact ker_open h hc

end ArtinGaloisProofs.DihedralCocycleKernel
