import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem gal_K_le_gal_F₃ : Gal D.K ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone D.hFK
theorem gal_K_le_gal_kF : Gal D.K ≤ Gal D.kF :=
  IntermediateField.fixingSubgroup_antitone (sup_le D.hEK D.hFK)

theorem omega_one₄ : A.ω 1 = 1 := by
  have h := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  rcases A.ωpm 1 with h1 | h1 <;> simp_all

theorem cc_one : A.cc 1 = 0 := by
  have h := A.cocyc 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, omega_one₄] at h
  simpa using h

theorem omega_mul_self_eq_one (g : AbsGaloisRat) : ((A.ω g : ℤ) : ZMod B.p) * ((A.ω g : ℤ) : ZMod B.p) = 1 := by
  rcases A.ωpm g with h | h <;> rw [h] <;> simp

theorem omega_inv₄ {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.ω g⁻¹ = A.ω g := by
  have h := A.ωmul g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, omega_one₄] at h
  rcases A.ωpm g with h1 | h1 <;> rcases A.ωpm g⁻¹ with h2 | h2 <;> simp_all

theorem cc_inv {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.cc g⁻¹ = -((A.ω g : ℤ) : ZMod B.p) * A.cc g := by
  have h := A.cocyc g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, cc_one, omega_inv₄ A hg] at h
  linear_combination -h

theorem cc_conj {x g y : AbsGaloisRat} (hx : x ∈ Gal D.F) (hg : g ∈ Gal D.F) (hy : y ∈ Gal D.F) :
    A.cc (x⁻¹ * g * y) = ((A.ω x : ℤ) : ZMod B.p) * (A.cc g + ((A.ω g : ℤ) : ZMod B.p) * A.cc y - A.cc x) := by
  rw [A.cocyc _ (mul_mem (inv_mem hx) hg) _ hy, A.cocyc _ (inv_mem hx) _ hg, cc_inv A hx,
    A.ωmul _ (inv_mem hx) _ hg, omega_inv₄ A hx]
  push_cast; ring

theorem mem_gal_kF_sup_iff_cocycle_eq_zero {y : AbsGaloisRat} (hy : y ∈ Gal D.K) : y ∈ Gal (D.kF ⊔ A.M) ↔ A.cc y = 0 := by
  rw [show Gal (D.kF ⊔ A.M) = Gal D.kF ⊓ Gal A.M from IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf,
    A.hM]
  exact ⟨fun h => h.2.2, fun h => ⟨gal_K_le_gal_kF hy, gal_K_le_gal_F₃ hy, h⟩⟩

theorem mem_gal_K_sup_iff_cocycle_eq_zero {y : AbsGaloisRat} (hy : y ∈ Gal D.K) : y ∈ Gal (D.K ⊔ A.M) ↔ A.cc y = 0 := by
  rw [show Gal (D.K ⊔ A.M) = Gal D.K ⊓ Gal A.M from IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf,
    A.hM]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, gal_K_le_gal_F₃ hy, h⟩⟩

theorem inv_mul_mul_mem_gal_sup_iff {x g y : AbsGaloisRat} (hx : x ∈ Gal D.K) (hg : g ∈ Gal D.K) (hy : y ∈ Gal D.K) :
    x⁻¹ * g * y ∈ Gal (D.kF ⊔ A.M) ↔ A.cc x = A.cc g + ((A.ω g : ℤ) : ZMod B.p) * A.cc y := by
  rw [mem_gal_kF_sup_iff_cocycle_eq_zero A (mul_mem (mul_mem (inv_mem hx) hg) hy),
    cc_conj A (gal_K_le_gal_F₃ hx) (gal_K_le_gal_F₃ hg) (gal_K_le_gal_F₃ hy)]
  constructor
  · intro h
    have hu := omega_mul_self_eq_one A x
    have := congrArg (fun z => ((A.ω x : ℤ) : ZMod B.p) * z) h
    simp only [mul_zero, ← mul_assoc, hu, one_mul] at this
    exact (sub_eq_zero.1 this).symm
  · intro h; rw [← h]; ring

def cidx (x : Fin B.p) : ZMod B.p := A.cc (A.t x)

theorem cosetIndex_injective : Function.Injective (cidx A) := by
  intro a b h
  apply A.cos.2.1
  rw [mem_gal_K_sup_iff_cocycle_eq_zero A (mul_mem (inv_mem (A.cos.1 a)) (A.cos.1 b)),
    show (A.t a)⁻¹ * A.t b = (A.t a)⁻¹ * 1 * A.t b by group,
    cc_conj A (gal_K_le_gal_F₃ (A.cos.1 a)) (one_mem _) (gal_K_le_gal_F₃ (A.cos.1 b)), cc_one, omega_one₄]
  simp only [cidx] at h
  rw [h]; ring

theorem cosetIndex_bijective : Function.Bijective (cidx A) := by
  have : NeZero B.p := ⟨B.fp.out.ne_zero⟩
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨cosetIndex_injective A, by simp⟩

def sig : ZMod B.p ≃ Fin B.p := (Equiv.ofBijective _ (cosetIndex_bijective A)).symm

def tj (j : ZMod B.p) : AbsGaloisRat := A.t (sig A j)

theorem cosetRepresentative_mem_gal (j : ZMod B.p) : tj A j ∈ Gal D.K := A.cos.1 _
theorem cocycle_cosetRepresentative (j : ZMod B.p) : A.cc (tj A j) = j :=
  (Equiv.ofBijective _ (cosetIndex_bijective A)).apply_symm_apply j

def affineIndexAction (g : AbsGaloisRat) (b : ZMod B.p) : ZMod B.p := A.cc g + ((A.ω g : ℤ) : ZMod B.p) * b

def kq (g : AbsGaloisRat) (b : ZMod B.p) : AbsGaloisRat := (tj A (affineIndexAction A g b))⁻¹ * g * tj A b

theorem kq_mem_gal_sup {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (b : ZMod B.p) : kq A g b ∈ Gal (D.kF ⊔ A.M) := by
  rw [kq, inv_mul_mul_mem_gal_sup_iff A (cosetRepresentative_mem_gal A _) hg (cosetRepresentative_mem_gal A _), cocycle_cosetRepresentative, cocycle_cosetRepresentative]; rfl

theorem kq_mem_gal_K {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (b : ZMod B.p) : kq A g b ∈ Gal D.K :=
  mul_mem (mul_mem (inv_mem (cosetRepresentative_mem_gal A _)) hg) (cosetRepresentative_mem_gal A _)

theorem affineIndexAction_mul {g h : AbsGaloisRat} (hg : g ∈ Gal D.F) (hh : h ∈ Gal D.F) (b : ZMod B.p) :
    affineIndexAction A (g * h) b = affineIndexAction A g (affineIndexAction A h b) := by
  simp only [affineIndexAction, A.cocyc g hg h hh, A.ωmul g hg h hh]; push_cast; ring

theorem affineIndexAction_one (b : ZMod B.p) : affineIndexAction A 1 b = b := by simp [affineIndexAction, cc_one, omega_one₄]

theorem kq_mul_cocycle {g h : AbsGaloisRat} (hg : g ∈ Gal D.F) (hh : h ∈ Gal D.F) (b : ZMod B.p) :
    kq A (g * h) b = kq A g (affineIndexAction A h b) * kq A h b := by
  simp only [kq, affineIndexAction_mul A hg hh]; group

theorem cosetCocycle_one₃ (b : ZMod B.p) : kq A 1 b = 1 := by simp [kq, affineIndexAction_one]

theorem mem_gal_sup_iff_eq_affineIndexAction {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (a b : ZMod B.p) :
    (A.t (sig A a))⁻¹ * g * A.t (sig A b) ∈ Gal (D.kF ⊔ A.M) ↔ a = affineIndexAction A g b := by
  have := inv_mul_mul_mem_gal_sup_iff A (cosetRepresentative_mem_gal A a) hg (cosetRepresentative_mem_gal A b)
  rw [tj, tj] at this
  rw [this, ← tj, ← tj, cocycle_cosetRepresentative, cocycle_cosetRepresentative]; rfl

end ArtinGaloisProofs.rk_ax
