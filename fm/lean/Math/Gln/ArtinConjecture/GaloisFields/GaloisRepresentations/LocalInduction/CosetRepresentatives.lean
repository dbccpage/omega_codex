import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam

theorem gal_anti {k1 k2 : Fld} (h : k1 ≤ k2) : Gal k2 ≤ Gal k1 :=
  IntermediateField.fixingSubgroup_antitone h

theorem mem_gal_sup {k1 k2 : Fld} {g : AbsGaloisRat} : g ∈ Gal (k1 ⊔ k2) ↔ g ∈ Gal k1 ∧ g ∈ Gal k2 := by
  show g ∈ (k1 ⊔ k2).fixingSubgroup ↔ g ∈ k1.fixingSubgroup ∧ g ∈ k2.fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]; exact Iff.rfl

variable {B : Base} {D : Datum B} (A : F0 D)

theorem kF_le_K : D.kF ≤ D.K := sup_le D.hEK D.hFK
theorem F_le_kF : D.F ≤ D.kF := le_sup_right

theorem ω_unit (g : AbsGaloisRat) : ((A.ω g : ℤ) : ZMod B.p) ≠ 0 := by
  have h2 : (2 : ℕ) < B.p := by have := B.h7; omega
  rcases A.ωpm g with h | h <;> rw [h]
  · simp
  · intro h0
    have : ((1 : ℤ) : ZMod B.p) = 0 := by rw [← neg_eq_zero]; exact_mod_cast h0
    simp at this

theorem cc_one : A.cc 1 = 0 := by
  have h := A.cocyc 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [mul_one] at h
  have h' : ((A.ω 1 : ℤ) : ZMod B.p) * A.cc 1 = 0 := by
    have := congrArg (· - A.cc 1) h; simpa using this.symm
  exact (mul_eq_zero.1 h').resolve_left (ω_unit A 1)

theorem cc_inv_mul {x y : AbsGaloisRat} (hx : x ∈ Gal D.F) (hy : y ∈ Gal D.F) :
    A.cc (x⁻¹ * y) = ((A.ω x⁻¹ : ℤ) : ZMod B.p) * (A.cc y - A.cc x) := by
  have hxi : x⁻¹ ∈ Gal D.F := inv_mem hx
  have h1 := A.cocyc x⁻¹ hxi y hy
  have h2 := A.cocyc x⁻¹ hxi x hx
  rw [inv_mul_cancel, cc_one] at h2
  rw [h1, mul_sub]
  linear_combination -h2

theorem t_mem_gal_kF (a : Fin B.p) : A.t a ∈ Gal D.kF := gal_anti (kF_le_K (D := D)) (A.cos.1 a)
theorem t_mem_F (a : Fin B.p) : A.t a ∈ Gal D.F := gal_anti (F_le_kF (D := D)) (t_mem_gal_kF A a)

theorem mem_M {g : AbsGaloisRat} : g ∈ Gal A.M ↔ g ∈ Gal D.F ∧ A.cc g = 0 := A.hM g

theorem cc_t_inj : Function.Injective fun a => A.cc (A.t a) := by
  intro a b hab
  by_contra hne
  apply hne
  apply A.cos.2.1
  rw [mem_gal_sup]
  refine ⟨mul_mem (inv_mem (A.cos.1 a)) (A.cos.1 b), (mem_M A).2 ⟨mul_mem (inv_mem (t_mem_F A a)) (t_mem_F A b), ?_⟩⟩
  rw [cc_inv_mul A (t_mem_F A a) (t_mem_F A b)]
  simp only at hab
  rw [hab, sub_self, mul_zero]

theorem cc_t_bij : Function.Bijective fun a => A.cc (A.t a) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨cc_t_inj A, ?_⟩
  simp [ZMod.card]

theorem cosets_kF : ArtinGalois.Data.Cosets D.kF (D.kF ⊔ A.M) A.t := by
  refine ⟨t_mem_gal_kF A, fun a b h => ?_, fun g hg => ?_⟩
  · rw [mem_gal_sup] at h
    apply A.cos.2.1
    rw [mem_gal_sup]
    exact ⟨mul_mem (inv_mem (A.cos.1 a)) (A.cos.1 b), h.2⟩
  · obtain ⟨a, ha⟩ := (cc_t_bij A).2 (A.cc g)
    refine ⟨a, (mem_gal_sup).2 ⟨mul_mem (inv_mem (t_mem_gal_kF A a)) hg, (mem_M A).2
      ⟨mul_mem (inv_mem (t_mem_F A a)) (gal_anti (F_le_kF (D := D)) hg), ?_⟩⟩⟩
    rw [cc_inv_mul A (t_mem_F A a) (gal_anti (F_le_kF (D := D)) hg)]
    simp only at ha
    rw [ha, sub_self, mul_zero]

end ArtinGaloisProofs.LocalInductionOfCharacter
