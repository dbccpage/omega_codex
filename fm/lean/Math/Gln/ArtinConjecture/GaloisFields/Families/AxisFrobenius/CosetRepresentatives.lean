import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.Statements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InertiaAtSmallPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FrobeniusPowerAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob qN)

def Act (Q : Ideal Zb) (g : AbsGaloisRat) (N : ℕ) : Prop := ∀ x : Zb, g • x - x ^ N ∈ Q

section act
variable {Q : Ideal Zb}

theorem pow_sub_mem {a b : Zb} (h : a - b ∈ Q) (N : ℕ) : a ^ N - b ^ N ∈ Q := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow a b N
  rw [hc]; exact Q.mul_mem_right _ h

theorem act_mem {g : AbsGaloisRat} {N : ℕ} (h : Act Q g N) (hN : 0 < N) {x : Zb} (hx : x ∈ Q) : g • x ∈ Q := by
  have := Q.add_mem (h x) (Q.pow_mem_of_mem hx N hN)
  simpa using this

theorem act_inv_mem [Q.IsPrime] {g : AbsGaloisRat} {N : ℕ} (h : Act Q g N) {y : Zb} (hy : y ∈ Q) : g⁻¹ • y ∈ Q := by
  have h1 := h (g⁻¹ • y)
  rw [smul_inv_smul] at h1
  have h2 : (g⁻¹ • y) ^ N ∈ Q := by
    have := Q.sub_mem hy h1
    simpa using this
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance N h2

theorem act_mul {g h : AbsGaloisRat} {N M : ℕ} (hg : Act Q g N) (hh : Act Q h M) : Act Q (g * h) (M * N) := by
  intro x
  have e1 := hg (h • x)
  have e2 := pow_sub_mem (hh x) N
  rw [mul_smul, pow_mul]
  have := Q.add_mem e1 e2
  simpa using this

theorem act_pow {g : AbsGaloisRat} {N : ℕ} (hg : Act Q g N) (n : ℕ) : Act Q (g ^ n) (N ^ n) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    rw [pow_succ, pow_succ']
    exact act_mul ih hg

theorem mem_inertia_of_act_one {g : AbsGaloisRat} (h : Act Q g 1) : g ∈ Ine Q := by
  intro x; simpa using h x

theorem act_one_of_mem_inertia {g : AbsGaloisRat} (h : g ∈ Ine Q) : Act Q g 1 := by
  intro x; simpa using h x

theorem inv_mul_mem_inertia_of_act [Q.IsPrime] {g h : AbsGaloisRat} {N : ℕ} (hg : Act Q g N) (hh : Act Q h N) : h⁻¹ * g ∈ Ine Q := by
  refine mem_inertia_of_act_one fun x => ?_
  have : g • x - h • x ∈ Q := by
    have := Q.sub_mem (hg x) (hh x); simpa using this
  have := act_inv_mem hh this
  rw [smul_sub, inv_smul_smul] at this
  simpa [mul_smul] using this

theorem act_conj {f h : AbsGaloisRat} {N : ℕ} (hf : Act Q f N) (hs : h • Q = Q) : Act Q (h * f * h⁻¹) N := by
  intro x
  have e := hf (h⁻¹ • x)
  have : h • (f • (h⁻¹ • x) - (h⁻¹ • x) ^ N) ∈ Q := by
    rw [← hs]; exact Ideal.smul_mem_pointwise_smul _ _ _ e
  rw [smul_sub, smul_pow', smul_inv_smul] at this
  simpa [mul_smul] using this

end act

section fz
variable {B : Base} {D : Datum B} (A : F0 D)

theorem omega_one₂ : A.ω 1 = 1 := by
  have := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  rcases A.ωpm 1 with e | e <;> rw [e] at this ⊢ <;> norm_num at this

theorem omega_mul_self₂ {g : AbsGaloisRat} : A.ω g * A.ω g = 1 := by
  rcases A.ωpm g with e | e <;> rw [e] <;> norm_num

theorem omega_inv₂ {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.ω g⁻¹ = A.ω g := by
  have := A.ωmul g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, omega_one₂] at this
  rcases A.ωpm g with e | e <;> rcases A.ωpm g⁻¹ with e' | e' <;> rw [e, e'] at this ⊢ <;> first | rfl | norm_num at this

theorem omega_pow₂ {g : AbsGaloisRat} (hg : g ∈ Gal D.F) (n : ℕ) : A.ω (g ^ n) = A.ω g ^ n := by
  induction n with
  | zero => simp [omega_one₂]
  | succ n ih => rw [pow_succ, A.ωmul _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem omega_conj₂ {t g : AbsGaloisRat} (ht : t ∈ Gal D.F) (hg : g ∈ Gal D.F) : A.ω (t⁻¹ * g * t) = A.ω g := by
  rw [A.ωmul _ (mul_mem (inv_mem ht) hg) _ ht, A.ωmul _ (inv_mem ht) _ hg, omega_inv₂ A ht]
  have := omega_mul_self₂ A (g := t)
  linear_combination A.ω g * this

theorem cc_inv {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.cc g⁻¹ = -((A.ω g : ZMod B.p) * A.cc g) := by
  have := A.cocyc g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, ArtinGaloisProofs.F8E_8b.cc_one, omega_inv₂ A hg] at this
  linear_combination -this

theorem cc_inv_mul {a b : AbsGaloisRat} (ha : a ∈ Gal D.F) (hb : b ∈ Gal D.F) :
    A.cc (a⁻¹ * b) = (A.ω a : ZMod B.p) * (A.cc b - A.cc a) := by
  rw [A.cocyc _ (inv_mem ha) _ hb, cc_inv A ha, omega_inv₂ A ha]
  have h := omega_mul_self₂ A (g := a)
  have h' : ((A.ω a : ZMod B.p)) * (A.ω a : ZMod B.p) = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod B.p)) h
  linear_combination (-(A.cc a)) * h' + A.cc a * h'

theorem gal_F_of_K {g : AbsGaloisRat} (h : g ∈ Gal D.K) : g ∈ Gal D.F :=
  ArtinGaloisProofs.F8E_8b.kF_F (ArtinGaloisProofs.F8E_8b.K_kF h)

theorem mem_gal_kF_of_mem_gal_sup {g : AbsGaloisRat} (h : g ∈ Gal (D.kF ⊔ A.M)) : g ∈ Gal D.kF := ((ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff A).1 h).1

theorem gal_F_of_L {g : AbsGaloisRat} (h : g ∈ Gal (D.kF ⊔ A.M)) : g ∈ Gal D.F := ArtinGaloisProofs.F8E_8b.kF_F (mem_gal_kF_of_mem_gal_sup A h)

theorem gal_M_of_L {g : AbsGaloisRat} (h : g ∈ Gal (D.kF ⊔ A.M)) : g ∈ Gal A.M :=
  (ArtinGaloisProofs.F8E_8b.gal_sup.1 h).2

theorem c0_mem_gal : A.c0 ∈ Gal A.Mt := CharactersWithLocalConditions.mem_Gal.2 fun x hx => A.real A.c0 A.hc0 x hx

theorem c0_F : A.c0 ∈ Gal D.F := ((A.hMt _).1 (c0_mem_gal A)).1
theorem c0_cc : A.cc A.c0 = 0 := ((A.hMt _).1 (c0_mem_gal A)).2.1
theorem omega_c0 : A.ω A.c0 = 1 := ((A.hMt _).1 (c0_mem_gal A)).2.2

theorem omega_eq_one_and_cc_eq_zero_of_mem_inertia₂ {P : Ideal Zb} (hP : P.IsMaximal) {g : AbsGaloisRat} (hi : g ∈ Ine P) (hg : g ∈ Gal D.F) :
    A.ω g = 1 ∧ A.cc g = 0 := by
  have h := A.unr P hP ⟨hi, hg⟩
  have h2 := (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_iff_cosetClass_omega A).1 (show g ∈ Gal A.TildeCompositumField from h)
  exact ⟨h2.2.2, h2.2.1⟩

theorem t_K (j : Fin B.p) : A.t j ∈ Gal D.K := A.cos.1 j

theorem t_inj {a b : Fin B.p} (h : (A.t a)⁻¹ * A.t b ∈ Gal (D.kF ⊔ A.M)) : a = b :=
  A.cos.2.1 a b (ArtinGaloisProofs.F8E_8b.gal_sup.2 ⟨mul_mem (inv_mem (t_K A a)) (t_K A b), gal_M_of_L A h⟩)

end fz
end ArtinGaloisProofs.FrobeniusPowerAction
