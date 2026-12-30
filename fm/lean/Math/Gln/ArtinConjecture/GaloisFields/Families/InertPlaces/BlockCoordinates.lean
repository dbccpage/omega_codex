import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.CycleStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.DihedralCosets
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.BlockDeterminant
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertHeckePolyShape
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
variable {B : Base} {D : Datum B} (A : F0 D)

theorem mem_entry_neg {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hω : A.ω g = -1) (a b : Fin B.p) :
    (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) ↔ A.cc g - A.cc (A.t b) = A.cc (A.t a) := by
  have ha := ArtinGaloisProofs.F8E_8a.kF_F (ArtinGaloisProofs.F8E_8a.t_kF A a)
  have hb := ArtinGaloisProofs.F8E_8a.kF_F (ArtinGaloisProofs.F8E_8a.t_kF A b)
  have hg' := ArtinGaloisProofs.F8E_8a.kF_F hg
  rw [ArtinGaloisProofs.F8E_8a.mem_L, mul_assoc, A.cocyc _ (inv_mem ha) _ (mul_mem hg' hb), A.cocyc _ hg' _ hb, hω,
    ArtinGaloisProofs.F8E_8a.cc_inv A ha, ArtinGaloisProofs.F8E_8a.ω_inv A ha]
  push_cast
  refine ⟨fun h => ?_, fun h => ⟨mul_mem (inv_mem (ArtinGaloisProofs.F8E_8a.t_kF A a)) (mul_mem hg (ArtinGaloisProofs.F8E_8a.t_kF A b)),
    by rw [← h]; ring⟩⟩
  have e : (A.ω (A.t a) : ZMod B.p) * ((A.cc g - A.cc (A.t b)) - A.cc (A.t a)) = 0 := by
    linear_combination h.2
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (ArtinGaloisProofs.F8E_8a.ω_unit A _))

theorem two_ne : (2 : ZMod B.p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod B.p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have := B.h7
  omega

theorem neg_le_sB_and_sB_le {b : ℕ} (u : Unit ⊕ (Fin 2 × Fin b)) : -(b : ℤ) ≤ sB u ∧ sB u ≤ b := by
  rcases u with ⟨⟩ | ⟨i, k⟩
  · simp [sB]
  · have := k.2
    fin_cases i <;> simp [sB] <;> omega

theorem int_eq_zero_of_cast_zmod_eq_zero (m : ℤ) (h1 : -(2 * B.b : ℤ) ≤ m) (h2 : m ≤ 2 * B.b) (h : (m : ZMod B.p) = 0) : m = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  refine Int.eq_zero_of_abs_lt_dvd h ?_
  rw [abs_lt]
  have := B.hp
  constructor <;> push_cast [this] <;> omega

theorem eq_of_sB_eq {b : ℕ} {u u' : Unit ⊕ (Fin 2 × Fin b)} (h : sB u = sB u') : u = u' := by
  rcases u with ⟨⟩ | ⟨i, k⟩ <;> rcases u' with ⟨⟩ | ⟨i', k'⟩
  · rfl
  · fin_cases i' <;> simp [sB] at h <;> omega
  · fin_cases i <;> simp [sB] at h <;> omega
  · fin_cases i <;> fin_cases i' <;> simp [sB, Fin.ext_iff] at h ⊢ <;> omega

def hh (g : AbsGaloisRat) : ZMod B.p := A.cc g * (2 : ZMod B.p)⁻¹

def phi (g : AbsGaloisRat) (u : Unit ⊕ (Fin 2 × Fin B.b)) : Fin B.p :=
  (ArtinGaloisProofs.F8E_8a.ix A).symm (hh A g + (sB u : ZMod B.p))

theorem cc_phi (g : AbsGaloisRat) (u : Unit ⊕ (Fin 2 × Fin B.b)) : A.cc (A.t (phi A g u)) = hh A g + (sB u : ZMod B.p) :=
  ArtinGaloisProofs.F8E_8a.cosetClass_rotation_symm A _

theorem phi_inj (g : AbsGaloisRat) : Function.Injective (phi A g) := by
  intro u u' e
  have e2 := congrArg (fun a => A.cc (A.t a)) e
  simp only [cc_phi, add_right_inj] at e2
  have e3 : ((sB u - sB u' : ℤ) : ZMod B.p) = 0 := by push_cast; rw [e2]; ring
  have := neg_le_sB_and_sB_le u
  have := neg_le_sB_and_sB_le u'
  exact eq_of_sB_eq (sub_eq_zero.1 (int_eq_zero_of_cast_zmod_eq_zero (sB u - sB u') (by omega) (by omega) e3))

theorem phi_bij (g : AbsGaloisRat) : Function.Bijective (phi A g) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨phi_inj A g, by simp [B.hp]; ring⟩

theorem mem_phi {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hω : A.ω g = -1) (u u' : Unit ⊕ (Fin 2 × Fin B.b)) :
    (A.t (phi A g u))⁻¹ * g * A.t (phi A g u') ∈ Gal (D.kF ⊔ A.M) ↔ sB u + sB u' = 0 := by
  rw [mem_entry_neg A hg hω, cc_phi, cc_phi]
  have h2 : A.cc g = 2 * hh A g := by
    simp only [hh]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ (two_ne (B := B)), mul_one]
  constructor
  · intro h
    have e3 : ((sB u + sB u' : ℤ) : ZMod B.p) = 0 := by push_cast; linear_combination h2 - h
    have := neg_le_sB_and_sB_le u
    have := neg_le_sB_and_sB_le u'
    exact int_eq_zero_of_cast_zmod_eq_zero _ (by omega) (by omega) e3
  · intro h
    have e3 : ((sB u + sB u' : ℤ) : ZMod B.p) = 0 := by rw [h]; simp
    push_cast at e3
    linear_combination h2 - e3

def blk {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hω : A.ω g = -1) : Blk A g where
  z := phi A g (Sum.inl ())
  x k := phi A g (Sum.inr (0, k))
  y k := phi A g (Sum.inr (1, k))
  hz := (mem_phi A hg hω _ _).2 (by simp [sB])
  hxy k := (mem_phi A hg hω _ _).2 (by simp [sB])
  hyx k := (mem_phi A hg hω _ _).2 (by simp [sB])

end ArtinGaloisProofs.InertHeckePolyShape
