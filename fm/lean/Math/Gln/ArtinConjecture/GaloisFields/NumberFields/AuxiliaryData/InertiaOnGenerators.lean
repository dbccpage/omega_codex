import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InertiaOnSquareRoots

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.InertPrimePairs

def ConjugateFixedField (g σ : AbsGaloisRat) : Fld where
  carrier := {x | g (σ x) = σ x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rw [ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' := fun r => by simp
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, map_inv₀] at *
    rw [hx]

theorem mem_fixedPreimage_iff {g σ : AbsGaloisRat} {x : Qb} : x ∈ ConjugateFixedField g σ ↔ g (σ x) = σ x := Iff.rfl

theorem sqrt_mem_sqrtField (c : ℚ) : ArtinGalois.Data.sq c ∈ ArtinGalois.Data.sqrtF c :=
  IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

theorem sqrtField_le_of_mem (c : ℚ) (F : Fld) (h : ArtinGalois.Data.sq c ∈ F) : ArtinGalois.Data.sqrtF c ≤ F :=
  IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h)

theorem sqrtField_le_fixedPreimage (g σ : AbsGaloisRat) (c : ℚ) (h : g (ArtinGalois.Data.sq c) = ArtinGalois.Data.sq c) :
    ArtinGalois.Data.sqrtF c ≤ ConjugateFixedField g σ := by
  apply sqrtField_le_of_mem
  rw [mem_fixedPreimage_iff]
  rcases g_sq σ c with e | e
  · rw [e, h]
  · rw [e, map_neg, h]

theorem k'_le {d1 : ArtinGalois.Data.I1} (d : ArtinGalois.Data.I2 d1) (F : Fld)
    (h1 : ArtinGalois.Data.sqrtF (-(d.q1 : ℚ)) ≤ F) (h2 : ArtinGalois.Data.sqrtF (-(d.q2 : ℚ)) ≤ F)
    (h3 : ArtinGalois.Data.sqrtF ((d.l1 : ℚ) * d.l2) ≤ F) (h4 : ArtinGalois.Data.sqrtF (d.l1 : ℚ) ≤ F) : d.k' ≤ F := by
  unfold ArtinGalois.Data.I2.k' ArtinGalois.Data.I2.k ArtinGalois.Data.I2.E
  exact sup_le (sup_le (sup_le h1 h2) h3) h4

theorem dvd_neg_sub_one_of_cast_eq_neg_one (n x : ℕ) (hx : (x : ZMod n) = -1) : (n : ℤ) ∣ -(x : ℤ) - 1 := by
  have : (((x : ℤ) + 1 : ℤ) : ZMod n) = 0 := by push_cast; rw [hx]; ring
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 this
  have e : -(x : ℤ) - 1 = -((x : ℤ) + 1) := by ring
  rw [e]; exact dvd_neg.2 h

theorem dvd_of_1 (n x : ℕ) (hx : (x : ZMod n) = 1) : (n : ℤ) ∣ (x : ℤ) - 1 := by
  have : (((x : ℤ) - 1 : ℤ) : ZMod n) = 0 := by push_cast; rw [hx]; ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 this

theorem dvd_mul_sub_one₂ (n : ℤ) (a b : ℤ) (ha : n ∣ a - 1) (hb : n ∣ b - 1) : n ∣ a * b - 1 := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact dvd_add (dvd_mul_of_dvd_left ha _) hb

theorem gen_split (g : AbsGaloisRat) (P : Ideal Zb) (hP : P.IsPrime) (hg : g • P = P) (c : ℚ) (a l n : ℤ)
    (hc : c = a) (hn : n ∣ a - 1) (hl4 : 4 * l ∣ n) (hlP : (l : Zb) ∈ P) :
    g (ArtinGalois.Data.sq c) = ArtinGalois.Data.sq c := by
  obtain ⟨m, hm⟩ := hl4.trans hn
  exact split_fix g P hP hg c (l * m) l (by rw [hc]; exact_mod_cast (by linear_combination hm : a = 4 * (l * m) + 1)) hlP
    (dvd_mul_right l m)

theorem gen_inert (g : AbsGaloisRat) (P : Ideal Zb) (hg : g ∈ P.inertia AbsGaloisRat) (c : ℚ) (a : ℤ) (hc : c = a)
    (h4 : (4 : ℤ) ∣ a - 1) (hnot : (a : Zb) ∉ P) : g (ArtinGalois.Data.sq c) = ArtinGalois.Data.sq c := by
  by_contra h
  obtain ⟨m, hm⟩ := h4
  exact hnot (inert_mem g P hg c m a (by rw [hc]; exact_mod_cast (by linarith : a = 4 * m + 1))
    (by linarith) h)

theorem gen_pair (g : AbsGaloisRat) (P : Ideal Zb) (hP : P ≠ ⊤) (hg : g ∈ P.inertia AbsGaloisRat) (ca cb cab : ℚ)
    (a b : ℤ) (hca : ca = a) (hcb : cb = b) (hab : cab = ca * cb) (ha : (4 : ℤ) ∣ a - 1)
    (hb : (4 : ℤ) ∣ b - 1) (hcop : IsCoprime a b) (ht : g (ArtinGalois.Data.sq cab) = ArtinGalois.Data.sq cab) :
    g (ArtinGalois.Data.sq ca) = ArtinGalois.Data.sq ca := by
  obtain ⟨ma, hma⟩ := ha
  obtain ⟨mb, hmb⟩ := hb
  exact pair_fix g P hP hg ca cb cab a b ma mb
    (by rw [hca]; exact_mod_cast (by linarith : a = 4 * ma + 1)) (by linarith)
    (by rw [hcb]; exact_mod_cast (by linarith : b = 4 * mb + 1)) (by linarith) hab hcop ht

end ArtinGaloisProofs.InertPrimePairs
