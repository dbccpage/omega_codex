import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.ReductionCoordinates
set_option autoImplicit false
open IsLocalRing ArtinSoluble
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly

section grp
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Jd : Set (Fin m))

def qHom : PadicIntPower p m →ₜ* Multiplicative ({i // i ∉ Jd} → ℤ_[p]) where
  toFun y := Multiplicative.ofAdd fun i => Multiplicative.toAdd y i.1
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun i => (continuous_apply i.1).comp continuous_toAdd)

open Classical in
def extHom : Multiplicative ({i // i ∉ Jd} → ℤ_[p]) →ₜ* PadicIntPower p m where
  toFun z := Multiplicative.ofAdd fun i => if h : i ∈ Jd then 0 else Multiplicative.toAdd z ⟨i, h⟩
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1; funext i; split_ifs <;> rfl
  map_mul' z w := by
    apply Multiplicative.toAdd.injective
    funext i
    show (if h : i ∈ Jd then 0 else Multiplicative.toAdd (z * w) ⟨i, h⟩) =
      (if h : i ∈ Jd then 0 else Multiplicative.toAdd z ⟨i, h⟩) +
        (if h : i ∈ Jd then 0 else Multiplicative.toAdd w ⟨i, h⟩)
    split_ifs
    · simp
    · rfl
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun i => by
    by_cases h : i ∈ Jd
    · simp only [h, dif_pos]; exact continuous_const
    · simp only [h, dif_neg, not_false_eq_true]; exact (continuous_apply _).comp continuous_toAdd)

theorem toAdd_extHom (z : Multiplicative ({i // i ∉ Jd} → ℤ_[p])) (i : Fin m) (h : i ∉ Jd) :
    Multiplicative.toAdd (extHom Jd z) i = Multiplicative.toAdd z ⟨i, h⟩ := by
  classical
  show (if h : i ∈ Jd then 0 else Multiplicative.toAdd z ⟨i, h⟩) = _
  rw [dif_neg h]

theorem toAdd_extHom' (z : Multiplicative ({i // i ∉ Jd} → ℤ_[p])) (i : Fin m) (h : i ∈ Jd) :
    Multiplicative.toAdd (extHom Jd z) i = 0 := by
  classical
  show (if h : i ∈ Jd then 0 else Multiplicative.toAdd z ⟨i, h⟩) = _
  rw [dif_pos h]

theorem qHom_extHom (z : Multiplicative ({i // i ∉ Jd} → ℤ_[p])) : qHom Jd (extHom Jd z) = z := by
  show Multiplicative.ofAdd (fun i : {i // i ∉ Jd} => Multiplicative.toAdd (extHom Jd z) i.1) = z
  have : (fun i : {i // i ∉ Jd} => Multiplicative.toAdd (extHom Jd z) i.1) = Multiplicative.toAdd z :=
    funext fun i => toAdd_extHom Jd z i.1 i.2
  rw [this]; rfl

open Classical in
theorem extHom_qHom_basis (i : Fin m) :
    extHom Jd (qHom Jd (Multiplicative.ofAdd (Pi.single i 1) : PadicIntPower p m)) =
      if i ∈ Jd then 1 else Multiplicative.ofAdd (Pi.single i 1) := by
  apply Multiplicative.toAdd.injective
  funext l
  by_cases hl : l ∈ Jd
  · rw [toAdd_extHom' Jd _ l hl]
    split_ifs with hi
    · rfl
    · show (0 : ℤ_[p]) = Pi.single (M := fun _ => ℤ_[p]) i 1 l
      rw [Pi.single_eq_of_ne]; rintro rfl; exact hi hl
  · rw [toAdd_extHom Jd _ l hl]
    split_ifs with hi
    · show Pi.single (M := fun _ => ℤ_[p]) i 1 l = 0
      rw [Pi.single_eq_of_ne]; rintro rfl; exact hl hi
    · rfl

end grp

end ArtinGaloisProofs.rk_l2
