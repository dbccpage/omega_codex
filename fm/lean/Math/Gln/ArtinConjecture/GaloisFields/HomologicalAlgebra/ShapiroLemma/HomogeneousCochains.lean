import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.PrismIdentity
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Coinduced
set_option autoImplicit false
noncomputable section
open CategoryTheory groupCohomology
namespace ArtinGaloisProofs.ShapiroLemma

section conv
variable {k H V : Type} [CommRing k] [Group H] [AddCommGroup V] [Module k V] (ρ : Representation k H V)

def diff {n : ℕ} (z : Fin (n + 1) → H) : Fin n → H := fun i => (z i.castSucc)⁻¹ * z i.succ

def toH {n : ℕ} (c : (Fin n → H) → V) (z : Fin (n + 1) → H) : V := ρ (z 0) (c (diff z))

lemma diff_mul_partialProd {n : ℕ} (t : H) (g : Fin n → H) : diff (fun k => t * Fin.partialProd g k) = g := by
  funext i
  simp only [diff, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact Fin.partialProd_right_inv g i

lemma eq_mul_partialProd_diff {n : ℕ} (z : Fin (n + 1) → H) : z = fun k => z 0 * Fin.partialProd (diff z) k := by
  have h := Fin.partialProd_left_inv z
  funext k
  exact (congrFun h k).symm

lemma toHomogeneous_mul_partialProd {n : ℕ} (c : (Fin n → H) → V) (t : H) (g : Fin n → H) :
    toH ρ c (fun k => t * Fin.partialProd g k) = ρ t (c g) := by
  simp only [toH, diff_mul_partialProd, Fin.partialProd_zero, mul_one]

lemma zsmul_eq (m : ℕ) (v : V) : ((-1 : ℤ) ^ m) • v = ((-1 : k) ^ m) • v := by
  rw [← Int.cast_smul_eq_zsmul k]
  push_cast
  rfl

lemma toHomogeneous_d {n : ℕ} (c : (Fin n → H) → V) (z : Fin (n + 2) → H) :
    toH ρ ((inhomogeneousCochains.d (Rep.of ρ) n).hom c) z = dH (toH ρ c) z := by
  rw [eq_mul_partialProd_diff z]
  generalize z 0 = t
  generalize diff z = g
  rw [toHomogeneous_mul_partialProd]
  unfold dH
  rw [Fin.sum_univ_succ]
  have h0 : (fun k => t * Fin.partialProd g k) ∘ Fin.succAbove 0 =
      fun k => (t * g 0) * Fin.partialProd (Fin.tail g) k := by
    funext k; simp [Fin.partialProd_succ', mul_assoc]
  have h1 : ∀ j : Fin (n + 1), (fun k => t * Fin.partialProd g k) ∘ j.succ.succAbove =
      fun k => t * Fin.partialProd (Fin.contractNth j (· * ·) g) k := by
    intro j; funext k; simp [Fin.partialProd_contractNth]
  simp only [h0, h1, toHomogeneous_mul_partialProd, inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul, Fin.val_zero,
    pow_zero, one_smul, Fin.val_succ, map_mul, Module.End.mul_apply, zsmul_eq (k := k)]
  rfl

lemma diff_mul {n : ℕ} (w : H) (z : Fin (n + 1) → H) : diff (fun k => w * z k) = diff z := by
  funext i; simp [diff, mul_assoc]

lemma toHomogeneous_mul {n : ℕ} (c : (Fin n → H) → V) (w : H) (z : Fin (n + 1) → H) :
    toH ρ c (fun k => w * z k) = ρ w (toH ρ c z) := by
  simp only [toH, diff_mul, map_mul, Module.End.mul_apply]

lemma toHomogeneous_add {n : ℕ} (c c' : (Fin n → H) → V) (z : Fin (n + 1) → H) :
    toH ρ (c + c') z = toH ρ c z + toH ρ c' z := by
  simp [toH]

lemma toHomogeneous_smul {n : ℕ} (r : k) (c : (Fin n → H) → V) (z : Fin (n + 1) → H) :
    toH ρ (r • c) z = r • toH ρ c z := by
  simp [toH]

lemma toHomogeneous_partialProd {n : ℕ} (c : (Fin n → H) → V) (g : Fin n → H) :
    toH ρ c (Fin.partialProd g) = c g := by
  have := toHomogeneous_mul_partialProd ρ c 1 g
  simp only [one_mul, map_one, Module.End.one_apply] at this
  exact this

end conv

end ArtinGaloisProofs.ShapiroLemma
