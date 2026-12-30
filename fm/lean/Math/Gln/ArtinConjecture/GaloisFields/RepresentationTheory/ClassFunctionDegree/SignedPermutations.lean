import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.SymplecticIndices
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionDegree
open ArtinGalois.AW ArtinGalois.BalanceStatements

def sx {n : ℕ} (f : Fin n → Bool) : Option (Bool × Fin n) → ℂ
  | some (true, i) => if f i then -1 else 1
  | _ => 1

def tau {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → Bool) : Equiv.Perm (Bool × Fin n) where
  toFun p := (xor p.1 (f p.2), π p.2)
  invFun p := (xor p.1 (f (π.symm p.2)), π.symm p.2)
  left_inv p := by rcases p with ⟨b, i⟩; simp
  right_inv p := by rcases p with ⟨b, i⟩; simp

theorem sign_J {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → Bool) (u v : Option (Bool × Fin n)) :
    sx f u * ReindexedSymplecticForm u v * sx f v = ReindexedSymplecticForm (u.map (tau π f)) (v.map (tau π f)) := by
  rcases u with _ | ⟨b1, i⟩ <;> rcases v with _ | ⟨b2, j⟩ <;>
    simp only [Option.map_none, Option.map_some, tau, Equiv.coe_fn_mk] <;>
    (try cases b1) <;> (try cases b2) <;> (try by_cases hij : i = j) <;> (try subst hij) <;>
    (try cases hi : f i) <;> (try cases hj : f j) <;> simp_all [sx, ReindexedSymplecticForm]

theorem some_ne (n : ℕ) (p : Bool × Fin n) : enc n (some p) ≠ 0 := by
  rcases p with ⟨_ | _, i⟩ <;> simp [enc, Fin.ext_iff] <;> omega

def xs (n : ℕ) (g : grp n False) (i : Fin n) : ℂ :=
  g.val.val (enc n (some (false, i))) (enc n (some (false, i)))

def DiagonalExponents₃ {n : ℕ} : Option (Bool × Fin n) → Fin n → ℤ
  | none => 0
  | some (false, i) => Pi.single i 1
  | some (true, i) => Pi.single i (-1)

theorem deg_Ex {n : ℕ} (u : Option (Bool × Fin n)) : deg (DiagonalExponents₃ u) ≤ 1 := by
  rcases u with _ | ⟨_ | _, i⟩
  · simp [DiagonalExponents₃, deg]
  · show deg (Pi.single i (1 : ℤ)) ≤ 1
    rw [deg_single]; simp
  · show deg (Pi.single i (-1 : ℤ)) ≤ 1
    rw [deg_single]; simp

theorem diag_enc_eq_laurentMonomial (n : ℕ) (g : grp n False) (hg : g.val.val.IsDiag) (u : Option (Bool × Fin n)) :
    g.val.val (enc n u) (enc n u) = monR (xs n g) (DiagonalExponents₃ u) := by
  rcases u with _ | ⟨_ | _, i⟩
  · show g.val.val 0 0 = monR (xs n g) 0
    rw [symplectic_apply_zero_zero n g hg]; simp [monR]
  · show _ = monR (xs n g) (Pi.single i 1)
    rw [laurentMonomial_single, zpow_one]; rfl
  · show _ = monR (xs n g) (Pi.single i (-1))
    rw [laurentMonomial_single, zpow_neg_one]
    exact eq_inv_of_mul_eq_one_right (symplectic_diag_pair_mul n g hg i)

theorem laurentMonomial_neg {ι : Type} [Fintype ι] (y : ι → ℂ) (e : ι → ℤ) : monR y (-e) = (monR y e)⁻¹ := by
  unfold monR
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_neg]

theorem deg_neg {ι : Type} [Fintype ι] (e : ι → ℤ) : deg (-e) = deg e := by simp [deg]

theorem psum_one_neg_one {ι : Type} [Fintype ι] (y : ι → ℂ) (m : ℤ) :
    psum {1, -1} y m = ∑ i, (y i ^ m + y i ^ (-m)) := by
  unfold psum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_coe_sort ({1, -1} : Finset ℤˣ) (fun s : ℤˣ => y i ^ ((s : ℤ) * m)),
    Finset.sum_pair (by decide)]
  simp

end ArtinGaloisProofs.ClassFunctionDegree
