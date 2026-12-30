import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.Prisms
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
noncomputable section
namespace ArtinAllFields.Kron.EulerLocalisation
open Equiv
variable {N V B : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup B]

theorem ω_expand {n : ℕ} (t : Fin (n + 1) → N) (v : V) (c : List V → B) :
    ω v (.ofFn t) c = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 • ω (t i +ᵥ v) (.ofFn fun j => t (i.succAbove j)) (cone v c) := by
  induction n generalizing v c with
  | zero => simp [ω_cons, ω_nil, ι_apply, ArtinSoluble.Z.K.prism, cone_apply]
  | succ n ih =>
    rw [List.ofFn_succ, ω_cons, ih, Fin.sum_univ_succ (n := n + 1), ih, Fin.val_zero, pow_zero, one_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cone_ι, map_sub, ω_T', vadd_comm (t 0), List.ofFn_succ, ω_cons]
    simp [pow_succ, sub_eq_add_neg]

def walk {n : ℕ} (t : Fin n → N) (v : V) : List V := .ofFn fun i : Fin (n + 1) => (∑ j : Fin n, if j.1 < i.1 then t j else 0) +ᵥ v

theorem walk_succ {n : ℕ} (t : Fin (n + 1) → N) (v : V) : walk t v = v :: walk (fun j => t j.succ) (t 0 +ᵥ v) := by
  rw [walk, List.ofFn_succ, walk]
  congr 1
  · simp
  · congr 1; ext i
    rw [Fin.sum_univ_succ, vadd_vadd, add_comm]; simp

theorem ω_eq_sum {n : ℕ} (t : Fin n → N) (v : V) (c : List V → B) :
    ω v (.ofFn t) c = ∑ π : Perm (Fin n), (π.sign : ℤ) • c (walk (fun j => t (π j)) v) := by
  induction n generalizing v c with
  | zero => simp [ω_nil, walk]
  | succ n ih =>
    let f : Fin (n + 1) × Perm (Fin n) → Perm (Fin (n + 1)) := fun x => x.1.cycleRange⁻¹ * Perm.decomposeFin.symm (0, x.2)
    have f0 : ∀ x, f x 0 = x.1 := fun x => by simp [f]
    have f1 : ∀ x (j : Fin n), f x j.succ = x.1.succAbove (x.2 j) := fun x j => by simp [f]
    have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨fun x y h => by
      have e : x.1 = y.1 := by rw [← f0, h, f0]
      exact Prod.ext e (by simpa [f, e] using h), Fintype.card_congr Perm.decomposeFin.symm⟩
    rw [ω_expand, ← bij.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [walk_succ, f0, f1, cone_apply, smul_smul]
    congr 1
    simp [f]

theorem kuhn_eq {n : ℕ} (t : Fin n → N) (v : V) (c : List V → B) : kuhn c (fun S => (∑ i ∈ S, t i) +ᵥ v) = ω v (.ofFn t) c := by
  rw [ω_eq_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold walk
  congr 3; ext i
  dsimp only
  rw [Finset.sum_filter, ← Equiv.sum_comp π]; simp
end ArtinAllFields.Kron.EulerLocalisation
