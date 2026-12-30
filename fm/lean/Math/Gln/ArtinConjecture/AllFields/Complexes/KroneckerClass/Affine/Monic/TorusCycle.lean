import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
namespace ArtinAllFields.Kron.MonicAffineCocycles
open ArtinSoluble.Z.K (cob cob_ofFn)
open Equiv
variable {G G' M R V V' : Type} [AddCommMonoid G] [AddCommMonoid G'] [AddCommGroup M] [CommRing R] {n : ℕ}

def tor (c : List G → M) (t : Fin n → G) : M := kuhn c fun T => ∑ i ∈ T, t i

theorem kuhn_map (c : List V' → M) (f : V → V') (v : Finset (Fin n) → V) :
    kuhn (fun s => c (s.map f)) v = kuhn c fun T => f (v T) := by
  simp only [kuhn, List.map_ofFn, Function.comp_def]

theorem kuhn_mul (a : R) (c : List V → R) (v : Finset (Fin n) → V) : kuhn (fun s => a * c s) v = a * kuhn c v := by
  simp only [kuhn, Finset.mul_sum, mul_smul_comm]

theorem kuhn_zero (c : List V → M) (v : Finset (Fin 0) → V) : kuhn c v = c [v ∅] := by simp [kuhn]

theorem kuhn_one (c : List V → M) (v : Finset (Fin 1) → V) : kuhn c v = c [v ∅, v {0}] := by simp [kuhn]

theorem tor_map (c : List G' → M) (f : G →+ G') (t : Fin n → G) : tor c (f ∘ t) = tor (fun s => c (s.map f)) t := by
  simp only [tor, kuhn_map, map_sum, Function.comp]

theorem tor_add (c c' : List G → M) (t : Fin n → G) : tor (fun s => c s + c' s) t = tor c t + tor c' t := by
  simp only [tor, kuhn, smul_add, Finset.sum_add_distrib]

theorem tor_mul (a : R) (c : List G → R) (t : Fin n → G) : tor (fun s => a * c s) t = a * tor c t := kuhn_mul ..

def psum (t : Fin n → G) (i : ℕ) : G := ∑ j, if j.1 < i then t j else 0

def path (t : Fin n → G) : List G := .ofFn fun i : Fin (n + 1) => psum t i

theorem psum_zero (t : Fin n → G) : psum t 0 = 0 := by simp [psum]

theorem psum_succ (t : Fin (n + 1) → G) (i : ℕ) : psum t (i + 1) = t 0 + psum (t ∘ Fin.succ) i := by
  simp [psum, Fin.sum_univ_succ]

theorem path_succ (t : Fin (n + 1) → G) : path t = 0 :: (path (t ∘ Fin.succ)).map (t 0 + ·) := by
  rw [path, List.ofFn_succ, path, List.map_ofFn]
  simp only [Fin.val_zero, psum_zero, Fin.val_succ, psum_succ, Function.comp_def]

theorem tor_eq (c : List G → M) (t : Fin n → G) : tor c t = ∑ π : Perm (Fin n), (π.sign : ℤ) • c (path (t ∘ π)) := by
  refine Finset.sum_congr rfl fun π _ => congrArg _ (congrArg c (congrArg List.ofFn (funext fun i => ?_)))
  dsimp only
  rw [Finset.sum_filter, ← Equiv.sum_comp π]; simp [psum]

theorem tor_cob {h : List G → M} (inv : ∀ g s, h (s.map (g + ·)) = h s) (t : Fin (n + 1) → G) : tor (cob h) t = 0 := by
  let F (i : Fin (n + 2)) (t : Fin (n + 1) → G) := h (.ofFn fun j => psum t (i.succAbove j))
  have e : tor (cob h) t = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • ∑ π : Perm (Fin (n + 1)), (π.sign : ℤ) • F i (t ∘ π) := by
    simp only [tor_eq, path, cob_ofFn, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..
  have first (t) : F 0 t = h (path (t ∘ Fin.succ)) := by
    rw [← inv (t 0), path, List.map_ofFn]
    simp only [F, Fin.succAbove_zero, Fin.val_succ, psum_succ, Function.comp_def]
  have last (t) : F (Fin.last n).succ t = h (path (t ∘ Fin.castSucc)) :=
    congrArg h (congrArg List.ofFn (funext fun j => by
      simp only [Fin.succ_last, Fin.succAbove_last, Fin.val_castSucc, psum, Fin.sum_univ_castSucc, Fin.val_last, j.is_le.not_gt, if_false, add_zero, Function.comp]))
  have mid (i : Fin n) : ∑ π : Perm (Fin (n + 1)), (π.sign : ℤ) • F i.castSucc.succ (t ∘ π) = 0 := by
    have ne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    have sw (t) : F i.castSucc.succ (t ∘ swap i.castSucc i.succ) = F i.castSucc.succ t := by
      refine congrArg h (congrArg List.ofFn (funext fun j => Fintype.sum_equiv (swap i.castSucc i.succ) _ _ fun k => if_congr ?_ rfl rfl))
      have : (i.castSucc.succ.succAbove j).1 ≠ i.1 + 1 := Fin.val_ne_of_ne (Fin.succAbove_ne i.castSucc.succ j)
      rw [swap_apply_def]
      split_ifs with a b
      · simp only [a, Fin.val_succ, Fin.val_castSucc]; omega
      · simp only [b, Fin.val_succ, Fin.val_castSucc]; omega
      · rfl
    refine Finset.sum_ninvolution (· * swap i.castSucc i.succ) (fun π => ?_) (by simp [ne]) (by simp) (by simp)
    simp [← Function.comp_assoc, sw, ne]
  rw [e, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [mid, smul_zero, Finset.sum_const_zero, zero_add, first, last]
  rw [add_eq_zero_iff_eq_neg, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (finRotate (n + 1))) _ _ fun π => ?_
  have : (t ∘ ⇑(Equiv.mulRight (finRotate (n + 1)) π)) ∘ Fin.castSucc = (t ∘ π) ∘ Fin.succ := funext fun j => by simp
  rw [this]
  rcases neg_one_pow_eq_or ℤ n with k | k <;> simp [pow_succ, k]

theorem tor_cup {c : List G → R} {c' : List G' → R} (z : c [0, 0] = 0) (inv : ∀ g s, c' (s.map (g + ·)) = c' s) (g : G) (t : Fin n → G') :
    tor (fun s : List (G × G') => c ((s.take 2).map Prod.fst) * c' ((s.drop 1).map Prod.snd)) (Fin.cons (g, 0) fun i => (0, t i)) =
      c [0, g] * tor c' t := by
  have a (t : Fin (n + 1) → G × G') : ((path t).take 2).map Prod.fst = [0, (t 0).1] := by
    rw [path_succ]; simp [path, psum_zero]
  have b (t : Fin (n + 1) → G × G') : c' (((path t).drop 1).map Prod.snd) = c' (path fun i : Fin n => (t i.succ).2) := by
    rw [path_succ, ← inv (t 0).2 (path _)]
    simp only [List.drop_succ_cons, List.drop_zero, path, List.map_ofFn, Function.comp_def, psum, Prod.snd_add, Prod.snd_sum,
      apply_ite Prod.snd, Prod.snd_zero]
  simp only [tor_eq, a, b]
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [z, Finset.mul_sum, mul_left_comm, Function.comp_def]

end ArtinAllFields.Kron.MonicAffineCocycles
