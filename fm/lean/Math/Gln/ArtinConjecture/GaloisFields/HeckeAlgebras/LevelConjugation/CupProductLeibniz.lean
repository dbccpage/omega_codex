import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EilenbergZilber.ShuffleBoundary
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.StandardLevelReduction
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)
open ArtinGaloisProofs.EilenbergZilberSlant (sh)

variable {I I' J J' A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem eilenbergZilber_eq_shuffleSum (s : List I) : ∀ (t : List I') (c : List (I × I') → A), ez c s t = sh s t c := by
  induction s with
  | nil => intro t c; simp [ez, ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]
  | cons x s ihs =>
    intro t
    induction t with
    | nil => intro c; simp [ez, ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
    | cons y t iht =>
      intro c
      rw [ez, ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, ihs, iht]
      simp [List.isEmpty_iff, List.length_eq_zero_iff]

theorem map_shuffleSum {F : Type} [FunLike F A B] [AddMonoidHomClass F A B] (p : F) (s : List I) :
    ∀ (t : List I') (c : List (I × I') → A), p (sh s t c) = sh s t fun r => p (c r) := by
  induction s with
  | nil => intro t c; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]
  | cons x s ihs =>
    intro t
    induction t with
    | nil => intro c; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
    | cons y t iht =>
      intro c
      simp only [ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, map_add, map_zsmul, ihs, iht]
      split_ifs <;> simp

theorem sh_map (f : I → J) (g : I' → J') (s : List I) : ∀ (t : List I') (c : List (J × J') → A),
    sh (s.map f) (t.map g) c = sh s t fun r => c (r.map (Prod.map f g)) := by
  induction s with
  | nil => intro t c; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]
  | cons x s ihs =>
    intro t
    induction t with
    | nil => intro c; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
    | cons y t iht =>
      intro c
      simp only [List.map_cons] at iht ⊢
      simp only [ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, List.length_map]
      rw [show g y :: t.map g = (y :: t).map g from rfl, ihs, iht]
      simp

theorem sh_vanish (s : List I) : ∀ (t : List I') (c : List (I × I') → A),
    (∀ r, (∀ p ∈ r, p.2 ∈ t) → c r = 0) → sh s t c = 0 := by
  induction s with
  | nil => intro t c _; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]
  | cons x s ihs =>
    intro t
    induction t with
    | nil => intro c _; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
    | cons y t iht =>
      intro c h
      rw [ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, ihs, iht, h [(x, y)] (by simp)]
      · simp
      · intro r hr
        refine h _ fun p hp => ?_
        rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact List.mem_cons_of_mem _ (hr p hp)
      · intro r hr
        refine h _ fun p hp => ?_
        rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact hr p hp

theorem map_shuffle_value (p : A →+ B) (c : List (I × I') → A) (s : List I) (t : List I') :
    p (ez c s t) = ez (fun r => p (c r)) s t := by
  rw [eilenbergZilber_eq_shuffleSum, eilenbergZilber_eq_shuffleSum, map_shuffleSum]

theorem eilenbergZilber_map (f : I → J) (g : I' → J') (c : List (J × J') → A) (s : List I) (t : List I') :
    ez c (s.map f) (t.map g) = ez (fun r => c (r.map (Prod.map f g))) s t := by
  rw [eilenbergZilber_eq_shuffleSum, eilenbergZilber_eq_shuffleSum, sh_map]

theorem shuffle_value_eq_zero_of_vanish (c : List (I × I') → A) (s : List I) (t : List I')
    (h : ∀ r, (∀ p ∈ r, p.2 ∈ t) → c r = 0) : ez c s t = 0 := by
  rw [eilenbergZilber_eq_shuffleSum, sh_vanish s t c h]

theorem eilenbergZilber_nil_left₂ (c : List (I × I') → A) (t : List I') : ez c [] t = 0 := by
  simp [ez]

theorem eilenbergZilber_nil_right₂ (c : List (I × I') → A) (s : List I) : ez c s [] = 0 := by
  cases s <;> simp [ez]

theorem coboundary_shuffle_value_of_closed (c : List (I × I') → A) (hc : cob c = 0) (h0 : c [] = 0) (s : List I) (t : List I') :
    cob (ez c s) t = (-1 : ℤ) ^ s.length • cob (fun u => ez c u t) s := by
  have k := ArtinGaloisProofs.EilenbergZilberSlant.sh_cob s t c
  have z : sh s t (cob c) = 0 := sh_vanish s t _ fun r _ => by rw [hc]; rfl
  rw [z, h0] at k
  simp only [ite_self, add_zero] at k
  rw [show ez c s = fun u => sh s u c from funext fun u => eilenbergZilber_eq_shuffleSum s u c,
    show (fun u => ez c u t) = fun u => sh u t c from funext fun u => eilenbergZilber_eq_shuffleSum u t c,
    eq_neg_of_add_eq_zero_left k.symm]
  rcases neg_one_pow_eq_or ℤ s.length with h | h <;> simp [pow_succ, h]

theorem leib (p : A →+ B →+ C) : ∀ (a : ℕ) (F : List I → A) (G : List I → B) (s : List I), a + 2 ≤ s.length →
    cob (fun t => p (F (t.take (a + 1))) (G (t.drop a))) s =
      p (cob F (s.take (a + 2))) (G (s.drop (a + 1))) +
        (-1 : ℤ) ^ a • p (F (s.take (a + 1))) (cob G (s.drop a))
  | 0, F, G, [], h => by simp at h
  | 0, F, G, [x], h => by simp at h
  | 0, F, G, x :: y :: r, _ => by
    simp only [ArtinSoluble.Z.K.cob_cons, ArtinSoluble.Z.K.cob_nil, List.take_succ_cons, List.take_zero, List.drop_zero,
      List.drop_succ_cons, zero_add, sub_zero, map_sub, AddMonoidHom.sub_apply, pow_zero, one_smul,
      ArtinSoluble.Z.K.map_cob]
    abel
  | a + 1, F, G, [], h => by simp at h
  | a + 1, F, G, x :: r, h => by
    have ih := leib p a (fun t => F (x :: t)) G r (by simp at h; omega)
    simp only [ArtinSoluble.Z.K.cob_cons, List.take_succ_cons, List.drop_succ_cons, map_sub, AddMonoidHom.sub_apply]
    rw [ih, pow_succ]
    simp only [mul_neg, mul_one, neg_smul]
    abel

end ArtinGaloisProofs.StandardLevelReduction
