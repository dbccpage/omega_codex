import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists

open AddMonoidAlgebra

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultisetMonoidAlgebra

variable {B C : Type} [AddCommGroup B] [AddCommGroup C]

def dl (g : B) : AddMonoidAlgebra ℤ B := single g 1 - 1

theorem dvd_nat (g : B) (n : ℕ) : dl g ∣ dl (n • g) := by
  unfold dl
  have := sub_dvd_pow_sub_pow (single g (1 : ℤ) : AddMonoidAlgebra ℤ B) 1 n
  rwa [single_pow, one_pow, one_pow] at this

theorem dvd_int (g : B) (j : ℤ) : dl g ∣ dl (j • g) := by
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using dvd_nat g n
  · have h : dl (-(n : ℤ) • g) = -single (-(n • g)) 1 * dl (n • g) := by
      unfold dl; rw [mul_sub, neg_mul, single_mul_single]; simp [one_def]; abel
    rw [h]; exact Dvd.dvd.mul_left (dvd_nat g n) _

theorem dvd_pair (g x y : B) (c : ℤ) (h : ∃ j : ℤ, x - y = j • g) :
    dl g ∣ (single x c - single y c : AddMonoidAlgebra ℤ B) := by
  obtain ⟨j, hj⟩ := h
  have : (single x c - single y c : AddMonoidAlgebra ℤ B) = single y c * dl (j • g) := by
    unfold dl; rw [mul_sub, single_mul_single, ← hj]; simp
  rw [this]; exact Dvd.dvd.mul_left (dvd_int g j) _

theorem ker_dvd (φ : B →+ C) (g : B) (hk : ∀ x, φ x = 0 → ∃ j : ℤ, x = j • g) (E : AddMonoidAlgebra ℤ B)
    (hE : mapDomain φ E = 0) : dl g ∣ E := by
  let s : C → B := Function.invFun φ
  have hs : ∀ x, φ (s (φ x)) = φ x := fun x => Function.invFun_eq ⟨x, rfl⟩
  have h1 : ∀ E : AddMonoidAlgebra ℤ B, dl g ∣ E - mapDomain s (mapDomain φ E) := by
    intro E
    induction E using induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, mapDomain_add, add_sub_add_comm]; exact dvd_add hx hy
    | single x c =>
      rw [mapDomain_single, mapDomain_single]
      exact dvd_pair g _ _ c (hk _ (by rw [map_sub, hs, sub_self]))
  have := h1 E
  rwa [hE, mapDomain_zero, sub_zero] at this

theorem nzd (h : C) (hh : ∀ j : ℤ, j • h = 0 → j = 0) (E : AddMonoidAlgebra ℤ C) (hE : dl h * E = 0) : E = 0 := by
  have h1 : ∀ x, E.coeff (-h + x) = E.coeff x := by
    intro x
    have := congrArg (fun F : AddMonoidAlgebra ℤ C => F.coeff x) hE
    simp only [dl, sub_mul, one_mul, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_single_mul_apply, coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    linarith
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, E.coeff x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (by ext x; simpa using hc x)
  have h2 : ∀ n : ℕ, E.coeff (-(n • h) + x) ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have := h1 (-(n • h) + x)
      rw [show -((n + 1) • h) + x = -h + (-(n • h) + x) by rw [succ_nsmul]; abel, this]; exact ih
  have hi : Set.Infinite (E.coeff.support : Set C) :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => -(n • h) + x) (by
      intro a b hab
      have h3 : ((a : ℤ) - b) • h = 0 := by
        have : a • h = b • h := by simpa using hab
        rw [sub_smul, natCast_zsmul, natCast_zsmul, this, sub_self]
      have := hh _ h3
      omega) (fun n => by simpa using h2 n)
  exact hi E.coeff.support.finite_toSet

def toF (a : Multiset B) : AddMonoidAlgebra ℤ B := (a.map fun x => single x (1 : ℤ)).sum

theorem coeff_toFinsupp_eq_count [DecidableEq B] (a : Multiset B) (x : B) : (toF a).coeff x = a.count x := by
  induction a using Multiset.induction_on with
  | empty => simp [toF]
  | cons y a ih =>
    have : toF (y ::ₘ a) = single y 1 + toF a := by simp [toF]
    rw [this, coeff_add, Finsupp.add_apply, ih, Multiset.count_cons, coeff_single, Finsupp.single_apply]
    by_cases h : y = x
    · subst h; simp; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem mapDomain_toFinsupp (φ : B → C) (a : Multiset B) : mapDomain φ (toF a) = toF (a.map φ) := by
  induction a using Multiset.induction_on with
  | empty => simp [toF]
  | cons y a ih =>
    have h1 : toF (y ::ₘ a) = single y 1 + toF a := by simp [toF]
    have h2 : toF ((y ::ₘ a).map φ) = single (φ y) 1 + toF (a.map φ) := by simp [toF]
    rw [h1, h2, mapDomain_add, mapDomain_single, ih]

end GeneralLinearForms.Proofs₂.MultisetMonoidAlgebra
