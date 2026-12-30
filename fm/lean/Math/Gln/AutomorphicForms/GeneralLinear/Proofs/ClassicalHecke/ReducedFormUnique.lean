import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteFormUniqueness
open GeneralLinearForms.ClassicalHecke GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

theorem S {A : Type} [CommRing A] {n : ℕ} (X C : Matrix (Fin n) (Fin n) A) (tri : ∀ k b, b < k → C k b = 0) (a b : Fin n)
    (h : ∀ k, k < b → k ≠ a → X a k = 0) : (X * C) a b = X a b * C b b + if a < b then X a a * C a b else 0 := by
  rw [mul_apply]
  have z : ∀ k, k ≠ b → k ≠ a → X a k * C k b = 0 := by
    intro k hk hka
    rcases lt_or_gt_of_ne hk with h1 | h1
    · rw [h k h1 hka, zero_mul]
    · rw [tri k b h1, mul_zero]
  by_cases hab : a < b
  · rw [if_pos hab, Finset.sum_eq_add b a hab.ne' (fun k _ hk => z k hk.1 hk.2) (by simp) (by simp)]
  · rw [if_neg hab, add_zero]
    refine Finset.sum_eq_single b (fun k _ hk => ?_) (by simp)
    rcases lt_or_gt_of_ne hk with h1 | h1
    · rw [h k h1 (fun e => hab (e ▸ h1)), zero_mul]
    · rw [tri k b h1, mul_zero]

theorem her {n m : ℕ} {C : Fin n → Fin n → ℕ} (h : C ∈ HermiteNormalForms n m) :
    ∏ a, C a a = m ∧ ∀ a b, (b < a → C a b = 0) ∧ (a < b → C a b < C b b) := by
  unfold HermiteNormalForms at h
  exact (Finset.mem_filter.1 h).2

theorem main : HermiteFormTriangularDet → HermiteNormalFormUniqueness := by
  intro h0 n m A _ _ _ C D X hm hdv hC hD hX
  obtain ⟨pC, tC⟩ := her hC
  obtain ⟨pD, tD⟩ := her hD
  have cC := ((h0 n m C hC).2 hm).2
  have cD := ((h0 n m D hD).2 hm).2
  have tri : ∀ k b, b < k → cst A C k b = 0 := fun k b h => by simp [cst, (tC k b).1 h]
  have eq : ∀ a b, (X * cst A C) a b = (D a b : A) := fun a b => by rw [hX]; rfl
  have cne : ∀ b, (C b b : A) ≠ 0 := fun b => Nat.cast_ne_zero.2 (cC b).1.ne'
  have low : ∀ a b : Fin n, b < a → X a b = 0 := by
    intro a b
    induction b using WellFoundedLT.induction with
    | _ b ih =>
      intro hb
      have e := S X (cst A C) tri a b (fun k hk _ => ih k hk (hk.trans hb))
      rw [eq, if_neg hb.le.not_gt, add_zero, (tD a b).1 hb, Nat.cast_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_right (cne b)
  have dg : ∀ a, X a a * (C a a : A) = (D a a : A) := by
    intro a
    have e := S X (cst A C) tri a a (fun k hk _ => low a k hk)
    rw [eq, if_neg (lt_irrefl a), add_zero] at e
    exact e.symm
  have dv : ∀ a, C a a ∣ D a a := by
    intro a
    have := hdv (C a a) (D a a : ℤ) (cC a).2 ⟨X a a, by rw [Int.cast_natCast, ← dg a, mul_comm]⟩
    exact Int.natCast_dvd_natCast.1 this
  have le : ∀ a, C a a ≤ D a a := fun a => Nat.le_of_dvd (cD a).1 (dv a)
  have cd : ∀ a, C a a = D a a := by
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne
    have := Finset.prod_lt_prod₀ (s := Finset.univ) (fun i _ => (cC i).1) (fun i _ => le i) ⟨a, Finset.mem_univ a, lt_of_le_of_ne (le a) ha⟩
    rw [pC, pD] at this
    exact lt_irrefl _ this
  have x1 : ∀ a, X a a = 1 := by
    intro a
    have e := dg a
    rw [← cd a] at e
    exact mul_right_cancel₀ (cne a) (e.trans (one_mul _).symm)
  have up : ∀ a b : Fin n, a < b → X a b = 0 ∧ C a b = D a b := by
    intro a b
    induction b using WellFoundedLT.induction with
    | _ b ih =>
      intro hb
      have e := S X (cst A C) tri a b (fun k hk hka => by
        rcases lt_or_gt_of_ne hka with h1 | h1
        · exact low a k h1
        · exact (ih k hk h1).1)
      rw [eq, if_pos hb, x1, one_mul] at e
      have e' : (((D a b : ℤ) - (C a b : ℤ) : ℤ) : A) = X a b * (C b b : A) := by
        push_cast; rw [e]; simp [cst]
      have d1 : (C b b : ℤ) ∣ (D a b : ℤ) - (C a b : ℤ) := hdv _ _ (cC b).2 ⟨X a b, by rw [e', mul_comm]⟩
      have l1 := (tC a b).2 hb
      have l2 := (tD a b).2 hb
      rw [← cd b] at l2
      have z : (D a b : ℤ) - (C a b : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; omega)
      refine ⟨?_, by omega⟩
      rw [z, Int.cast_zero] at e'
      exact (mul_eq_zero.1 e'.symm).resolve_right (cne b)
  constructor
  · funext a b
    rcases lt_trichotomy a b with h | h | h
    · exact (up a b h).2
    · subst h; exact cd a
    · rw [(tC a b).1 h, (tD a b).1 h]
  · ext a b
    rcases lt_trichotomy a b with h | h | h
    · rw [(up a b h).1, one_apply_ne h.ne]
    · subst h; rw [x1, one_apply_eq]
    · rw [low a b h, one_apply_ne h.ne']

end GeneralLinearForms.Proofs₂.HermiteFormUniqueness
