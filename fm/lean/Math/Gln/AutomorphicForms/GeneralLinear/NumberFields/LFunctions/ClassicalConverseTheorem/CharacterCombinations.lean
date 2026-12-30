import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Classes

def hs (β : Multiset ℂ) (j : ℕ) : ℂ := (sym j β).sum
def H {α : Type} [Fintype α] [DecidableEq α] (x : α → ℂ) (j : ℕ) : ℂ := ∑ s : Sym α j, (s.1.map x).prod
lemma H_equiv {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] (e : α ≃ γ) (x : γ → ℂ) (j : ℕ) :
    H (x ∘ e) j = H x j :=
  Fintype.sum_equiv (Sym.equivCongr e) _ _ fun s => by simp [Sym.equivCongr, Sym.map]
lemma H_option {α : Type} [Fintype α] [DecidableEq α] (x : Option α → ℂ) (j : ℕ) :
    H x (j + 1) = x none * H x j + H (x ∘ some) (j + 1) := by
  rw [H, ← (symOptionSuccEquiv (α := α) (n := j)).symm.sum_comp, Fintype.sum_sum_type, H, H, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
  · exact (congrArg _ (Multiset.map_cons _ _ _)).trans (Multiset.prod_cons _ _)
  · simp [symOptionSuccEquiv, Sym.map]
lemma hs_eq (β : Multiset ℂ) (j : ℕ) : hs β j = H (fun x : β.ToType => x.1) j := by
  unfold hs sym H; rfl
lemma hs_zero (β : Multiset ℂ) : hs β 0 = 1 := by
  rw [hs_eq, H, Fintype.sum_unique]; rfl
lemma hs_nil (j : ℕ) : hs 0 (j + 1) = 0 := by
  rw [hs_eq, H]; exact Fintype.sum_empty _
lemma hs_cons (a : ℂ) (β : Multiset ℂ) (j : ℕ) : hs (a ::ₘ β) (j + 1) = a * hs (a ::ₘ β) j + hs β (j + 1) := by
  simp only [hs_eq, ← H_equiv (Multiset.consEquiv (m := β) (v := a)).symm]
  rw [H_option]; rfl
lemma hs_map (c : ℂ) (β : Multiset ℂ) : ∀ j, hs (β.map (c * ·)) j = c ^ j * hs β j := by
  induction β using Multiset.induction_on with
  | empty => rintro (_ | j) <;> simp [hs_zero, hs_nil]
  | cons a β ih =>
    intro j
    induction j with
    | zero => simp [hs_zero]
    | succ j ij => rw [Multiset.map_cons] at ij ⊢; rw [hs_cons, hs_cons, ih, ij]; ring
lemma hs_one (β : Multiset ℂ) : hs β 1 = β.sum := by
  induction β using Multiset.induction_on with
  | empty => simp [hs_nil]
  | cons a β ih => rw [hs_cons, hs_zero, ih]; simp
def e2 (β : Multiset ℂ) : ℂ := if β.card = 2 then β.prod else 0
lemma hs_rec {β : Multiset ℂ} (h : β.card ≤ 2) (j : ℕ) : hs β (j + 2) = β.sum * hs β (j + 1) - e2 β * hs β j := by
  have h1 : ∀ (a : ℂ) j, hs {a} (j + 1) = a * hs {a} j := fun a j => by
    simpa [hs_nil] using hs_cons a 0 j
  obtain h | h | h : β.card = 0 ∨ β.card = 1 ∨ β.card = 2 := by omega
  · simp [Multiset.card_eq_zero.1 h, hs_nil, e2]
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h
    simp [h1 a (j + 1), e2]
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h
    have h2 := hs_cons a {b} j
    have h3 := hs_cons a {b} (j + 1)
    rw [h1] at h3
    rw [e2, if_pos h]
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.sum_singleton, Multiset.prod_singleton]
    linear_combination h3 - b * h2

variable {κ : ArchimedeanType} (D : Datum κ)
lemma card_le {p : ℕ} (hp : p.Prime) : (D.β p).card ≤ 2 := by
  obtain ⟨Λ, n, -, h⟩ := D.out
  exact (h.roots ⟨p, hp⟩).1
lemma b_one : D.b 1 = 1 := by simp [Datum.b]
lemma b_pow {p : ℕ} (hp : p.Prime) (j : ℕ) : D.b (p ^ j) = hs (D.β p) j := by
  rw [Datum.b, hp.factorization_pow, Finsupp.prod_single_index]; rfl
  exact hs_zero _
lemma b_mul {m n : ℕ} (h : m.Coprime n) : D.b (m * n) = D.b m * D.b n := by
  simp only [Datum.b]
  rw [Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint]
  simpa using h.disjoint_primeFactors
lemma b_rec {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    D.b (p * m) = (D.β p).sum * D.b m - if p ∣ m then e2 (D.β p) * D.b (m / p) else 0 := by
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have c : ∀ i, D.b (p ^ i * u) = hs (D.β p) i * D.b u := fun i => by
    rw [b_mul D ((hp.coprime_iff_not_dvd.2 hu).pow_left i), b_pow D hp]
  rw [← mul_assoc, ← pow_succ', c, c]
  cases j with
  | zero => simp [hu, hs_one, hs_zero]
  | succ j =>
    rw [if_pos (by rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _), pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos, c,
      hs_rec (card_le D hp)]
    ring
lemma b_twist {D' : Datum κ} {p M : ℕ} {ψ : DirichletCharacter ℂ M} (h : D.Twist D' p ψ) {n : ℕ} (hn : ¬p ∣ n) :
    D'.b n = ψ n * D.b n := by
  have h0 : n ≠ 0 := by rintro rfl; simp at hn
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self h0, Nat.cast_finsuppProd, map_finsuppProd]; rw [Nat.prod_factorization_pow_eq_self h0]
  rw [Datum.b, Datum.b, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun l hl => ?_
  have hl' := Nat.mem_primeFactors.1 (by simpa using hl : l ∈ n.primeFactors)
  rw [h.1 l hl'.1 (by rintro rfl; exact hn hl'.2.1)]
  simpa [hs] using hs_map (ψ l) (D.β l) _
def dl (d : ℕ) (c : ℤ → ℂ) (n : ℤ) : ℂ := if (d : ℤ) ∣ n then c (n / d) else 0
lemma c_zero : D.c 0 = 0 := by simp [Datum.c]
lemma c_one : D.c 1 = 1 := by simp [Datum.c, b_one]
lemma c_nat {n : ℕ} (h : n ≠ 0) (hb : D.b n ≠ 0) : D.c n ≠ 0 := by
  simp [Datum.c, Nat.pos_of_ne_zero h, hb, h]
lemma c_rec {p : ℕ} (hp : p.Prime) (m : ℤ) :
    D.c (p * m) = (D.β p).sum / √(p : ℝ) * D.c m - e2 (D.β p) / p * dl p D.c m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [c_zero, dl]
  have p0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hs : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
  have h2 : (p : ℂ) = ((√(p : ℝ) : ℝ) : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg p)).symm
  have key : ∀ m : ℤ, D.c (p * m) = (if 0 < m then 1 else if κ.k = 0 then (-1) ^ D.e else 0) * D.b (p * m.natAbs) / (√(p : ℝ) * √(m.natAbs : ℝ)) := fun m => by
    simp only [Datum.c, mul_pos_iff_of_pos_left p0, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), ofReal_mul]
  rw [key, b_rec D hp (by simpa using hm), dl]
  by_cases h : (p : ℤ) ∣ m
  · obtain ⟨u, rfl⟩ := h
    rw [if_pos (show p ∣ _ by simp [Int.natAbs_mul]), if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ p0.ne', key u]
    simp only [Datum.c, mul_pos_iff_of_pos_left p0, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), ofReal_mul,
      Nat.mul_div_cancel_left _ hp.pos]
    generalize ((√(p : ℝ) : ℝ) : ℂ) = s at *
    rw [h2]; field_simp
  · rw [if_neg (show ¬p ∣ m.natAbs by rwa [← Int.natCast_dvd]), if_neg h, Datum.c]; ring
lemma c_twist {D' : Datum κ} {p M : ℕ} {ψ : DirichletCharacter ℂ M} (h : D.Twist D' p ψ) {n : ℤ} (hn : ¬(p : ℤ) ∣ n) :
    D'.c n = ψ n * D.c n := by
  simp only [Datum.c]
  rw [b_twist D h (by rwa [← Int.natCast_dvd])]
  split_ifs with h1 h2
  · rw [show ((n.natAbs : ℕ) : ZMod M) = n by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h1.le]]; ring
  · rw [h.2 h2, show (n : ZMod M) = -1 * (n.natAbs : ℕ) by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (not_lt.1 h1)]; simp, map_mul]; ring
  · simp
lemma exists_chars {M : ℕ} [NeZero M] (φ : ZMod M → ℂ) : ∃ t : DirichletCharacter ℂ M → ℂ, ∀ y, IsUnit y → φ y = ∑ ψ, t ψ * ψ y := by
  refine ⟨fun ψ => ∑ a : (ZMod M)ˣ, φ a / M.totient * ψ (a : ZMod M)⁻¹, ?_⟩
  rintro _ ⟨y, rfl⟩
  have : (M.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos M)).ne'
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _), Units.val_inj]
  simp [this]

end GeneralLinearForms.ClassicalNewforms.Classes
