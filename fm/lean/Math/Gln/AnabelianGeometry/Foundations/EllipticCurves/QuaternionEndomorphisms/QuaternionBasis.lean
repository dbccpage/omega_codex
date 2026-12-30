import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_B

variable {E : Type} [Ring E]

theorem cI (c : ℤ) (x : E) : x * (c : E) = (c : E) * x := ((Int.cast_commute c x).eq).symm

theorem cc (c c' : ℤ) (x y : E) : ((c : E) * x) * ((c' : E) * y) = ((c * c' : ℤ) : E) * (x * y) := by
  rw [mul_assoc, ← mul_assoc x, cI, mul_assoc, ← mul_assoc, Int.cast_mul]

theorem sq_pure (I J : E) (m n : ℤ) (hIJ : I * J = -(J * I)) (hI : I * I = m) (hJ : J * J = n)
    (c1 c2 c3 : ℤ) :
    ((c1 : E) * I + (c2 : E) * J + (c3 : E) * (I * J)) * ((c1 : E) * I + (c2 : E) * J + (c3 : E) * (I * J)) =
      ((c1 ^ 2 * m + c2 ^ 2 * n - c3 ^ 2 * m * n : ℤ) : E) := by
  have h6 : J * I = -(I * J) := by rw [hIJ, neg_neg]
  have h1 : I * (I * J) = (m : E) * J := by rw [← mul_assoc, hI]
  have h2 : (I * J) * I = -((m : E) * J) := by rw [mul_assoc, h6, mul_neg, ← mul_assoc, hI]
  have h3 : J * (I * J) = -((n : E) * I) := by
    rw [← mul_assoc, h6, neg_mul, mul_assoc, hJ, cI]
  have h4 : (I * J) * J = (n : E) * I := by rw [mul_assoc, hJ, cI]
  have h5 : (I * J) * (I * J) = -((m : E) * (n : E)) := by
    rw [mul_assoc, h3, mul_neg, ← mul_assoc, cI, mul_assoc, hI, ← Int.cast_mul, ← Int.cast_mul, mul_comm]
  simp only [add_mul, mul_add, cc, hI, hJ, h1, h2, h3, h4, h5, h6]
  simp only [← zsmul_eq_mul, smul_smul, smul_neg]
  simp only [← Int.smul_one_eq_cast, smul_smul]
  module

theorem intCast_induction_of_one_sub_mul (P : E → Prop) (h1 : P 1) (hsub : ∀ x y, P x → P y → P (x - y) ∧ P (x * y)) :
    ∀ k : ℤ, P (k : E) := by
  have h0 : P 0 := by simpa using (hsub 1 1 h1 h1).1
  have hn : ∀ x, P x → P (-x) := fun x hx => by simpa using (hsub 0 x h0 hx).1
  have ha : ∀ x y, P x → P y → P (x + y) := fun x y hx hy => by simpa using (hsub x (-y) hx (hn y hy)).1
  intro k
  induction k using Int.induction_on with
  | zero => simpa using h0
  | succ i ih => have h := ha _ _ ih h1; rwa [← Int.cast_one, ← Int.cast_add] at h
  | pred i ih => have h := (hsub _ _ ih h1).1; rwa [← Int.cast_one, ← Int.cast_sub] at h

theorem clause2 (P : E → Prop) (h1 : P 1) (hsub : ∀ x y, P x → P y → P (x - y) ∧ P (x * y))
    (hdom : ∀ x y, P x → P y → x * y = 0 → x = 0 ∨ y = 0) (hchar : ∀ N : ℤ, N ≠ 0 → (N : E) ≠ 0)
    (I J : E) (m n : ℤ) (hIJ : I * J = -(J * I)) (hI : I * I = m) (hJ : J * J = n) (hPI : P I) (hPJ : P J)
    (hrep : ∀ δ, P δ → ∃ (N : ℤ) (c : Fin 4 → ℤ), N ≠ 0 ∧ N • δ = c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J)) :
    ∀ δ, δ ≠ 0 → P δ → ∃ δ', ∃ N ≠ (0 : ℤ), P δ' ∧ δ' * δ = N := by
  have hi := intCast_induction_of_one_sub_mul P h1 hsub
  have ha : ∀ x y, P x → P y → P (x + y) := fun x y hx hy => by
    have h0 : P 0 := by simpa using (hsub 1 1 h1 h1).1
    have : P (-y) := by simpa using (hsub 0 y h0 hy).1
    simpa using (hsub x (-y) hx this).1
  have hm : ∀ x y, P x → P y → P (x * y) := fun x y hx hy => (hsub x y hx hy).2
  intro δ hδ hPδ
  obtain ⟨N, c, hN, hrepδ⟩ := hrep δ hPδ
  obtain ⟨v, hv⟩ : ∃ v : E, v = (c 1 : E) * I + (c 2 : E) * J + (c 3 : E) * (I * J) := ⟨_, rfl⟩
  have hNd : (N : E) * δ = (c 0 : E) + v := by
    rw [← zsmul_eq_mul, hrepδ, hv]; simp only [zsmul_eq_mul, mul_one]; abel
  have hPv : P v := hv ▸ ha _ _ (ha _ _ (hm _ _ (hi _) hPI) (hm _ _ (hi _) hPJ)) (hm _ _ (hi _) (hm _ _ hPI hPJ))
  have hv2 := sq_pure I J m n hIJ hI hJ (c 1) (c 2) (c 3)
  rw [← hv] at hv2
  have key0 : ((c 0 : E) - v) * ((c 0 : E) + v) = (c 0 : E) * (c 0 : E) - v * v := by
    rw [sub_mul, mul_add, mul_add, cI (c 0) v]; abel
  have key : ((c 0 : E) - v) * ((N : E) * δ) = ((c 0 ^ 2 - (c 1 ^ 2 * m + c 2 ^ 2 * n - c 3 ^ 2 * m * n) : ℤ) : E) := by
    rw [hNd, key0, hv2, ← Int.cast_mul, ← Int.cast_sub]; congr 1; ring
  have hNδ : (N : E) * δ ≠ 0 := by
    intro h0; rcases hdom _ _ (hi N) hPδ h0 with h | h
    · exact hchar N hN h
    · exact hδ h
  by_cases hT : (c 0 ^ 2 - (c 1 ^ 2 * m + c 2 ^ 2 * n - c 3 ^ 2 * m * n) : ℤ) = 0
  · have h00 : ((c 0 : E) - v) * ((N : E) * δ) = 0 := by rw [key, hT]; simp
    rcases hdom _ _ (hsub _ _ (hi _) hPv).1 (hm _ _ (hi N) hPδ) h00 with h | h
    · have hv' : v = (c 0 : E) := (sub_eq_zero.mp h).symm
      refine ⟨(N : E), 2 * c 0, ?_, hi N, ?_⟩
      · intro h2; apply hNδ; rw [hNd, hv']; have : c 0 = 0 := by omega
        simp [this]
      · rw [hNd, hv']; push_cast; rw [two_mul]
    · exact absurd h hNδ
  · refine ⟨(N : E) * ((c 0 : E) - v), _, hT, hm _ _ (hi N) (hsub _ _ (hi _) hPv).1, ?_⟩
    rw [← key, ← cI, mul_assoc]

theorem degree_intCast_eq_sq (P : E → Prop) (h1 : P 1) (hsub : ∀ x y, P x → P y → P (x - y) ∧ P (x * y)) (d : E → ℤ) (hd1 : d 1 = 1)
    (hpar : ∀ x y, P x → P y → d (x + y) + d (x - y) = 2 * d x + 2 * d y) : ∀ k : ℤ, d (k : E) = k ^ 2 := by
  have hi := intCast_induction_of_one_sub_mul P h1 hsub
  have h0 : d 0 = 0 := by have := hpar 0 0 (by simpa using hi 0) (by simpa using hi 0); simp at this; linarith
  have hneg : ∀ k : ℤ, d (-(k : E)) = d (k : E) := by
    intro k; have := hpar 0 (k : E) (by simpa using hi 0) (hi k); simp [h0] at this; linarith
  have hnat : ∀ n : ℕ, d ((n : ℤ) : E) = (n : ℤ) ^ 2 ∧ d (((n + 1 : ℕ) : ℤ) : E) = ((n + 1 : ℕ) : ℤ) ^ 2 := by
    intro n
    induction n with
    | zero => simp [h0, hd1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := hpar (((n + 1 : ℕ) : ℤ) : E) 1 (hi _) h1
      have e1 : (((n + 1 : ℕ) : ℤ) : E) + 1 = (((n + 1 + 1 : ℕ) : ℤ) : E) := by push_cast; abel
      have e2 : (((n + 1 : ℕ) : ℤ) : E) - 1 = (((n : ℕ) : ℤ) : E) := by push_cast; abel
      rw [e1, e2, ih.1, ih.2, hd1] at this
      push_cast at this ⊢; nlinarith
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact (hnat n).1
  · rw [Int.cast_neg, hneg, (hnat n).1]; ring

def SubringOfProperty (P : E → Prop) (h1 : P 1) (hsub : ∀ x y, P x → P y → P (x - y) ∧ P (x * y)) : Subring E where
  carrier := {x | P x}
  one_mem' := h1
  mul_mem' := fun hx hy => (hsub _ _ hx hy).2
  zero_mem' := by simpa using (hsub 1 1 h1 h1).1
  add_mem' := by
    intro x y hx hy
    have h0 : P 0 := by simpa using (hsub 1 1 h1 h1).1
    have : P (-y) := by simpa using (hsub 0 y h0 hy).1
    simpa using (hsub x (-y) hx this).1
  neg_mem' := by
    intro x hx
    have h0 : P 0 := by simpa using (hsub 1 1 h1 h1).1
    simpa using (hsub 0 x h0 hx).1

theorem exists_quaternion_basis_up_to_multiple (hQA : PadicSections.G.LocalCurveModels.H.QuadraticDegreeAlgebra) (P : E → Prop) (h1 : P 1) (hsub : ∀ x y, P x → P y → P (x - y) ∧ P (x * y))
    (hdom : ∀ x y, P x → P y → x * y = 0 → x = 0 ∨ y = 0) (d : E → ℤ) (hd1 : d 1 = 1)
    (hd : ∀ x y, P x → P y → d (x * y) = d x * d y ∧ d (x + y) + d (x - y) = 2 * d x + 2 * d y ∧ (d x = 0 → x = 0))
    (hnc : ∃ x y, P x ∧ P y ∧ x * y ≠ y * x) :
    ∃ (I J : E) (m n : ℤ), P I ∧ P J ∧ I * J = -(J * I) ∧ m ≠ 0 ∧ n ≠ 0 ∧ I * I = m ∧ J * J = n ∧
      ∀ δ, P δ → ∃ (N : ℤ) (c : Fin 4 → ℤ), N ≠ 0 ∧ N • δ = c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J) := by
  have hdi := degree_intCast_eq_sq P h1 hsub d hd1 (fun x y hx hy => (hd x y hx hy).2.1)
  have hi := intCast_induction_of_one_sub_mul P h1 hsub
  let S := SubringOfProperty P h1 hsub
  have hnzd : NoZeroDivisors S := ⟨fun {x y} h => by
    have := hdom x.1 y.1 x.2 y.2 (by simpa using congrArg Subtype.val h)
    rcases this with h' | h'
    · exact Or.inl (Subtype.ext h')
    · exact Or.inr (Subtype.ext h')⟩
  have hcz : CharZero S := ⟨fun m n h => by
    have h' : ((m : ℤ) : E) - ((n : ℤ) : E) = 0 := by
      have := congrArg Subtype.val h; simp at this; simp [this]
    rw [← Int.cast_sub] at h'
    have := hdi ((m : ℤ) - n); rw [h'] at this
    have h00 : d 0 = 0 := by simpa using hdi 0
    rw [h00] at this
    have : ((m : ℤ) - n) = 0 := by nlinarith [sq_nonneg ((m : ℤ) - n), pow_eq_zero_iff (n := 2) (a := (m : ℤ) - n) two_ne_zero]
    omega⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  obtain ⟨I, J, m, n, hIJ, hm, hn, hI, hJ, hrep⟩ := hQA S (fun z => d z.1) (by simpa using hd1)
    (fun x y => ⟨(hd x.1 y.1 x.2 y.2).1, (hd x.1 y.1 x.2 y.2).2.1, fun h => Subtype.ext ((hd x.1 y.1 x.2 y.2).2.2 h)⟩)
    ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (by simpa using congrArg Subtype.val h)⟩
  refine ⟨I.1, J.1, m, n, I.2, J.2, by simpa using congrArg Subtype.val hIJ, hm, hn,
    by simpa using congrArg Subtype.val hI, by simpa using congrArg Subtype.val hJ, ?_⟩
  intro δ hδ
  obtain ⟨N, c, hN, h⟩ := hrep ⟨δ, hδ⟩
  exact ⟨N, c, hN, by simpa using congrArg Subtype.val h⟩

end PadicSections.G.LtL_T2_B
