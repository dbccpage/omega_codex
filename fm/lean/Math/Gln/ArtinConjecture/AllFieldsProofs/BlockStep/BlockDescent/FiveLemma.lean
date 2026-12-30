import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open Polynomial

section
variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

theorem end_mul_apply (u w : AddMonoid.End G) (x : G) : (u * w) x = u (w x) := rfl
theorem end_sub_apply (u w : AddMonoid.End G) (x : G) : (u - w) x = u x - w x := rfl
theorem end_one_apply (x : G) : (1 : AddMonoid.End G) x = x := rfl

def Inter (f : G →+ G') (w : AddMonoid.End G) (w' : AddMonoid.End G') : Prop := ∀ x, f (w x) = w' (f x)

theorem Inter.one (f : G →+ G') : Inter f 1 1 := fun _ => rfl
theorem Inter.mul {f : G →+ G'} {u w : AddMonoid.End G} {u' w' : AddMonoid.End G'} (hu : Inter f u u') (hw : Inter f w w') :
    Inter f (u * w) (u' * w') := fun x => by rw [end_mul_apply, end_mul_apply, hu, hw]
theorem Inter.sub {f : G →+ G'} {u w : AddMonoid.End G} {u' w' : AddMonoid.End G'} (hu : Inter f u u') (hw : Inter f w w') :
    Inter f (u - w) (u' - w') := fun x => by rw [end_sub_apply, end_sub_apply, map_sub, hu, hw]
theorem Inter.pow {f : G →+ G'} {w : AddMonoid.End G} {w' : AddMonoid.End G'} (hw : Inter f w w') : ∀ k : ℕ, Inter f (w ^ k) (w' ^ k)
  | 0 => by rw [pow_zero, pow_zero]; exact Inter.one f
  | k + 1 => by rw [pow_succ, pow_succ]; exact (Inter.pow hw k).mul hw
theorem Inter.sub_one {f : G →+ G'} {w : AddMonoid.End G} {w' : AddMonoid.End G'} (hw : Inter f w w') : Inter f (w - 1) (w' - 1) :=
  hw.sub (Inter.one f)
theorem Inter.mul_sub_one {f : G →+ G'} {w : AddMonoid.End G} {w' : AddMonoid.End G'} (hw : Inter f w w') :
    Inter f (w * (w - 1)) (w' * (w' - 1)) := hw.mul hw.sub_one

def IsKilledByPower (w : AddMonoid.End G) (x : G) : Prop := ∃ k : ℕ, (w ^ k) x = 0

theorem pow_le {w : AddMonoid.End G} {x : G} {k m : ℕ} (h : (w ^ k) x = 0) (hm : k ≤ m) : (w ^ m) x = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, end_mul_apply, h, map_zero]

theorem IsKilledByPower.zero (w : AddMonoid.End G) : IsKilledByPower w 0 := ⟨0, map_zero _⟩
theorem IsKilledByPower.add {w : AddMonoid.End G} {x y : G} (hx : IsKilledByPower w x) (hy : IsKilledByPower w y) : IsKilledByPower w (x + y) := by
  obtain ⟨k, hk⟩ := hx; obtain ⟨l, hl⟩ := hy
  exact ⟨k + l, by rw [map_add, pow_le hk (Nat.le_add_right k l), pow_le hl (Nat.le_add_left l k), add_zero]⟩
theorem IsKilledByPower.neg {w : AddMonoid.End G} {x : G} (hx : IsKilledByPower w x) : IsKilledByPower w (-x) := by
  obtain ⟨k, hk⟩ := hx; exact ⟨k, by rw [map_neg, hk, neg_zero]⟩
theorem IsKilledByPower.sub {w : AddMonoid.End G} {x y : G} (hx : IsKilledByPower w x) (hy : IsKilledByPower w y) : IsKilledByPower w (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem IsKilledByPower.map {f : G →+ G'} {w : AddMonoid.End G} {w' : AddMonoid.End G'} (hf : Inter f w w') {x : G} (hx : IsKilledByPower w x) : IsKilledByPower w' (f x) := by
  obtain ⟨k, hk⟩ := hx; exact ⟨k, by rw [← Inter.pow hf k x, hk, map_zero]⟩

abbrev N0 (z : AddMonoid.End G) (x : G) : Prop := IsKilledByPower z x
abbrev N1 (z : AddMonoid.End G) (x : G) : Prop := IsKilledByPower (z - 1) x
def Nil (z : AddMonoid.End G) : Prop := ∀ x : G, IsKilledByPower (z * (z - 1)) x

theorem coprime_pow (k m : ℕ) : IsCoprime ((X : ℤ[X]) ^ k) ((X - 1) ^ m) :=
  (show IsCoprime (X : ℤ[X]) (X - 1) from ⟨1, -1, by ring⟩).pow

theorem unique {z : AddMonoid.End G} {x : G} (h0 : N0 z x) (h1 : N1 z x) : x = 0 := by
  obtain ⟨k, hk⟩ := h0; obtain ⟨m, hm⟩ := h1
  obtain ⟨u, v, huv⟩ := coprime_pow k m
  have e := congrArg (aeval z) huv
  simp only [map_add, map_mul, map_pow, aeval_X, map_sub, map_one] at e
  calc x = (1 : AddMonoid.End G) x := rfl
    _ = (aeval z u * z ^ k + aeval z v * (z - 1) ^ m) x := by rw [e]
    _ = 0 := by
      show (aeval z u * z ^ k) x + (aeval z v * (z - 1) ^ m) x = 0
      rw [end_mul_apply, end_mul_apply, hk, hm, map_zero, map_zero, add_zero]

theorem decomp {z : AddMonoid.End G} {x : G} (h : IsKilledByPower (z * (z - 1)) x) : ∃ a, N1 z a ∧ N0 z (x - a) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨u, v, huv⟩ := coprime_pow k k
  have e2 : (z * (z - 1)) ^ k = aeval z (((X : ℤ[X]) * (X - 1)) ^ k) := by simp
  refine ⟨aeval z (u * X ^ k) x, ⟨k, ?_⟩, ⟨k, ?_⟩⟩
  · have : (z - 1) ^ k * aeval z (u * X ^ k) = aeval z u * (z * (z - 1)) ^ k := by
      rw [show (z - 1) ^ k = aeval z (((X : ℤ[X]) - 1) ^ k) by simp, e2, ← map_mul, ← map_mul]; congr 1; rw [mul_pow]; ring
    rw [← end_mul_apply, this, end_mul_apply, hk, map_zero]
  · have hx : x - aeval z (u * X ^ k) x = aeval z (v * (X - 1) ^ k) x := by
      have : v * (X - 1) ^ k = 1 - u * X ^ k := by linear_combination huv
      rw [this, map_sub, map_one, end_sub_apply, end_one_apply]
    have : z ^ k * aeval z (v * (X - 1) ^ k) = aeval z v * (z * (z - 1)) ^ k := by
      rw [show z ^ k = aeval z ((X : ℤ[X]) ^ k) by simp, e2, ← map_mul, ← map_mul]; congr 1; rw [mul_pow]; ring
    rw [hx, ← end_mul_apply, this, end_mul_apply, hk, map_zero]

theorem part_of_N1 {z : AddMonoid.End G} {x a : G} (hx : N1 z x) (ha : N1 z a) (h0 : N0 z (x - a)) : x = a :=
  sub_eq_zero.1 (unique h0 (hx.sub ha))
theorem part_of_N0 {z : AddMonoid.End G} {x a : G} (hx : N0 z x) (ha : N1 z a) (h0 : N0 z (x - a)) : a = 0 :=
  unique (by simpa using hx.sub h0) ha
end

section Ladder
variable {C T C' T' : Type*} [AddCommGroup C] [AddCommGroup T] [AddCommGroup C'] [AddCommGroup T']

def Surj (z : AddMonoid.End C) (ε : AddMonoid.End T) (Θ : C →+ T) : Prop := ∀ v : T, ∃ x : C, N1 z x ∧ N0 ε (Θ x - v)
def Inj (z : AddMonoid.End C) (ε : AddMonoid.End T) (Θ : C →+ T) : Prop := ∀ x : C, N1 z x → N0 ε (Θ x) → x = 0

theorem nil_transfer {z : AddMonoid.End C} {z' : AddMonoid.End C'} {ψ : C →+ C'} (hψ : Function.Surjective ψ) (h : Inter ψ z z')
    (n : Nil z) : Nil z' := fun x => by obtain ⟨x, rfl⟩ := hψ x; exact (n x).map h.mul_sub_one
theorem surj_transfer {z : AddMonoid.End C} {z' : AddMonoid.End C'} {ε : AddMonoid.End T} {ε' : AddMonoid.End T'} {Θ : C →+ T} {Θ' : C' →+ T'}
    {ψ : C →+ C'} {χ : T →+ T'} (hχ : Function.Surjective χ) (hz : Inter ψ z z') (hε : Inter χ ε ε') (hΘ : ∀ x, χ (Θ x) = Θ' (ψ x))
    (s : Surj z ε Θ) : Surj z' ε' Θ' := fun v => by
  obtain ⟨v, rfl⟩ := hχ v
  obtain ⟨x, h1, h0⟩ := s v
  exact ⟨ψ x, h1.map hz.sub_one, by simpa [hΘ] using h0.map hε⟩
theorem inj_transfer {z : AddMonoid.End C} {z' : AddMonoid.End C'} {ε : AddMonoid.End T} {ε' : AddMonoid.End T'} {Θ : C →+ T} {Θ' : C' →+ T'}
    {ψ : C →+ C'} {χ : T →+ T'} (hψ : Function.Bijective ψ) (hχ : Function.Injective χ) (hz : Inter ψ z z') (hε : Inter χ ε ε')
    (hΘ : ∀ x, χ (Θ x) = Θ' (ψ x)) (i : Inj z ε Θ) : Inj z' ε' Θ' := fun x h1 h0 => by
  obtain ⟨x, rfl⟩ := hψ.2 x
  obtain ⟨k, hk⟩ := h1; obtain ⟨m, hm⟩ := h0
  have a : ((z - 1) ^ k) x = 0 := hψ.1 (by rw [Inter.pow hz.sub_one, hk, map_zero])
  have b : (ε ^ m) (Θ x) = 0 := hχ (by rw [Inter.pow hε, hΘ, hm, map_zero])
  rw [i x ⟨k, a⟩ ⟨m, b⟩, map_zero]

variable {X₁ X₂ X₃ : ℤ → Type*} [∀ n, AddCommGroup (X₁ n)] [∀ n, AddCommGroup (X₂ n)] [∀ n, AddCommGroup (X₃ n)]

structure Side (X₁ X₂ X₃ : ℤ → Type*) [∀ n, AddCommGroup (X₁ n)] [∀ n, AddCommGroup (X₂ n)] [∀ n, AddCommGroup (X₃ n)] where
  f : ∀ n, X₁ n →+ X₂ n
  g : ∀ n, X₂ n →+ X₃ n
  δ : ∀ n, X₃ n →+ X₁ (n + 1)
  e₁ : ∀ n, AddMonoid.End (X₁ n)
  e₂ : ∀ n, AddMonoid.End (X₂ n)
  e₃ : ∀ n, AddMonoid.End (X₃ n)

structure Side.Ok (S : Side X₁ X₂ X₃) : Prop where
  gf : ∀ n x, S.g n (S.f n x) = 0
  δg : ∀ n x, S.δ n (S.g n x) = 0
  fδ : ∀ n x, S.f (n + 1) (S.δ n x) = 0
  ex₂ : ∀ n y, S.g n y = 0 → ∃ x, S.f n x = y
  ex₃ : ∀ n y, S.δ n y = 0 → ∃ x, S.g n x = y
  ex₁ : ∀ n y, S.f (n + 1) y = 0 → ∃ x, S.δ n x = y
  fe : ∀ n, Inter (S.f n) (S.e₁ n) (S.e₂ n)
  ge : ∀ n, Inter (S.g n) (S.e₂ n) (S.e₃ n)
  δe : ∀ n, Inter (S.δ n) (S.e₃ n) (S.e₁ (n + 1))

theorem nil_mid {S : Side X₁ X₂ X₃} (h : S.Ok) (n : ℤ) (n₁ : Nil (S.e₁ n)) (n₃ : Nil (S.e₃ n)) : Nil (S.e₂ n) := fun y => by
  obtain ⟨k, hk⟩ := n₃ (S.g n y)
  rw [← Inter.pow (h.ge n).mul_sub_one] at hk
  obtain ⟨x, hx⟩ := h.ex₂ n _ hk
  obtain ⟨m, hm⟩ := n₁ x
  refine ⟨m + k, ?_⟩
  rw [pow_add, end_mul_apply, ← hx, ← Inter.pow (h.fe n).mul_sub_one, hm, map_zero]

theorem nil_third {S : Side X₁ X₂ X₃} (h : S.Ok) (n : ℤ) (n₂ : Nil (S.e₂ n)) (n₁ : Nil (S.e₁ (n + 1))) : Nil (S.e₃ n) := fun y => by
  obtain ⟨k, hk⟩ := n₁ (S.δ n y)
  rw [← Inter.pow (h.δe n).mul_sub_one] at hk
  obtain ⟨x, hx⟩ := h.ex₃ n _ hk
  obtain ⟨m, hm⟩ := n₂ x
  refine ⟨m + k, ?_⟩
  rw [pow_add, end_mul_apply, ← hx, ← Inter.pow (h.ge n).mul_sub_one, hm, map_zero]

variable {Y₁ Y₂ Y₃ : ℤ → Type*} [∀ n, AddCommGroup (Y₁ n)] [∀ n, AddCommGroup (Y₂ n)] [∀ n, AddCommGroup (Y₃ n)]

structure Bridge (S : Side X₁ X₂ X₃) (U : Side Y₁ Y₂ Y₃) where
  Θ₁ : ∀ n, X₁ n →+ Y₁ n
  Θ₂ : ∀ n, X₂ n →+ Y₂ n
  Θ₃ : ∀ n, X₃ n →+ Y₃ n

structure Bridge.Ok {S : Side X₁ X₂ X₃} {U : Side Y₁ Y₂ Y₃} (B : Bridge S U) : Prop where
  f : ∀ n x, U.f n (B.Θ₁ n x) = B.Θ₂ n (S.f n x)
  g : ∀ n x, U.g n (B.Θ₂ n x) = B.Θ₃ n (S.g n x)
  δ : ∀ n x, U.δ n (B.Θ₃ n x) = B.Θ₁ (n + 1) (S.δ n x)

variable {S : Side X₁ X₂ X₃} {U : Side Y₁ Y₂ Y₃} {B : Bridge S U}

theorem surj_third (hS : S.Ok) (hU : U.Ok) (hB : B.Ok) (n : ℤ) (nz : Nil (S.e₃ n)) (ne : Nil (U.e₃ n))
    (s₂ : Surj (S.e₂ n) (U.e₂ n) (B.Θ₂ n)) (s₁ : Surj (S.e₁ (n + 1)) (U.e₁ (n + 1)) (B.Θ₁ (n + 1)))
    (i₂ : Inj (S.e₂ (n + 1)) (U.e₂ (n + 1)) (B.Θ₂ (n + 1))) : Surj (S.e₃ n) (U.e₃ n) (B.Θ₃ n) := by
  intro v
  obtain ⟨x₁, h1, h0⟩ := s₁ (U.δ n v)
  have hf : S.f (n + 1) x₁ = 0 := i₂ _ (h1.map (hS.fe (n + 1)).sub_one) (by
    have := h0.map (hU.fe (n + 1))
    rwa [map_sub, hU.fδ, sub_zero, hB.f] at this)
  obtain ⟨x', rfl⟩ := hS.ex₁ n _ hf
  obtain ⟨a, ha1, ha0⟩ := decomp (nz x')
  have hδa : S.δ n x' = S.δ n a :=
    part_of_N1 h1 (ha1.map (hS.δe n).sub_one) (by rw [← map_sub]; exact ha0.map (hS.δe n))
  have hw : N0 (U.e₁ (n + 1)) (U.δ n (B.Θ₃ n a - v)) := by
    rw [map_sub, hB.δ, ← hδa]; exact h0
  obtain ⟨w₁, hw1, hw0⟩ := decomp (ne (B.Θ₃ n a - v))
  have hδw₁ : U.δ n w₁ = 0 :=
    part_of_N0 hw (hw1.map (hU.δe n).sub_one) (by rw [← map_sub]; exact hw0.map (hU.δe n))
  obtain ⟨u, hu⟩ := hU.ex₃ n _ hδw₁
  obtain ⟨y, hy1, hy0⟩ := s₂ u
  refine ⟨a - S.g n y, ha1.sub (hy1.map (hS.ge n).sub_one), ?_⟩
  have : B.Θ₃ n (a - S.g n y) - v = ((B.Θ₃ n a - v) - w₁) - U.g n (B.Θ₂ n y - u) := by
    simp only [map_sub, hu, hB.g]; abel
  rw [this]; exact hw0.sub (hy0.map (hU.ge n))

theorem inj_third (hS : S.Ok) (hU : U.Ok) (hB : B.Ok) (n : ℤ) (nz : Nil (S.e₂ n)) (ne : Nil (U.e₂ n))
    (i₁ : Inj (S.e₁ (n + 1)) (U.e₁ (n + 1)) (B.Θ₁ (n + 1))) (s₁ : Surj (S.e₁ n) (U.e₁ n) (B.Θ₁ n))
    (i₂ : Inj (S.e₂ n) (U.e₂ n) (B.Θ₂ n)) : Inj (S.e₃ n) (U.e₃ n) (B.Θ₃ n) := by
  intro x h1 h0
  have hδ : S.δ n x = 0 := i₁ _ (h1.map (hS.δe n).sub_one) (by rw [← hB.δ]; exact h0.map (hU.δe n))
  obtain ⟨y, rfl⟩ := hS.ex₃ n _ hδ
  obtain ⟨a, ha1, ha0⟩ := decomp (nz y)
  have hga : S.g n y = S.g n a :=
    part_of_N1 h1 (ha1.map (hS.ge n).sub_one) (by rw [← map_sub]; exact ha0.map (hS.ge n))
  have hΘa : N0 (U.e₃ n) (U.g n (B.Θ₂ n a)) := by rw [hB.g, ← hga]; exact h0
  obtain ⟨u₁, hu1, hu0⟩ := decomp (ne (B.Θ₂ n a))
  have hgu : U.g n u₁ = 0 :=
    part_of_N0 hΘa (hu1.map (hU.ge n).sub_one) (by rw [← map_sub]; exact hu0.map (hU.ge n))
  obtain ⟨s, hs⟩ := hU.ex₂ n _ hgu
  obtain ⟨c, hc1, hc0⟩ := s₁ s
  have hz : a - S.f n c = 0 := i₂ _ (ha1.sub (hc1.map (hS.fe n).sub_one)) (by
    have : B.Θ₂ n (a - S.f n c) = (B.Θ₂ n a - u₁) - U.f n (B.Θ₁ n c - s) := by
      simp only [map_sub, hs, hB.f]; abel
    rw [this]; exact hu0.sub (hc0.map (hU.fe n)))
  rw [hga, sub_eq_zero.1 hz, hS.gf]

theorem surj_mid (hS : S.Ok) (hU : U.Ok) (hB : B.Ok) (n : ℤ) (nz : Nil (S.e₂ n)) (ne : Nil (U.e₂ n))
    (s₃ : Surj (S.e₃ n) (U.e₃ n) (B.Θ₃ n)) (i₁ : Inj (S.e₁ (n + 1)) (U.e₁ (n + 1)) (B.Θ₁ (n + 1)))
    (s₁ : Surj (S.e₁ n) (U.e₁ n) (B.Θ₁ n)) : Surj (S.e₂ n) (U.e₂ n) (B.Θ₂ n) := by
  intro v
  obtain ⟨x₃, h1, h0⟩ := s₃ (U.g n v)
  have hδ : S.δ n x₃ = 0 := i₁ _ (h1.map (hS.δe n).sub_one) (by
    have := h0.map (hU.δe n); rwa [map_sub, hU.δg, sub_zero, hB.δ] at this)
  obtain ⟨y, rfl⟩ := hS.ex₃ n _ hδ
  obtain ⟨a, ha1, ha0⟩ := decomp (nz y)
  have hga : S.g n y = S.g n a :=
    part_of_N1 h1 (ha1.map (hS.ge n).sub_one) (by rw [← map_sub]; exact ha0.map (hS.ge n))
  have hw : N0 (U.e₃ n) (U.g n (v - B.Θ₂ n a)) := by
    rw [map_sub, hB.g, ← hga, ← neg_sub]; exact h0.neg
  obtain ⟨w₁, hw1, hw0⟩ := decomp (ne (v - B.Θ₂ n a))
  have hgw : U.g n w₁ = 0 :=
    part_of_N0 hw (hw1.map (hU.ge n).sub_one) (by rw [← map_sub]; exact hw0.map (hU.ge n))
  obtain ⟨s, hs⟩ := hU.ex₂ n _ hgw
  obtain ⟨c, hc1, hc0⟩ := s₁ s
  refine ⟨a + S.f n c, ha1.add (hc1.map (hS.fe n).sub_one), ?_⟩
  have : B.Θ₂ n (a + S.f n c) - v = -((v - B.Θ₂ n a) - w₁) + U.f n (B.Θ₁ n c - s) := by
    simp only [map_add, map_sub, hs, hB.f]; abel
  rw [this]; exact hw0.neg.add (hc0.map (hU.fe n))

theorem inj_mid (hS : S.Ok) (hU : U.Ok) (hB : B.Ok) (n : ℤ) (nz : Nil (S.e₁ (n + 1))) (ne : Nil (U.e₁ (n + 1)))
    (i₃ : Inj (S.e₃ (n + 1)) (U.e₃ (n + 1)) (B.Θ₃ (n + 1))) (s₃ : Surj (S.e₃ n) (U.e₃ n) (B.Θ₃ n))
    (i₁ : Inj (S.e₁ (n + 1)) (U.e₁ (n + 1)) (B.Θ₁ (n + 1))) : Inj (S.e₂ (n + 1)) (U.e₂ (n + 1)) (B.Θ₂ (n + 1)) := by
  intro y h1 h0
  have hg : S.g (n + 1) y = 0 := i₃ _ (h1.map (hS.ge _).sub_one) (by rw [← hB.g]; exact h0.map (hU.ge _))
  obtain ⟨c, rfl⟩ := hS.ex₂ _ _ hg
  obtain ⟨a, ha1, ha0⟩ := decomp (nz c)
  have hfa : S.f (n + 1) c = S.f (n + 1) a :=
    part_of_N1 h1 (ha1.map (hS.fe _).sub_one) (by rw [← map_sub]; exact ha0.map (hS.fe _))
  have hΘa : N0 (U.e₂ (n + 1)) (U.f (n + 1) (B.Θ₁ (n + 1) a)) := by rw [hB.f, ← hfa]; exact h0
  obtain ⟨u₁, hu1, hu0⟩ := decomp (ne (B.Θ₁ (n + 1) a))
  have hfu : U.f (n + 1) u₁ = 0 :=
    part_of_N0 hΘa (hu1.map (hU.fe _).sub_one) (by rw [← map_sub]; exact hu0.map (hU.fe _))
  obtain ⟨s, hs⟩ := hU.ex₁ n _ hfu
  obtain ⟨x₃, hx1, hx0⟩ := s₃ s
  have hz : a - S.δ n x₃ = 0 := i₁ _ (ha1.sub (hx1.map (hS.δe n).sub_one)) (by
    have : B.Θ₁ (n + 1) (a - S.δ n x₃) = (B.Θ₁ (n + 1) a - u₁) - U.δ n (B.Θ₃ n x₃ - s) := by
      simp only [map_sub, hs, hB.δ]; abel
    rw [this]; exact hu0.sub (hx0.map (hU.δe n)))
  rw [hfa, sub_eq_zero.1 hz, hS.fδ]

end Ladder
end ArtinAllFieldsProofs.KoszulConeDescent
