import Mathlib

namespace PadicSections
namespace MagnusFiltration
namespace PGroupAugmentationNilpotent

variable {R : Type} [Ring R] {Q : Type} [Group Q] (u : Q →* Rˣ)

def A : ℕ → AddSubgroup R
  | 0 => ⊥
  | k + 1 =>
    { carrier := {v | ∀ q, (u q : R) * v - v ∈ A k}
      zero_mem' := fun q => by simp
      add_mem' := fun {a b} ha hb q => by
        have e : (u q : R) * (a + b) - (a + b) = ((u q : R) * a - a) + ((u q : R) * b - b) := by
          noncomm_ring
        rw [e]; exact add_mem (ha q) (hb q)
      neg_mem' := fun {a} ha q => by
        have e : (u q : R) * (-a) - (-a) = -((u q : R) * a - a) := by noncomm_ring
        rw [e]; exact neg_mem (ha q) }

theorem A_zero : A u 0 = ⊥ := rfl

theorem mem_succ {k : ℕ} {v : R} : v ∈ A u (k + 1) ↔ ∀ q, (u q : R) * v - v ∈ A u k := Iff.rfl

theorem stable : ∀ (k : ℕ) (h : Q) (v : R), v ∈ A u k → (u h : R) * v ∈ A u k
  | 0, h, v, hv => by
    rw [A_zero, AddSubgroup.mem_bot] at hv ⊢; rw [hv, mul_zero]
  | k + 1, h, v, hv => (mem_succ u).mpr fun q => by
    have e : (u q : R) * ((u h : R) * v) - (u h : R) * v =
        (u h : R) * ((u (h⁻¹ * q * h) : R) * v - v) := by
      rw [map_mul, map_mul, map_inv]
      simp only [Units.val_mul, mul_sub, mul_assoc, Units.mul_inv_cancel_left]
    rw [e]; exact stable k h _ ((mem_succ u).mp hv _)

theorem mono : ∀ k, A u k ≤ A u (k + 1)
  | 0 => by rw [A_zero]; exact bot_le
  | k + 1 => fun v hv => (mem_succ u).mpr fun q => mono k ((mem_succ u).mp hv q)

theorem mono' {k l : ℕ} (h : k ≤ l) : A u k ≤ A u l := monotone_nat_of_le_succ (mono u) h

theorem prod_mem : ∀ (l : List Q) (j : ℕ) (v : R), v ∈ A u (l.length + j) →
    (l.map fun q => (u q : R) - 1).prod * v ∈ A u j
  | [], j, v, hv => by simpa using hv
  | q :: l, j, v, hv => by
    rw [List.map_cons, List.prod_cons, mul_assoc, sub_mul, one_mul]
    have := prod_mem l (j + 1) _ (by
      rw [List.length_cons] at hv; rwa [show l.length + (j + 1) = l.length + 1 + j by omega])
    exact (mem_succ u).mp this q


theorem stable_le (k : ℕ) (h : Q) : A u k ≤ (A u k).comap (AddMonoidHom.mulLeft (u h : R)) :=
  fun v hv => stable u k h v hv

@[instance_reducible] noncomputable def act (k : ℕ) : MulAction Q (R ⧸ A u k) where
  smul h := QuotientAddGroup.map (A u k) (A u k) (AddMonoidHom.mulLeft (u h : R)) (stable_le u k h)
  one_smul b := by
    induction b using QuotientAddGroup.induction_on with
    | H v =>
      show QuotientAddGroup.map _ _ _ _ (v : R ⧸ A u k) = _
      rw [QuotientAddGroup.map_mk]
      show (((u 1 : R) * v : R) : R ⧸ A u k) = _
      rw [map_one, Units.val_one, one_mul]
  mul_smul a b c := by
    induction c using QuotientAddGroup.induction_on with
    | H v =>
      show QuotientAddGroup.map _ _ _ _ (v : R ⧸ A u k) =
        QuotientAddGroup.map _ _ _ _ (QuotientAddGroup.map _ _ _ _ (v : R ⧸ A u k))
      rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk]
      show (((u (a * b) : R) * v : R) : R ⧸ A u k) = (((u a : R) * ((u b : R) * v) : R) : R ⧸ A u k)
      rw [map_mul, Units.val_mul, mul_assoc]

theorem act_mk (k : ℕ) (h : Q) (v : R) :
    @HSMul.hSMul Q (R ⧸ A u k) (R ⧸ A u k) (@instHSMul _ _ (act u k).toSMul) h (v : R ⧸ A u k) =
      (((u h : R) * v : R) : R ⧸ A u k) := by
  show QuotientAddGroup.map _ _ _ _ (v : R ⧸ A u k) = _
  rw [QuotientAddGroup.map_mk]
  rfl

theorem grow (p : ℕ) [Fact p.Prime] [Finite R] (hR : ∃ N, Nat.card R = p ^ N) [Finite Q]
    (hQ : IsPGroup p Q) (k : ℕ) (hk : A u k ≠ ⊤) : ∃ v, v ∈ A u (k + 1) ∧ v ∉ A u k := by
  let _ := act u k
  obtain ⟨N, hN⟩ := hR
  have hdvd : p ∣ Nat.card (R ⧸ A u k) := by
    have h1 : (A u k).index ∣ p ^ N := hN ▸ AddSubgroup.index_dvd_card (A u k)
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp h1
    have h2 : Nat.card (R ⧸ A u k) = (A u k).index := rfl
    rw [h2, ha]
    rcases a with _ | a
    · exact absurd (AddSubgroup.index_eq_one.mp (by rw [ha, pow_zero])) hk
    · exact dvd_pow_self p (Nat.succ_ne_zero a)
  have h0 : (0 : R ⧸ A u k) ∈ MulAction.fixedPoints Q (R ⧸ A u k) := fun h => by
    rw [← QuotientAddGroup.mk_zero, act_mk, mul_zero]
  obtain ⟨b, hb, hne⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hdvd h0
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
  refine ⟨v, (mem_succ u).mpr fun q => ?_, fun hv => hne ?_⟩
  · have := hb q
    rw [act_mk, QuotientAddGroup.eq_iff_sub_mem] at this
    exact this
  · exact ((QuotientAddGroup.eq_zero_iff v).mpr hv).symm

theorem top (p : ℕ) [Fact p.Prime] [Finite R] (hR : ∃ N, Nat.card R = p ^ N) [Finite Q]
    (hQ : IsPGroup p Q) : A u (Nat.card R) = ⊤ := by
  have key : ∀ k, A u k = ⊤ ∨ k + 1 ≤ (A u k : Set R).ncard := by
    intro k
    induction k with
    | zero =>
      right; rw [A_zero, AddSubgroup.coe_bot, Set.ncard_singleton]
    | succ k ih =>
      by_cases hk : A u k = ⊤
      · left; exact eq_top_iff.mpr (hk ▸ mono u k)
      · right
        obtain ⟨v, hv1, hv2⟩ := grow u p hR hQ k hk
        have hlt : (A u k : Set R) ⊂ (A u (k + 1) : Set R) :=
          Set.ssubset_iff_subset_ne.mpr ⟨mono u k, fun he => hv2 (by rw [← SetLike.mem_coe, he]; exact hv1)⟩
        have := Set.ncard_lt_ncard hlt
        rcases ih with ih | ih
        · exact absurd ih hk
        · omega
  rcases key (Nat.card R) with h | h
  · exact h
  · exfalso
    have := Set.ncard_le_ncard (Set.subset_univ (A u (Nat.card R) : Set R))
    rw [Set.ncard_univ] at this
    omega

theorem nil (p : ℕ) [Fact p.Prime] [Finite R] (hR : ∃ N, Nat.card R = p ^ N) [Finite Q]
    (hQ : IsPGroup p Q) : ∃ M, ∀ l : List Q, M ≤ l.length →
      (l.map fun q => (u q : R) - 1).prod = 0 := by
  refine ⟨Nat.card R, fun l hl => ?_⟩
  have h1 : (1 : R) ∈ A u (l.length + 0) := by
    have ht : A u l.length = ⊤ := eq_top_iff.mpr (by rw [← top u p hR hQ]; exact mono' u hl)
    rw [Nat.add_zero, ht]; trivial
  have := prod_mem u l 0 1 h1
  rw [A_zero, AddSubgroup.mem_bot, mul_one] at this
  exact this

end PGroupAugmentationNilpotent

end MagnusFiltration
end PadicSections
