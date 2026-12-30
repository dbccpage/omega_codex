import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.RootsOfUnitySums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.M.RootsOfUnityCharSum

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

abbrev HfS (K : Type) [Field K] (M : ℕ) : Finset (Fin (M + 1) → K) :=
  (Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₂ K (M + 1))).filter (fun ξ => ∏ k, ξ k = 1)

abbrev fc {s : ℕ} (F : (Fin s → K) → K) (ξ : Fin s → K) (Q : ℕ) : ℕ :=
  Nat.card {x : Fin s → K // x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i}

theorem pow_eq_one_and_prod_eq_one_of_mem {ξ : Fin (M + 1) → K} (hξ : ξ ∈ HfS K M) :
    (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1 := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hξ
  exact ⟨fun k => (mem_rootsOfUnityFinset (Nat.succ_pos M)).1 (Fintype.mem_piFinset.1 h1 k), h2⟩

theorem hsum (hQ : 1 < Q) {ξ : Fin (M + 1) → K} (hξ : ξ ∈ HfS K M) :
    ∑ s ∈ RootsOfUnityFinset₂ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₂ K ((Q - 1) * (M + 1)))),
        (if x ≠ 0 ∧ ∀ i, x i ^ Q = ξ i * x i then WeightedFibreMembershipCount ρ Q M x else 0) := by
  have h1 : ∀ s ∈ RootsOfUnityFinset₂ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₂ K ((Q - 1) * (M + 1)))),
        ρ s * (if x ≠ 0 ∧ DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1 x = 0 ∧
          ∀ i, x i ^ Q = ξ i * x i then 1 else 0) := by
    intro s _
    rw [fc, card_eq hQ (Nat.succ_pos M) (pow_eq_one_and_prod_eq_one_of_mem hξ).1, Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases c : x ≠ 0 ∧ ∀ i, x i ^ Q = ξ i * x i
  · rw [if_pos c]
    unfold WeightedFibreMembershipCount
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases d : DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1 x = 0
    · rw [if_pos ⟨c.1, d, c.2⟩, if_pos d, mul_one]
    · rw [if_neg (fun e => d e.2.1), if_neg d, mul_zero]
  · rw [if_neg c]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg (fun e => c ⟨e.1, e.2.2⟩), mul_zero]

variable [IsAlgClosed K]

theorem twistedCount_eq_inv_mul_sum (hN : ((M + 1 : ℕ) : K) ≠ 0) (t : K → E) (L : Fin (M + 1) → ℕ)
    (F : (Fin (M + 1) → K) → K) :
    tcA t F {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ((((M + 1) ^ M : ℕ) : E) * ((Q : E) - 1))⁻¹ *
        ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ * (fc F ξ Q : E) := by
  have hH : {ξ : Fin (M + 1) → K | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} = ↑(HfS K M) := by
    ext ξ
    simp [mem_rootsOfUnityFinset (Nat.succ_pos M)]
  have hcard : Nat.card ↑(↑(HfS K M) : Set (Fin (M + 1) → K)) = (M + 1) ^ M := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_Hf hN
  unfold tcA
  rw [hH, finsum_mem_coe_finset, hcard]

variable [CharZero E]

theorem dwork_count_closed_form (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hN : ((M + 1 : ℕ) : K) ≠ 0) (hQE : (Q : E) - 1 ≠ 0) (hodd : Odd (M + 1)) (hNQ : (M + 1) ∣ Q - 1)
    (t : K → E) (L : Fin (M + 1) → ℕ) (hL : L 0 = 0) :
    ((Q : E) - 1) * ∑ s ∈ RootsOfUnityFinset₂ K (Q - 1), ρ s * tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₂ K (Q - 1)), ∑ z ∈ RootsOfUnityFinset₂ K (Q - 1),
        DworkSideSummand ρ (fun y => t (y ^ ((Q - 1) / (M + 1)))) L z y := by
  have hNE : ((M + 1 : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)
  have hNM : (((M + 1) ^ M : ℕ) : E) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hNE
  have e1 : ∑ s ∈ RootsOfUnityFinset₂ K (Q - 1), ρ s * tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ((((M + 1) ^ M : ℕ) : E) * ((Q : E) - 1))⁻¹ * ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ *
        ∑ s ∈ RootsOfUnityFinset₂ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) := by
    rw [← sum_mul_mul_sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [twistedCount_eq_inv_mul_sum hN]
  have e2 : ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ *
        ∑ s ∈ RootsOfUnityFinset₂ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) =
      ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ *
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₂ K ((Q - 1) * (M + 1))),
        (if ∀ i, x i ^ Q = ξ i * x i then ρ (x 0 ^ (M + 1) * DworkPartialForm M x) else 0) :=
    Finset.sum_congr rfl fun ξ hξ => by
      rw [hsum hQ hξ, twisted_count_eq_sum_roots_of_unity R hQ hadd hodd (pow_eq_one_and_prod_eq_one_of_mem hξ).1 (pow_eq_one_and_prod_eq_one_of_mem hξ).2]
  rw [e1, e2, main2 hQ t L, main3 R hQ hadd hN hodd hNQ t L hL]
  field_simp
end
end DworkFamily.M.RootsOfUnityCharSum
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.M.RootsOfUnityCharSum

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

theorem inner (R : Rho ρ Q h) (hQ : 1 < Q) {c : K} (hc : c ^ Q = c) (f : K → E) (P : E)
    (hf : ∀ b, f b = ρ b * P) :
    ∑ b ∈ RootsOfUnityFinset₂ K (Q - 1), (if b = c then f b else 0) = ρ c * P := by
  by_cases h0 : c = 0
  · subst h0
    rw [R.zero, zero_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg ((mem_rootsOfUnityFinset_sub_one_iff hQ).1 hb).1]
  · rw [Finset.sum_eq_single_of_mem c ((mem_rootsOfUnityFinset_sub_one_iff hQ).2 ⟨h0, hc⟩)]
    · rw [if_pos rfl, hf]
    · intro b _ hb
      rw [if_neg hb]

theorem stepA (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (chi c1 : K → E) (a : Fin (M + 1 + 1) → ℕ) (L : Fin (M + 1) → ℕ)
    (hlast : ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (chi y ^ a (Fin.last (M + 1)))⁻¹ = ρ y)
    (h0 : ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (chi y ^ a 0)⁻¹ = ρ y)
    (hk : ∀ k : Fin M, ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (chi y ^ a k.succ.castSucc)⁻¹ =
      ρ y * (c1 y ^ L k.succ)⁻¹)
    {v : K} (hv : v ∈ RootsOfUnityFinset₂ K (Q - 1)) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₂ K (Q - 1)),
      (if ∑ i, (Fin.snoc (α := fun _ => K) u v : Fin (M + 1 + 1) → K) i = 0 then
        ∏ i, (chi ((Fin.snoc (α := fun _ => K) u v : Fin (M + 1 + 1) → K) i) ^ a i)⁻¹ else 0) =
    ∑ y ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₂ K (Q - 1)),
      ρ v * ρ (-v - ∑ k, y k) * ∏ k, (ρ (y k) * (c1 (y k) ^ L k.succ)⁻¹) := by
  rw [sum_pi_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' := Fintype.mem_piFinset.1 hy
  have hvQ := ((mem_rootsOfUnityFinset_sub_one_iff hQ).1 hv).2
  have hS : (∑ k, y k) ^ Q = ∑ k, y k :=
    sum_pow_eq_self_of_add_pow hQ hadd _ _ fun k _ => ((mem_rootsOfUnityFinset_sub_one_iff hQ).1 (hy' k)).2
  have hc : (-v - ∑ k, y k) ^ Q = -v - ∑ k, y k :=
    sub_pow_eq_self_of_add_pow hQ hadd (neg_pow_eq_self_of_add_pow hQ hadd hvQ) hS
  have hsum : ∀ b : K, ∑ i, (Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
      Fin (M + 1 + 1) → K) i = b + ∑ k, y k + v := by
    intro b
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hprod : ∀ b ∈ RootsOfUnityFinset₂ K (Q - 1),
      ∏ i, (chi ((Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
        Fin (M + 1 + 1) → K) i) ^ a i)⁻¹ =
      ρ b * (ρ v * ∏ k, (ρ (y k) * (c1 (y k) ^ L k.succ)⁻¹)) := by
    intro b hb
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero]
    rw [h0 b hb, hlast v hv, Finset.prod_congr rfl (fun k _ => hk k _ (hy' k))]
    ring
  have e : ∀ b ∈ RootsOfUnityFinset₂ K (Q - 1),
      (if ∑ i, (Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
        Fin (M + 1 + 1) → K) i = 0 then
        ∏ i, (chi ((Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
          Fin (M + 1 + 1) → K) i) ^ a i)⁻¹ else 0) =
      if b = -v - ∑ k, y k then ρ b * (ρ v * ∏ k, (ρ (y k) * (c1 (y k) ^ L k.succ)⁻¹)) else 0 := by
    intro b hb
    have hiff : b + ∑ k, y k + v = 0 ↔ b = -v - ∑ k, y k := by
      constructor
      · intro hh
        linear_combination hh
      · intro hh
        rw [hh]
        ring
    rw [hsum, hprod b hb]
    simp only [hiff]
  rw [Finset.sum_congr rfl e, inner R hQ hc _ _ (fun _ => rfl)]
  ring

theorem connect [CharZero E] [IsAlgClosed K] (R : Rho ρ Q h) (hQ : 1 < Q)
    (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hN : ((M + 1 : ℕ) : K) ≠ 0)
    (chi c1 : K → E) (a : Fin (M + 1 + 1) → ℕ) (L : Fin (M + 1) → ℕ)
    (hlast : ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (chi y ^ a (Fin.last (M + 1)))⁻¹ = ρ y)
    (h0 : ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (chi y ^ a 0)⁻¹ = ρ y)
    (hk : ∀ k : Fin M, ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (chi y ^ a k.succ.castSucc)⁻¹ =
      ρ y * (c1 y ^ L k.succ)⁻¹) :
    ∑ y ∈ Fintype.piFinset (fun _ : Fin (M + 1 + 1) => RootsOfUnityFinset₂ K (Q - 1)),
      (if ∑ i, y i = 0 then ∏ i, (chi (y i) ^ a i)⁻¹ else 0) =
    ρ (-((M + 1 : ℕ) : K)) * ∑ y ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₂ K (Q - 1)),
      ∑ z ∈ RootsOfUnityFinset₂ K (Q - 1), DworkSideSummand ρ c1 L z y := by
  rw [sum_pi_snoc, Finset.sum_congr rfl
    (fun v hv => stepA R hQ hadd chi c1 a L hlast h0 hk hv), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  set e : K := -((M + 1 : ℕ) : K) with he
  have he0 : e ≠ 0 := neg_ne_zero.2 hN
  have heQ : e ^ Q = e := neg_pow_eq_self_of_add_pow hQ hadd (natCast_pow_eq_self_of_add_pow hQ hadd _)
  have hinvQ : e⁻¹ ^ Q = e⁻¹ := by rw [inv_pow, heQ]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun v => e⁻¹ * v) (fun z => e * z) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have := (mem_rootsOfUnityFinset_sub_one_iff hQ).1 hv
    exact (mem_rootsOfUnityFinset_sub_one_iff hQ).2 ⟨mul_ne_zero (inv_ne_zero he0) this.1, by rw [mul_pow, hinvQ, this.2]⟩
  · intro z hz
    have := (mem_rootsOfUnityFinset_sub_one_iff hQ).1 hz
    exact (mem_rootsOfUnityFinset_sub_one_iff hQ).2 ⟨mul_ne_zero he0 this.1, by rw [mul_pow, heQ, this.2]⟩
  · intro v _
    field_simp
  · intro z _
    field_simp
  · intro v hv
    have hvF := (mem_rootsOfUnityFinset_sub_one_iff hQ).1 hv
    have e1 : v = e * (e⁻¹ * v) := by field_simp
    have e2 : -v = -(e * (e⁻¹ * v)) := by rw [← e1]
    have e3 : ((M + 1 : ℕ) : K) * (e⁻¹ * v) = -v := by
      rw [e2, he]
      ring
    unfold DworkSideSummand
    rw [e3]
    conv_lhs => rw [e1]
    rw [R.mul _ _ heQ (by rw [mul_pow, hinvQ, hvF.2]), ← e1]
    ring
end
end DworkFamily.M.RootsOfUnityCharSum
end
end
section

open scoped Classical
open Polynomial Finset CharactersWithLocalConditions AutomorphyLiftingStatement NumberField DworkFamily.M

noncomputable section
namespace DworkFamily.M.RootsOfUnityCharSum

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

theorem dwork_jacobi_count_identity [CharZero E] [IsAlgClosed K] (R : Rho ρ Q h) (hQ : 1 < Q)
    (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hN : ((M + 1 : ℕ) : K) ≠ 0) (h2 : ((2 * (M + 1) : ℕ) : K) ≠ 0) (hodd : Odd (M + 1))
    (hD : 2 * (M + 1) ∣ Q - 1) (T t : K → E) (L : Fin (M + 1) → ℕ) (hL : L 0 = 0)
    (a : Fin (M + 1 + 1) → ℕ) (ha : ∀ i, ∑ ξ ∈ RootsOfUnityFinset₂ K (2 * (M + 1)), (T ξ ^ a i)⁻¹ = 0)
    (hlast : ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (T (y ^ ((Q - 1) / (2 * (M + 1)))) ^ a (Fin.last (M + 1)))⁻¹ = ρ y)
    (h0 : ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1), (T (y ^ ((Q - 1) / (2 * (M + 1)))) ^ a 0)⁻¹ = ρ y)
    (hk : ∀ k : Fin M, ∀ y ∈ RootsOfUnityFinset₂ K (Q - 1),
      (T (y ^ ((Q - 1) / (2 * (M + 1)))) ^ a k.succ.castSucc)⁻¹ =
      ρ y * (t (y ^ ((Q - 1) / (M + 1))) ^ L k.succ)⁻¹) :
    ∑ s ∈ RootsOfUnityFinset₂ K (Q - 1), ρ s * tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ρ (-((M + 1 : ℕ) : K)) * tcA T (DworkFamily.fer (2 * (M + 1)) (M + 1 + 1))
        {ξ | ∀ i, ξ i ^ (2 * (M + 1)) = 1} a Q := by
  have hQE : (Q : E) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hQ.ne')
  have hNQ : (M + 1) ∣ Q - 1 := (Dvd.intro_left 2 rfl).trans hD
  have h2E : ((2 * (M + 1) : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have j := jacobi_count_closed_form (E := E) hQ (Nat.succ_pos (M + 1)) h2 hD h2E hQE T a ha
  have s := dwork_count_closed_form R hQ hadd hN hQE hodd hNQ t L hL
  have c := connect R hQ hadd hN (fun y => T (y ^ ((Q - 1) / (2 * (M + 1)))))
    (fun y => t (y ^ ((Q - 1) / (M + 1)))) a L hlast h0 hk
  have jc := j.trans c
  have he : -((M + 1 : ℕ) : K) ∈ RootsOfUnityFinset₂ K (Q - 1) :=
    (mem_rootsOfUnityFinset_sub_one_iff hQ).2 ⟨neg_ne_zero.2 hN, neg_pow_eq_self_of_add_pow hQ hadd (natCast_pow_eq_self_of_add_pow hQ hadd _)⟩
  have hsq := R.sq _ he
  refine mul_left_cancel₀ hQE ?_
  rw [s, mul_left_comm, jc, ← mul_assoc, hsq, one_mul]
end

section conc
open DworkFamily.M.FiniteSubfieldCharSum

theorem roots_eq_rootsOfUnityFinset {k : Type} [Field k] {n : ℕ} (hn : 0 < n) : rt k n = RootsOfUnityFinset₂ k n := by
  ext x
  rw [mem_rootsFinset hn, mem_rootsOfUnityFinset hn]

variable (P : Ideal Zb)

theorem not_mem_of_mul {N : ℕ} (h : ((2 * N : ℕ) : Zb) ∉ P) : (N : Zb) ∉ P ∧ (2 : Zb) ∉ P := by
  constructor
  · intro c
    apply h
    rw [Nat.cast_mul]
    exact P.mul_mem_left _ c
  · intro c
    apply h
    rw [Nat.cast_mul]
    exact P.mul_mem_right _ (by simpa using c)

variable [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field

theorem teichmuller_sq {N : ℕ} (h : ((2 * N : ℕ) : Zb) ∉ P) {ξ : Zb ⧸ P} (hξ : ξ ^ (2 * N) = 1) :
    tch N P (ξ ^ 2) = tch (2 * N) P ξ ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := lift P h hξ
  rw [teichmuller_mk_eq P h hz, ← map_pow, teichmuller_mk_eq P (not_mem_of_mul P h).1 (by rw [← pow_mul]; exact hz)]
  exact map_pow (algebraMap Zb Qb) z 2

theorem teichmuller_two_pow {N : ℕ} (h : ((2 * N : ℕ) : Zb) ∉ P) {ξ : Zb ⧸ P} (hξ : ξ ^ (2 * N) = 1) :
    tch 2 P (ξ ^ N) = tch (2 * N) P ξ ^ N := by
  obtain ⟨z, hz, rfl⟩ := lift P h hξ
  have h2 : ((2 : ℕ) : Zb) ∉ P := by simpa using (not_mem_of_mul P h).2
  rw [teichmuller_mk_eq P h hz, ← map_pow,
    teichmuller_mk_eq P h2 (by rw [← pow_mul, mul_comm]; exact hz)]
  exact map_pow (algebraMap Zb Qb) z N

theorem teichmuller_zero₂ {m : ℕ} (hm : 0 < m) : tch m P 0 = 0 := by
  unfold tch
  rw [dif_neg]
  rintro ⟨z, hz, h0⟩
  have := congrArg (Ideal.Quotient.mk P) hz
  rw [map_pow, h0, zero_pow hm.ne', map_one] at this
  exact zero_ne_one this

variable {P}

theorem chr_eq {N Q : ℕ} (hN : 0 < N) (hs : Std (2 * N) P Q) {y : Zb ⧸ P} (hy : y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1)) :
    chr 2 P Q y = tch (2 * N) P (y ^ ((Q - 1) / (2 * N))) ^ N := by
  have D := dat P (m := 2 * N) (by omega) hs
  have hd : (y ^ ((Q - 1) / (2 * N))) ^ (2 * N) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel D.dvd]
    exact (mem_rootsOfUnityFinset D.Q0).1 hy
  obtain ⟨e, he⟩ := D.dvd
  have q1 : (Q - 1) / (2 * N) = e := by
    rw [he]
    exact Nat.mul_div_cancel_left e (by omega)
  have q2 : (Q - 1) / 2 = e * N := by
    rw [he, mul_assoc, mul_comm e N, ← mul_assoc, mul_comm 2 N, mul_assoc, mul_comm N,
      mul_assoc, mul_comm e, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  rw [← teichmuller_two_pow P hs.2.1 hd, q1, ← pow_mul, ← q2]
  rfl

theorem teichmuller_pow_div_eq_sq {N Q : ℕ} (hN : 0 < N) (hs : Std (2 * N) P Q) {y : Zb ⧸ P} (hy : y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1)) :
    tch N P (y ^ ((Q - 1) / N)) = tch (2 * N) P (y ^ ((Q - 1) / (2 * N))) ^ 2 := by
  have D := dat P (m := 2 * N) (by omega) hs
  have hd : (y ^ ((Q - 1) / (2 * N))) ^ (2 * N) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel D.dvd]
    exact (mem_rootsOfUnityFinset D.Q0).1 hy
  obtain ⟨e, he⟩ := D.dvd
  have q1 : (Q - 1) / (2 * N) = e := by
    rw [he]
    exact Nat.mul_div_cancel_left e (by omega)
  have q2 : (Q - 1) / N = e * 2 := by
    rw [he, show 2 * N * e = N * (e * 2) by ring]
    exact Nat.mul_div_cancel_left _ hN
  rw [← teichmuller_sq P hs.2.1 hd, q1, q2, pow_mul]

theorem rho_ex {N Q : ℕ} (hN : 0 < N) (hs : Std (2 * N) P Q) :
    ∃ h : Zb ⧸ P, Rho (K := Zb ⧸ P) (E := Qb) (chr 2 P Q) Q h := by
  have D := dat P (m := 2 * N) (by omega) hs
  have hQ := D.hQ
  have hQ0 := D.Q0
  have hpos2 : 0 < Q - 1 := hQ0
  have hchr : ∀ y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1), chr 2 P Q y = chi (2 * N) Q (tch (2 * N) P) y ^ N :=
    fun y hy => chr_eq hN hs hy
  have hr : ∀ y, y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1) → y ∈ rt (Zb ⧸ P) (Q - 1) := fun y hy => by
    rw [roots_eq_rootsOfUnityFinset hpos2]
    exact hy
  have h0 : chr 2 P Q (0 : Zb ⧸ P) = 0 := by
    have : 0 < (Q - 1) / 2 := by
      obtain ⟨e, he⟩ := D.dvd
      have : 2 ∣ Q - 1 := ⟨N * e, by rw [he, mul_assoc]⟩
      exact Nat.div_pos (Nat.le_of_dvd hQ0 this) (by omega)
    unfold chr
    rw [zero_pow this.ne', teichmuller_zero₂ P (by omega)]
  have hdv : 2 ∣ Q - 1 := (Dvd.intro _ rfl : 2 ∣ 2 * N).trans D.dvd
  have hb : 0 < (Q - 1) / 2 := Nat.div_pos (Nat.le_of_dvd hQ0 hdv) (by omega)
  obtain ⟨g, hg, hg1⟩ := exists_pow_ne (k := Zb ⧸ P) D.cQ hb (Nat.div_lt_self hQ0 (by omega))
  have hg' : g ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1) := by
    rw [← roots_eq_rootsOfUnityFinset hpos2]
    exact hg
  refine ⟨g, h0, ?_, ?_, hg', ?_⟩
  · intro a b ha hb'
    by_cases a0 : a = 0
    · rw [a0, zero_mul, h0, zero_mul]
    by_cases b0 : b = 0
    · rw [b0, mul_zero, h0, mul_zero]
    have ha' := (mem_rootsOfUnityFinset_sub_one_iff hQ).2 ⟨a0, ha⟩
    have hb'' := (mem_rootsOfUnityFinset_sub_one_iff hQ).2 ⟨b0, hb'⟩
    have hab : a * b ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1) := (mem_rootsOfUnityFinset_sub_one_iff hQ).2 ⟨mul_ne_zero a0 b0, by rw [mul_pow, ha, hb']⟩
    rw [hchr _ hab, hchr _ ha', hchr _ hb'', D.chi_mul (hr _ ha') (hr _ hb''), mul_pow]
  · intro a ha
    rw [hchr _ ha, ← pow_add, ← two_mul]
    exact D.chi_pow (hr _ ha)
  · have hc := hchr g hg'
    have hm1 := D.d_mem hg
    have hm2 := D.pow_mem hm1 N
    set ξ := g ^ ((Q - 1) / (2 * N)) with hξ
    have hne : ξ ^ N ≠ 1 := by
      rw [hξ, ← pow_mul]
      have : (Q - 1) / (2 * N) * N = (Q - 1) / 2 := by
        obtain ⟨e, he⟩ := D.dvd
        rw [he, Nat.mul_div_cancel_left e (by omega), show 2 * N * e = 2 * (e * N) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [this]
      exact hg1
    have e1 : chi (2 * N) Q (tch (2 * N) P) g ^ N = tch (2 * N) P (ξ ^ N) := (D.t_pow hm1 N).symm
    have e2 : tch (2 * N) P (ξ ^ N) ≠ 1 := fun c => hne (D.eqOneOfMapEqOne _ hm2 c)
    have e3 : tch (2 * N) P (ξ ^ N) ^ 2 = 1 := by
      rw [D.t_pow hm1 N, ← pow_mul, mul_comm N 2]
      exact D.powEqOneOnRoots _ hm1
    rw [hc, e1]
    have e4 : (tch (2 * N) P (ξ ^ N) - 1) * (tch (2 * N) P (ξ ^ N) + 1) = 0 := by
      linear_combination e3
    rcases mul_eq_zero.1 e4 with h | h
    · exact absurd (sub_eq_zero.1 h) e2
    · exact eq_neg_of_add_eq_zero_left h

end conc
end DworkFamily.M.RootsOfUnityCharSum
end
end
section

open scoped Classical
open Polynomial Finset CharactersWithLocalConditions AutomorphyLiftingStatement NumberField DworkFamily.M DworkFamily.M.FiniteSubfieldCharSum

noncomputable section
namespace DworkFamily.M.RootsOfUnityCharSum

section
variable {P : Ideal Zb} [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field

theorem label_zero_val {N n u : ℕ} : (DworkFamily.lab (N + 1) n u ((0 : ℕ) : ZMod (N + 1))).val = 0 := by
  simp [DworkFamily.lab]

theorem core {M n u Q : ℕ} (hp : DworkFamily.Par (M + 1) n u) (hs : Std (2 * (M + 1)) P Q) :
    ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * DworkFamily.cnt (M + 1) n u P (s ^ (Q - 2)) 1 Q =
      chr 2 P Q (-(((M + 1 : ℕ) : Zb ⧸ P))) * DworkFamily.fermatJacobiTwistedCount (2 * (M + 1)) (M + 1 + 1)
        (fun i : Fin (M + 1 + 1) => 1 * if i.val < M + 1 then
          2 * ((DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1)))
          else -((M + 1 : ℕ) : ZMod (2 * (M + 1)))) P Q := by
  have hNpos : 0 < M + 1 := Nat.succ_pos M
  have D := dat P (m := 2 * (M + 1)) (by omega) hs
  have : IsAlgClosed (Zb ⧸ P) := algClosed P
  have hQ := D.hQ
  have hQ0 := D.Q0
  obtain ⟨g, R⟩ := rho_ex hNpos hs
  have hmP := hs.2.1
  have hNP := (not_mem_of_mul P hmP).1
  have hN : ((M + 1 : ℕ) : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hNP
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h
  have h2 : ((2 * (M + 1) : ℕ) : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hmP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h
  have hne : NeZero (2 * (M + 1)) := ⟨by omega⟩
  set A : Fin (M + 1 + 1) → ZMod (2 * (M + 1)) := fun i => 1 * if i.val < M + 1 then
          2 * ((DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1)))
          else -((M + 1 : ℕ) : ZMod (2 * (M + 1))) with hAdef
  set r : Fin (M + 1 + 1) → ℕ := fun i => if i.val < M + 1 then
    2 * (DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val + (M + 1) else M + 1 with hrdef
  have hA : ∀ i, A i = (r i : ZMod (2 * (M + 1))) := by
    intro i
    simp only [hAdef, hrdef, one_mul]
    by_cases c : i.val < M + 1
    · simp only [if_pos c]
      push_cast
      rfl
    · simp only [if_neg c]
      have : ((M + 1 : ℕ) : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1))) = 0 := by
        rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left this).symm
  have hodd : ∀ i, Odd (r i) := by
    intro i
    simp only [hrdef]
    split_ifs
    · exact (even_two_mul _).add_odd hp.odd
    · exact hp.odd
  have aval : ∀ i, (A i).val = r i % (2 * (M + 1)) := fun i => by rw [hA, ZMod.val_natCast]
  have apos : ∀ i, 0 < (A i).val := by
    intro i
    rw [aval]
    refine Nat.pos_of_ne_zero fun c => ?_
    have h1 : 2 ∣ r i := (Dvd.intro _ rfl : 2 ∣ 2 * (M + 1)).trans (Nat.dvd_of_mod_eq_zero c)
    exact (hodd i).not_two_dvd_nat h1
  have alt : ∀ i, (A i).val < 2 * (M + 1) := fun i => ZMod.val_lt _
  have hpv : ∀ (c : Qb), c ^ (2 * (M + 1)) = 1 → ∀ i, c ^ (A i).val = c ^ r i := by
    intro c hc i
    rw [aval]
    conv_rhs => rw [← Nat.div_add_mod (r i) (2 * (M + 1))]
    rw [pow_add, pow_mul, hc, one_pow, one_mul]
  have hr : ∀ y, y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1) → y ∈ rt (Zb ⧸ P) (Q - 1) := fun y hy => by
    rw [roots_eq_rootsOfUnityFinset hQ0]
    exact hy
  have hc1 : ∀ y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1),
      tch (2 * (M + 1)) P (y ^ ((Q - 1) / (2 * (M + 1)))) ^ (2 * (M + 1)) = 1 :=
    fun y hy => D.chi_pow (hr y hy)
  have hinv : ∀ y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1),
      (tch (2 * (M + 1)) P (y ^ ((Q - 1) / (2 * (M + 1)))) ^ (M + 1))⁻¹ = chr 2 P Q y := by
    intro y hy
    rw [← chr_eq hNpos hs hy]
    exact inv_eq_of_mul_eq_one_left (R.sq y hy)
  have main := dwork_jacobi_count_identity (M := M) (K := Zb ⧸ P) (E := Qb) R hQ D.add hN h2 hp.odd D.dvd
    (tch (2 * (M + 1)) P) (tch (M + 1) P) (DworkFamily.labelNat (M + 1) n u)
    (by simp only [DworkFamily.labelNat]; exact label_zero_val)
    (fun i => (A i).val)
    (fun i => by
      rw [← roots_eq_rootsOfUnityFinset (by omega)]
      exact D.sum_t (apos i) (alt i))
    (fun y hy => by
      rw [hpv _ (hc1 y hy)]
      simp only [hrdef, Fin.val_last, lt_irrefl, if_false]
      exact hinv y hy)
    (fun y hy => by
      rw [hpv _ (hc1 y hy)]
      have : r 0 = M + 1 := by
        simp only [hrdef, Fin.val_zero, hNpos, if_true, label_zero_val]
        omega
      rw [this]
      exact hinv y hy)
    (fun k y hy => by
      rw [hpv _ (hc1 y hy)]
      have : r k.succ.castSucc = 2 * DworkFamily.labelNat (M + 1) n u k.succ + (M + 1) := by
        have hlt : k.succ.castSucc.val < M + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        simp only [hrdef, if_pos hlt, DworkFamily.labelNat]
        rfl
      rw [this, teichmuller_pow_div_eq_sq hNpos hs hy, pow_add, pow_mul, mul_inv, hinv y hy, mul_comm])
  have hF : FQx P Q = ↑(RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1)) := by
    ext x
    simp only [FQx, Set.mem_ofPred_eq, Finset.mem_coe, mem_rootsOfUnityFinset_sub_one_iff hQ]
    exact and_comm
  rw [hF, finsum_mem_coe_finset]
  exact main
end

end DworkFamily.M.RootsOfUnityCharSum

namespace DworkFamily.M

theorem sumC : QuadraticWeightedCountSumJacobi := by
  intro N n u hp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hp.three; omega⟩
  refine ⟨1, -((M + 1 : ℕ) : ℤ), 1, Or.inl rfl, fun P Q hs => ?_⟩
  have : P.IsMaximal := hs.1
  have hc : (((-((M + 1 : ℕ) : ℤ) : ℤ)) : Zb ⧸ P) = -(((M + 1 : ℕ) : Zb ⧸ P)) := by
    push_cast
    rfl
  rw [hc]
  simp only [Units.val_one, Int.cast_one, one_mul]
  exact (RootsOfUnityCharSum.core hp hs).trans (by simp only [one_mul])

end DworkFamily.M

end
end
