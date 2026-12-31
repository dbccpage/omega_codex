module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Projective.Charts
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section

namespace AbcNumberFields.Projective

open MvPolynomial Cardinal

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem prod_mem_piece {y : ι → K} {κ : Type} (s : Finset κ) (u : κ → K) (n : κ → ℕ)
    (hu : ∀ i ∈ s, u i ∈ piece B y (n i)) : ∏ i ∈ s, u i ∈ piece B y (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    unfold piece
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_piece (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem pow_mem_piece_mul {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ piece B y m) (k : ℕ) :
    s ^ k ∈ piece B y (m * k) := by
  unfold piece at hs ⊢
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ hs k

theorem trdeg_chart_le [FaithfulSMul B K] {y : ι → K} (hy : ∀ a, y a ≠ 0) {C : ℕ}
    (h : ∀ m, 0 < m → Module.rank B (piece B y m) ≤ (C * m ^ g : ℕ)) (c : ι) :
    Algebra.trdeg B (chart B y c) ≤ g := by
  have hinj := FaithfulSMul.algebraMap_injective B K
  have : Nontrivial B := (algebraMap B K).domain_nontrivial
  have : FaithfulSMul B (chart B y c) := by
    refine (faithfulSMul_iff_algebraMap_injective B (chart B y c)).2 fun a b hab => hinj ?_
    simpa using congrArg Subtype.val hab
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis'.{0} B (chart B y c)
  rw [← hx.cardinalMk_eq_trdeg]
  by_contra hlt
  rw [not_le] at hlt
  have hle : #(Fin (g + 1)) ≤ #κ := by
    rw [Cardinal.mk_fin, Nat.cast_succ, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
  let t : Fin (g + 1) → K := fun i => (x (f i) : K)
  have hti : AlgebraicIndependent B t :=
    (hx.1.comp f f.injective).map' (f := (chart B y c).val) Subtype.val_injective
  have hmem : ∀ i, t i ∈ chart B y c := fun i => (x (f i)).2
  choose Nf hNf using fun i => exists_mul_pow_mem_piece hy (hmem i)
  obtain ⟨N, hN1, hNi⟩ : ∃ N, 1 ≤ N ∧ ∀ i, t i * y c ^ N ∈ piece B y N :=
    ⟨1 + ∑ i, Nf i, le_add_right le_rfl, fun i => hNf i _
      (le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (Nf j)) (Finset.mem_univ i)))⟩
  obtain ⟨A, hA⟩ : ∃ A, A = C * (N * (g + 1)) ^ g := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = A + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N * (g + 1) * d := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos hN1 (Nat.succ_pos g)) (by omega)
  let φ : (Fin (g + 1) → Fin d) → Fin (g + 1) →₀ ℕ :=
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  have hφ : Function.Injective φ := by
    intro e e' he
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have hval : ∀ e, aeval t (monomial (φ e) (1 : B)) = ∏ i, t i ^ (e i : ℕ) := by
    intro e
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have exists_opens_agree_mem : ∀ e, aeval t (monomial (φ e) (1 : B)) * y c ^ M ∈ piece B y M := by
    intro e
    have hS : N * ∑ i, (e i : ℕ) ≤ M := by
      rw [hM, mul_assoc]
      refine Nat.mul_le_mul_left N ?_
      calc ∑ i, (e i : ℕ) ≤ ∑ _i : Fin (g + 1), d := Finset.sum_le_sum fun i _ => (e i).isLt.le
        _ = (g + 1) * d := by simp
    have hprod : ∏ i, (t i * y c ^ N) ^ (e i : ℕ) ∈ piece B y (N * ∑ i, (e i : ℕ)) := by
      rw [Finset.mul_sum]
      exact prod_mem_piece _ _ _ fun i _ => pow_mem_piece_mul (hNi i) _
    have heq : aeval t (monomial (φ e) (1 : B)) * y c ^ M =
        (∏ i, (t i * y c ^ N) ^ (e i : ℕ)) * y c ^ (M - N * ∑ i, (e i : ℕ)) := by
      rw [hval]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, mul_assoc, ← pow_add, Nat.add_sub_cancel' hS]
    rw [heq]
    have := mul_mem_piece hprod (pow_mem_piece (B := B) y c (M - N * ∑ i, (e i : ℕ)))
    rwa [Nat.add_sub_cancel' hS] at this
  have hli : LinearIndependent B fun e => aeval t (monomial (φ e) (1 : B)) * y c ^ M := by
    have h1 : LinearIndependent B fun e => (monomial (φ e) (1 : B) : MvPolynomial (Fin (g + 1)) B) := by
      have := (basisMonomials (Fin (g + 1)) B).linearIndependent.comp φ hφ
      rwa [coe_basisMonomials] at this
    have hker : LinearMap.ker ((LinearMap.mulRight B (y c ^ M)).comp (aeval t).toLinearMap) = ⊥ := by
      refine LinearMap.ker_eq_bot.2 fun p q hpq => hti ?_
      exact mul_right_cancel₀ (pow_ne_zero M (hy c)) hpq
    exact h1.map' _ hker
  let w : (Fin (g + 1) → Fin d) → piece B y M := fun e => ⟨_, exists_opens_agree_mem e⟩
  have hw : LinearIndependent B w := LinearIndependent.of_comp (piece B y M).subtype hli
  have hcard := hw.cardinal_le_rank.trans (h M hMpos)
  rw [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_le] at hcard
  have h2 : C * M ^ g = A * d ^ g := by
    rw [hM, hA, mul_pow]
    ring
  have h3 : d ^ (g + 1) = A * d ^ g + d ^ g := by
    rw [pow_succ, hd]
    ring
  have h4 : 0 < d ^ g := Nat.pow_pos (by omega)
  rw [h2, h3] at hcard
  omega

end AbcNumberFields.Projective
