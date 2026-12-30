import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open Module

variable {k H H' : Type*} [Field k] [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']

theorem finrank_inf_ker_add_finrank_map (V : Submodule k H) [FiniteDimensional k V] (f : H →ₗ[k] H') :
    finrank k ↥(V ⊓ LinearMap.ker f) + finrank k (V.map f) = finrank k V := by
  rw [← (f.domRestrict V).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, add_comm,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  rfl

theorem finrank_le_add_card_mul {ι : Type*} [Fintype ι] {V V' : Submodule k H} (B : Submodule k H')
    [FiniteDimensional k V] [FiniteDimensional k V'] [FiniteDimensional k B] (f : ι → H →ₗ[k] H')
    (hB : ∀ i, ∀ v ∈ V, f i v ∈ B) (h : ∀ v ∈ V, (∀ i, f i v = 0) → v ∈ V') :
    finrank k V ≤ finrank k V' + Fintype.card ι * finrank k B := by
  let F : V →ₗ[k] ι → B := .pi fun i => (f i).restrict (hB i)
  rw [← F.finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  refine add_le_add (Submodule.finrank_mono ?_) ((Submodule.finrank_le _).trans ?_)
  · rintro _ ⟨v, hv, rfl⟩
    exact h v v.2 fun i => congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 hv) i)
  · simp [finrank_pi_fintype]

theorem finrank_inf_ker_mul_le (V : Submodule k H) [FiniteDimensional k V] (f : End k H) {f' : End k H}
    (h : ∀ v ∈ V, f' v ∈ V) : finrank k ↥(V ⊓ LinearMap.ker (f * f')) ≤
      finrank k ↥(V ⊓ LinearMap.ker f) + finrank k ↥(V ⊓ LinearMap.ker f') := by
  rw [← finrank_inf_ker_add_finrank_map _ f', add_comm]
  refine add_le_add (Submodule.finrank_mono ?_) (Submodule.finrank_mono fun v hv => ⟨hv.1.1, hv.2⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨h v hv.1, hv.2⟩

theorem finrank_inf_ker_pow_le (V : Submodule k H) [FiniteDimensional k V] {f : End k H}
    (h : ∀ v ∈ V, f v ∈ V) (n : ℕ) :
    finrank k ↥(V ⊓ LinearMap.ker (f ^ n)) ≤ n * finrank k ↥(V ⊓ LinearMap.ker f) := by
  induction n with
  | zero => simp [End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (finrank_inf_ker_mul_le V _ h).trans (by omega)

variable [Finite k] {ι : Type*} [Finite ι]

theorem exists_forall_notMem {V : Submodule k H} [FiniteDimensional k V] (W : ι → Submodule k H)
    [∀ i, FiniteDimensional k (W i)] {t : ℕ} (hW : ∀ i, finrank k (W i) ≤ t)
    (h : Nat.card ι + t ≤ finrank k V) : ∃ v ∈ V, ∀ i, v ∉ W i := by
  by_contra! hc
  have := Fintype.ofFinite ι
  have (i : ι) : Finite (W i) := Module.finite_of_finite k
  have hk : 1 < Nat.card k := Finite.one_lt_card
  choose i hi using fun v : V => hc v v.2
  refine (Nat.card_le_card_of_injective (fun v : V => (⟨i v, v, hi v⟩ : Σ i, W i))
    fun v w e => Subtype.ext (congrArg (fun x : Σ i, W i => x.2.1) e)).not_gt ?_
  calc Nat.card (Σ i, W i) = ∑ i, Nat.card k ^ finrank k (W i) := by
        simp only [Nat.card_sigma, ← natCard_eq_pow_finrank]
    _ ≤ ∑ _i : ι, Nat.card k ^ t := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right hk.le (hW i)
    _ = Nat.card ι * Nat.card k ^ t := by simp
    _ < Nat.card k ^ Nat.card ι * Nat.card k ^ t :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self hk) (by positivity)
    _ ≤ Nat.card V := by
        rw [← pow_add, natCard_eq_pow_finrank (K := k) (V := V)]
        exact Nat.pow_le_pow_right hk.le h

theorem exists_forall_disjoint {V : Submodule k H} [FiniteDimensional k V] (W : ι → Submodule k H)
    [∀ i, FiniteDimensional k (W i)] {t m : ℕ} (hW : ∀ i, finrank k (W i) ≤ t)
    (h : Nat.card ι + t + m ≤ finrank k V) : ∃ B ≤ V, finrank k B = m ∧ ∀ i, Disjoint B (W i) := by
  induction m with
  | zero => exact ⟨⊥, bot_le, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨B, hBV, hB, hd⟩ := ih (by omega)
    have := Submodule.finiteDimensional_of_le hBV
    let W' : Option ι → Submodule k H := fun i => i.elim B fun i => B ⊔ W i
    have : ∀ i, FiniteDimensional k (W' i)
      | none => this
      | some i => Submodule.finiteDimensional_sup B (W i)
    obtain ⟨v, hv, hn⟩ := exists_forall_notMem (V := V) W' (t := m + t) (fun
      | none => hB.le.trans (Nat.le_add_right _ _)
      | some i => (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add hB.le (hW i)))
      (by rw [Finite.card_option]; omega)
    refine ⟨B ⊔ k ∙ v, sup_le hBV (by simpa), ?_, fun i => ?_⟩
    · have hvB : v ∉ B := hn none
      have := Submodule.finrank_sup_add_finrank_inf_eq B (k ∙ v)
      rwa [(Submodule.disjoint_span_singleton_of_notMem hvB).eq_bot, finrank_bot, hB,
        finrank_span_singleton (ne_of_mem_of_not_mem B.zero_mem hvB).symm] at this
    · rw [sup_comm]
      exact (hd i).disjoint_sup_left_of_disjoint_sup_right
        (Submodule.disjoint_span_singleton_of_notMem (hn (some i))).symm

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
