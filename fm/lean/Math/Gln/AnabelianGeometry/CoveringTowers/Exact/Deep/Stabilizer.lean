import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Subspaces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open Module

variable {T : Type*} [CommGroup T] {p : ℕ}

theorem card_ker_pow_dvd (K : Subgroup T) [K.FiniteIndex] :
    Nat.card (powMonoidHom p : T ⧸ K →* _).ker ∣ (powMonoidHom p : T →* T).range.index := by
  rw [← Subgroup.index_range, ← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]
  refine Subgroup.index_dvd_of_le ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, rfl⟩

theorem exists_stabilizer_eq {k H : Type*} [Field k] [Finite k] [AddCommGroup H] [Module k H]
    (hp : p.Prime) {c : ℕ} (hc : (powMonoidHom p : T →* T).range.index = c) (hc₀ : 0 < c)
    (stab : H → Subgroup T) (F : T → Submodule k H) (hF : ∀ x η, η ∈ F x ↔ x ∈ stab η) (m j : ℕ)
    (K : Subgroup T) (hK : K.index = p ^ j) (B : Submodule k H) (hB : ∀ η ∈ B, K ≤ stab η)
    (hdim : (j + 1) * (c + m) ≤ finrank k B) :
    ∃ K' ≥ K, ∃ B' ≤ B, finrank k B' = m ∧ ∀ η ∈ B', η ≠ 0 → stab η = K' := by
  induction j using Nat.strong_induction_on generalizing K B with | _ j ih
  have : K.FiniteIndex := ⟨hK ▸ pow_ne_zero _ hp.ne_zero⟩
  have : FiniteDimensional k B := finite_of_finrank_pos (lt_of_lt_of_le (by positivity) hdim)
  by_cases! h : ∃ x ∉ K, j * (c + m) ≤ finrank k ↥(B ⊓ F x)
  · obtain ⟨x, hx, h⟩ := h
    have hlt : K < K ⊔ .zpowers x := left_lt_sup.2 (by rwa [Subgroup.zpowers_le])
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (hK ▸ Subgroup.index_dvd_of_le hlt.le)
    have hij := Subgroup.index_strictAnti hlt
    rw [hi, hK, Nat.pow_lt_pow_iff_right hp.one_lt] at hij
    obtain ⟨K', hK', B', hB', h⟩ := ih i hij _ hi (B ⊓ F x)
      (fun η hη => sup_le (hB η hη.1) (Subgroup.zpowers_le.2 ((hF x η).1 hη.2)))
      ((Nat.mul_le_mul_right _ hij).trans h)
    exact ⟨K', hlt.le.trans hK', B', hB'.trans inf_le_left, h⟩
  let ι := {y : (powMonoidHom p : T ⧸ K →* _).ker // y.1 ≠ 1}
  have hι : Nat.card ι ≤ c :=
    (Finite.card_subtype_le _).trans (Nat.le_of_dvd hc₀ (hc ▸ card_ker_pow_dvd K))
  obtain ⟨B', hle, hm, hdisj⟩ := exists_forall_disjoint (V := B) (m := m) _
    (fun y : ι => (h y.1.1.out (by rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']; exact y.2)).le)
    (by linarith)
  refine ⟨K, le_rfl, B', hle, hm, fun η hη h0 =>
    le_antisymm (fun x hx => by_contra fun hxK => h0 ?_) (hB η (hle hη))⟩
  obtain ⟨i, hi, hi'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun i => x ^ p ^ i ∈ K)
    (by simpa) ⟨j, hK ▸ K.pow_index_mem x⟩
  rw [pow_succ, pow_mul] at hi'
  rw [← QuotientGroup.eq_one_iff] at hi hi'
  refine Submodule.disjoint_def.1 (hdisj ⟨⟨(x ^ p ^ i : T), hi'⟩, hi⟩) η hη ⟨hle hη, (hF _ _).2 ?_⟩
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul K (x ^ p ^ i)
  rw [hz]
  exact mul_mem (pow_mem hx _) (hB η (hle hη) z.2)

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
