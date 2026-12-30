import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.RelativeIndexInequalities
theorem le_pow_of_decreasing_potential {a Φ : ℕ → ℕ} {q : ℕ} (q0 : 0 < q) (h : ∀ i, (Φ (i + 1) < Φ i ∧ a i ≤ a (i + 1) * q) ∨ Φ (i + 1) ≤ Φ i ∧ a i ≤ a (i + 1)) (m : ℕ) :
    ∀ i, a (i + m) ≤ 1 → a i ≤ q ^ Φ i := by
  induction m with
  | zero => exact fun i e => e.trans (Nat.one_le_pow _ _ q0)
  | succ m u =>
    intro i e
    have := u (i + 1) (by rwa [add_assoc, add_comm 1])
    rcases h i with ⟨x, y⟩ | ⟨x, y⟩
    · exact y.trans ((Nat.mul_le_mul_right q this).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right q0 x))
    · exact y.trans (this.trans (Nat.pow_le_pow_right q0 x))
theorem exists_torsion_divisibility_sequence (A : Type) [AddCommGroup A] {p n : ℕ} (hp : p.Prime) (h : {P : A | p • P = 0}.encard ≤ p ^ n) : ∃ t : ℕ → ℕ, ∀ i, t i ≤ n ∧
    (t (i + 1) < t i ∨ t (i + 1) = t i ∧ ∀ P : A, p ^ (i + 1) • P = 0 → ∃ Q : A, p ^ (i + 1) • Q = p ^ i • P) := by
  haveI := Fact.mk hp
  obtain ⟨f, c⟩ := (Set.encard_le_coe_iff_finite_ncard_le (k := p ^ n)).1 (by exact_mod_cast h)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → AddSubgroup A, ∀ i x, x ∈ T i ↔ p • x = 0 ∧ ∃ Q, p ^ i • Q = x :=
    ⟨fun i => (nsmulAddMonoidHom p).ker ⊓ (nsmulAddMonoidHom (p ^ i)).range, fun _ _ => Iff.rfl⟩
  have s : ∀ i, (T i : Set A) ⊆ {P : A | p • P = 0} := fun i x m => ((hT i x).1 m).1
  have fi : ∀ i, Finite (T i) := fun i => f.subset (s i)
  choose t ht using fun i => (IsPGroup.iff_card (p := p) (G := Multiplicative (T i))).1 fun x =>
    ⟨1, by rw [pow_one]; exact Subtype.ext (s i x.toAdd.2)⟩
  replace ht : ∀ i, Nat.card (T i) = p ^ t i := ht
  have le : ∀ i, T (i + 1) ≤ T i := fun i x m => (hT i x).2 (((hT _ x).1 m).imp_right fun ⟨Q, e⟩ => ⟨p • Q, by rw [← e, pow_succ, mul_smul]⟩)
  refine ⟨t, fun i => ⟨(Nat.pow_le_pow_iff_right hp.one_lt).1 ((ht i).ge.trans ((Set.ncard_le_ncard (s i) f).trans c)), ?_⟩⟩
  refine ((Nat.pow_le_pow_iff_right hp.one_lt).1 (by rw [← ht, ← ht]; exact AddSubgroup.card_le_of_le (le i))).lt_or_eq.imp_right fun e => ⟨e, fun P z => ?_⟩
  exact ((hT _ _).1 ((AddSubgroup.eq_of_le_of_card_ge (le i) (by rw [ht, ht, e])).ge ((hT i _).2 ⟨by rw [← z, pow_succ', mul_smul], P, rfl⟩))).2
variable {G : Type} [Group G] {V K F : Subgroup G}
theorem relIndex_le_relIndex_inf_mul (a : V.relIndex (K ⊓ F) ≠ 0) (b : F.relIndex K ≠ 0) : V.relIndex K ≤ V.relIndex (K ⊓ F) * F.relIndex K := by
  have := mul_ne_zero a b
  rw [inf_comm, Subgroup.relIndex_inf_mul_relIndex] at this ⊢
  exact Subgroup.relIndex_le_of_le_left inf_le_left this
theorem relIndex_le_of_cosets_meet [V.Normal] (a : V.relIndex F ≠ 0) (h : ∀ g ∈ K, ∃ v ∈ V, v⁻¹ * g ∈ F) : V.relIndex K ≤ V.relIndex F := by
  rw [← Subgroup.relIndex_sup_left] at a
  rw [← Subgroup.relIndex_sup_left F]
  refine Subgroup.relIndex_le_of_le_right (fun g m => ?_) a
  obtain ⟨v, x, y⟩ := h g m
  simpa using Subgroup.mul_mem_sup x y
end HilbertianFields.HilbertianProofs.RelativeIndexInequalities
