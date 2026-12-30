import Mathlib
namespace ArtinSoluble.Transversal
open Filter

section group
variable {M : Type} [AddCommGroup M]

theorem eventually_notMem (N : AddSubgroup M) (hN : ∀ (n : ℕ) a, n ≠ 0 → n • a ∈ N → a ∈ N) {a b : M}
    (h : a ∉ N ∨ b ∉ N) : ∀ᶠ n : ℕ in atTop, a + n • b ∉ N := by
  by_cases h1 : ∃ m : ℕ, a + m • b ∈ N
  · obtain ⟨m, hm⟩ := h1
    filter_upwards [eventually_gt_atTop m] with n hn hn'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have hb : b ∈ N := hN (k + 1) b k.succ_ne_zero (by convert N.sub_mem hn' hm using 1; module)
    exact h.elim (· (by simpa using N.sub_mem hm (N.nsmul_mem hb m))) (· hb)
  · exact .of_forall (not_exists.1 h1)

theorem exists_avoid {ι : Type} [Finite ι] (H : AddSubgroup M) (N : ι → AddSubgroup M)
    (hN : ∀ i (n : ℕ) a, n ≠ 0 → n • a ∈ N i → a ∈ N i) (h : ∀ i, ∃ a ∈ H, a ∉ N i) : ∃ a ∈ H, ∀ i, a ∉ N i := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ a ∈ H, ∀ i ∈ s, a ∉ N i by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, H.zero_mem, by simp⟩
  | insert j s _ ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := h j
    have : ∀ᶠ n : ℕ in atTop, ∀ i ∈ insert j s, a + n • b ∉ N i :=
      (eventually_all_finset _).2 fun i hi => eventually_notMem _ (hN i) (by grind)
    obtain ⟨n, hn⟩ := this.exists
    exact ⟨_, H.add_mem ha (H.nsmul_mem hb n), hn⟩

variable {R : Type} [CommRing R] [IsDomain R] [Module R M]

def sat (N : Submodule R M) : Submodule R M := (Submodule.torsion R (M ⧸ N)).comap N.mkQ

theorem mem_sat {N : Submodule R M} {a : M} : a ∈ sat N ↔ ∃ r : R, r ≠ 0 ∧ r • a ∈ N := by
  simp [sat, ← Submodule.Quotient.mk_smul]

theorem le_sat (N : Submodule R M) : N ≤ sat N := fun a ha => mem_sat.2 ⟨1, one_ne_zero, by simpa⟩

theorem mem_sat_of_smul {N : Submodule R M} {a : M} {r : R} (hr : r ≠ 0) (h : r • a ∈ sat N) : a ∈ sat N := by
  obtain ⟨s, hs, h⟩ := mem_sat.1 h
  exact mem_sat.2 ⟨s * r, mul_ne_zero hs hr, by rwa [mul_smul]⟩

theorem exists_general [CharZero R] {ι : Type} [Finite ι] (H : ι → AddSubgroup M) (n : ℕ)
    (h : ∀ k, ∃ v : Fin n → M, (∀ i, v i ∈ H k) ∧ LinearIndependent R v) :
    ∃ a : Fin n → ι → M, (∀ i k, a i k ∈ H k) ∧ ∀ t : Fin n → ι, LinearIndependent R fun i => a i (t i) := by
  classical
  induction n with
  | zero => exact ⟨0, by simp, fun _ => linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨a, ha, hi⟩ := ih fun k => by
      obtain ⟨v, hv, hl⟩ := h k
      exact ⟨v ∘ Fin.succ, fun _ => hv _, hl.comp _ (Fin.succ_injective _)⟩
    have (k : ι) := exists_avoid (H k) (fun t : Fin n → ι => (sat (Submodule.span R (Set.range fun i => a i (t i)))).toAddSubgroup)
      (fun t m x hm hx => mem_sat_of_smul (r := (m : R)) (by exact_mod_cast hm) (by rwa [Nat.cast_smul_eq_nsmul])) fun t => by
        by_contra! hc
        obtain ⟨v, hv, hl⟩ := h k
        choose r hr hr' using fun i => mem_sat.1 (hc _ (hv i))
        have hl' : LinearIndependent R fun i => r i • v i := by
          rw [Fintype.linearIndependent_iff] at hl ⊢
          intro g hg i
          simpa [hr i] using hl (g * r) (by simpa [mul_smul] using hg) i
        have := (linearIndependent_le_span_aux' _ hl' (Set.range fun i => a i (t i)) (Set.range_subset_iff.2 hr')).trans
          (Fintype.card_range_le _)
        simp at this
    choose b hb hb' using this
    refine ⟨Fin.cons b a, Fin.cases hb ha, fun t => ?_⟩
    have := LinearIndependent.finCons' (b (t 0)) _ (hi (Fin.tail t)) fun c y hy h0 => by
      by_contra hc
      exact hb' (t 0) (Fin.tail t) (mem_sat.2 ⟨c, hc, by rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem hy⟩)
    refine cast (congrArg (fun v : Fin (n + 1) → M => LinearIndependent R v) ?_) this
    funext i; refine Fin.cases rfl (fun _ => rfl) i
end group
end ArtinSoluble.Transversal
