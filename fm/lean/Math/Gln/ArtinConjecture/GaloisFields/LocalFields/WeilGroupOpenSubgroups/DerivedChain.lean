import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.SolvableQuotients
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

variable {x : LF}

def DerivedSeriesPreimage (N : Subgroup x.W) [N.Normal] (i : ℕ) : Subgroup x.W :=
  (derivedSeries (x.W ⧸ N) i).comap (QuotientGroup.mk' N)

theorem le_derivedSeriesPreimage (N : Subgroup x.W) [N.Normal] (i : ℕ) : N ≤ DerivedSeriesPreimage N i := fun w hw => by
  rw [DerivedSeriesPreimage, Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).2 hw]
  exact Subgroup.one_mem _

theorem derived_chain_succ_mem_next (N : Subgroup x.W) [N.Normal] (hN : IsOpen (N : Set x.W)) (hi : 0 < N.index) {B : ℕ}
    (hB : N.index ≤ B) (i : ℕ) : DerivedSeriesPreimage N (i + 1) ∈ Next (DerivedSeriesPreimage N i) B.factorial := by
  have hNi : ∀ j, 0 < (DerivedSeriesPreimage N j).index := fun j =>
    Nat.pos_of_dvd_of_pos (Subgroup.index_dvd_of_le (le_derivedSeriesPreimage N j)) hi
  refine ⟨Subgroup.isOpen_mono (le_derivedSeriesPreimage N _) hN, hNi _, ?_, fun a ha b hb => ?_, fun a ha => ?_⟩
  · exact Subgroup.comap_mono (derivedSeries_antitone _ (Nat.le_succ i))
  · rw [DerivedSeriesPreimage, Subgroup.mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv, ← commutatorElement_def,
      derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ha hb
  · rw [DerivedSeriesPreimage, Subgroup.mem_comap, map_pow]
    have h1 : (QuotientGroup.mk' N a) ^ N.index = 1 := pow_card_eq_one'
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hi hB
    rw [hc, pow_mul, h1, one_pow]
    exact Subgroup.one_mem _

theorem derived_chain_last_eq (hL : LLC) (N : Subgroup x.W) [N.Normal] (hN : IsOpen (N : Set x.W)) (hi : 0 < N.index) {B : ℕ}
    (hB : N.index ≤ B) : DerivedSeriesPreimage N B = N := by
  have : N.FiniteIndex := ⟨hi.ne'⟩
  have : Finite (x.W ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have := solvable_quot hL N hN hi
  have h1 := derived_card (G := x.W ⧸ N)
  have h2 : derivedSeries (x.W ⧸ N) B = ⊥ :=
    eq_bot_iff.2 (le_trans (derivedSeries_antitone _ hB) h1.le)
  rw [DerivedSeriesPreimage, h2]
  ext w
  rw [Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

def R (x : LF) (B : ℕ) : ℕ → Set (Subgroup x.W)
  | 0 => {⊤}
  | i + 1 => {A' | ∃ A ∈ R x B i, A' ∈ Next A B.factorial}

theorem R_prop (hL : LLC) (B : ℕ) :
    ∀ i, (R x B i).Finite ∧ ∀ A ∈ R x B i, IsOpen (A : Set x.W) ∧ 0 < A.index := by
  intro i
  induction i with
  | zero =>
    refine ⟨Set.finite_singleton _, fun A hA => ?_⟩
    rw [R, Set.mem_singleton_iff] at hA
    subst hA
    exact ⟨isOpen_univ, by rw [Subgroup.index_top]; exact one_pos⟩
  | succ i ih =>
    have e : R x B (i + 1) = ⋃ A ∈ R x B i, Next A B.factorial := by
      ext A'; simp [R]
    refine ⟨?_, fun A' hA' => ?_⟩
    · rw [e]
      exact ih.1.biUnion fun A hA => next_finite hL (ih.2 A hA).1 (ih.2 A hA).2 (Nat.factorial_pos B)
    · obtain ⟨A, -, hA'⟩ := hA'
      exact ⟨hA'.1, hA'.2.1⟩

theorem derived_chain_mem_R (N : Subgroup x.W) [N.Normal] (hN : IsOpen (N : Set x.W)) (hi : 0 < N.index) {B : ℕ}
    (hB : N.index ≤ B) : ∀ i, DerivedSeriesPreimage N i ∈ R x B i := by
  intro i
  induction i with
  | zero =>
    rw [R, Set.mem_singleton_iff, DerivedSeriesPreimage, derivedSeries_zero, Subgroup.comap_top]
  | succ i ih => exact ⟨DerivedSeriesPreimage N i, ih, derived_chain_succ_mem_next N hN hi hB i⟩

theorem normal_finite (hL : LLC) (B : ℕ) :
    {N : Subgroup x.W | N.Normal ∧ IsOpen (N : Set x.W) ∧ 0 < N.index ∧ N.index ≤ B}.Finite := by
  refine (R_prop hL B B).1.subset fun N ⟨hn, ho, hi, hb⟩ => ?_
  have := derived_chain_mem_R N ho hi hb B
  rwa [derived_chain_last_eq hL N ho hi hb] at this

theorem index_normalCore_le (H : Subgroup x.W) (hpos : 0 < H.index) : H.normalCore.index ≤ H.index.factorial := by
  · have : H.FiniteIndex := ⟨hpos.ne'⟩
    have : Finite (x.W ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
    calc Nat.card (MulAction.toPermHom x.W (x.W ⧸ H)).range ≤ Nat.card (Equiv.Perm (x.W ⧸ H)) :=
          Subgroup.card_le_card_group _
      _ = H.index.factorial := by rw [Nat.card_perm]; rfl

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex
