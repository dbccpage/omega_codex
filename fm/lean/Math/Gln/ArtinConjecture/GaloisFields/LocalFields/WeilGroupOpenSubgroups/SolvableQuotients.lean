import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.AbelianQuotients
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

variable {x : LF}

theorem isOpen_Fx₂ (M : IntermediateField x.K x.Kb) [FiniteDimensional x.K M] : IsOpen (WeilFixingSubgroup M : Set x.W) := by
  have hc : Continuous (pi x) := continuous_fst.comp continuous_subtype_val
  exact (IntermediateField.fixingSubgroup_isOpen M).preimage hc

instance WeilFixingSubgroup_normal (M : IntermediateField x.K x.Kb) [Normal x.K M] : (WeilFixingSubgroup M).Normal := by
  rw [← ker_res]; infer_instance

theorem galois_le (hL : LLC) {H : Subgroup x.W} (hH : IsOpen (H : Set x.W)) (hi : 0 < H.index) :
    ∃ M : IntermediateField x.K x.Kb, FiniteDimensional x.K M ∧ IsGalois x.K M ∧ WeilFixingSubgroup M ≤ H := by
  obtain ⟨F, hF, hFH⟩ := fix_le hL hH hi
  refine ⟨IntermediateField.normalClosure x.K F x.Kb, inferInstance, inferInstance, ?_⟩
  exact le_trans (Fx_antitone₂ (IntermediateField.le_normalClosure F)) hFH

theorem solvable_quot (hL : LLC) (N : Subgroup x.W) [N.Normal] (hN : IsOpen (N : Set x.W)) (hi : 0 < N.index) :
    Group.IsSolvable (x.W ⧸ N) := by
  obtain ⟨p, hp, -, hpn⟩ := prime_p x
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hMf, hMg, hMN⟩ := galois_le hL hN hi
  have : N.FiniteIndex := ⟨hi.ne'⟩
  have : Finite (x.W ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  set π := QuotientGroup.mk' N with hπ
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
  set P := (Wild x).map π with hP
  have hPp : IsPGroup p P := by
    rintro ⟨g, hg⟩
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hg
    obtain ⟨a, ha⟩ := wild_pow hp hpn hσ M
    refine ⟨a, Subtype.ext ?_⟩
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
    rw [← map_pow, hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hMN ha
  have : Group.IsNilpotent P := hPp.isNilpotent
  obtain ⟨k, hk⟩ := (Group.isSolvable_def P).1 IsNilpotent.to_isSolvable
  have h1 : derivedSeries (x.W ⧸ N) 1 ≤ (Ine x).map π := by
    rw [derivedSeries_succ, derivedSeries_zero, ← Subgroup.map_top_of_surjective π hsurj,
      ← Subgroup.map_commutator]
    refine Subgroup.map_mono (Subgroup.commutator_le.2 fun a _ b _ => ?_)
    rw [commutatorElement_def]; exact comm_mem_Ine a b
  have h2 : derivedSeries (x.W ⧸ N) 2 ≤ P := by
    rw [derivedSeries_succ]
    refine le_trans (Subgroup.commutator_mono h1 h1) ?_
    rw [← Subgroup.map_commutator]
    refine Subgroup.map_mono (Subgroup.commutator_le.2 fun a ha b hb => ?_)
    rw [commutatorElement_def]; exact tame ha hb
  have h3 : ∀ j, derivedSeries (x.W ⧸ N) (2 + j) ≤ (derivedSeries P j).map P.subtype := by
    intro j
    induction j with
    | zero => rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]; exact h2
    | succ j ih =>
      rw [← add_assoc, derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih
  rw [Group.isSolvable_def]
  refine ⟨2 + k, eq_bot_iff.2 ((h3 k).trans ?_)⟩
  rw [hk, Subgroup.map_bot]

theorem derived_card {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    derivedSeries G (Nat.card G) = ⊥ := by
  obtain ⟨n0, hn0⟩ := (Group.isSolvable_def G).1 inferInstance
  have key : ∀ n, derivedSeries G n = ⊥ ∨ Nat.card (derivedSeries G n) + n ≤ Nat.card G := by
    intro n
    induction n with
    | zero => right; simp
    | succ n ih =>
      rcases ih with h | h
      · left; rw [derivedSeries_succ, h, Subgroup.commutator_bot_left]
      · by_cases hb : derivedSeries G (n + 1) = ⊥
        · left; exact hb
        · right
          have hle : derivedSeries G (n + 1) ≤ derivedSeries G n := derivedSeries_antitone G (Nat.le_succ n)
          have hne : derivedSeries G (n + 1) ≠ derivedSeries G n := by
            intro heq
            have hall : ∀ j, derivedSeries G (n + j) = derivedSeries G n := by
              intro j
              induction j with
              | zero => rfl
              | succ j ihj => rw [← add_assoc, derivedSeries_succ, ihj, ← derivedSeries_succ, heq]
            apply hb
            rw [heq, ← hall n0]
            exact eq_bot_iff.2 (le_trans (derivedSeries_antitone G (Nat.le_add_left n0 n)) hn0.le)
          have hlt : Nat.card (derivedSeries G (n + 1)) < Nat.card (derivedSeries G n) := by
            by_contra hc
            exact hne (Subgroup.eq_of_le_of_card_ge hle (not_lt.1 hc))
          omega
  rcases key (Nat.card G) with h | h
  · exact h
  · have : Nat.card (derivedSeries G (Nat.card G)) = 0 := by omega
    exact absurd this Nat.card_pos.ne'

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex
