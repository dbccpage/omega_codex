import Mathlib

namespace PadicSections
namespace K

def NsmulGroupHom (G : Type) [AddCommGroup G] (l : ℕ) : G →+ G where
  toFun g := l • g
  map_zero' := smul_zero l
  map_add' a b := smul_add l a b

theorem card_quotient_range_eq_card_ker {G : Type} [AddCommGroup G] [Finite G] (f : G →+ G) :
    Nat.card (G ⧸ f.range) = Nat.card f.ker := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h3 : Nat.card (G ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [h3] at h2
  have pos : 0 < Nat.card f.range := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right pos (by rw [← h1, h2, mul_comm])

theorem ncard_le_card_torsion_of_incongruent {A : Type} [AddCommGroup A] (l : ℕ) (hT : {x : A | l • x = 0}.Finite)
    (G : AddSubgroup A) (hGf : (G : Set A).Finite) (S : Set A) (hS : S ⊆ G)
    (hd : ∀ s ∈ S, ∀ s' ∈ S, (∃ z : A, s - s' = l • z) → s = s') :
    S.ncard ≤ Nat.card {x : A | l • x = 0} := by
  have : Finite G := hGf.to_subtype
  have : Finite {x : A | l • x = 0} := hT.to_subtype
  let f := NsmulGroupHom G l
  have e1 : Nat.card S ≤ Nat.card (G ⧸ f.range) := by
    refine Nat.card_le_card_of_injective (fun s => QuotientAddGroup.mk' f.range ⟨s.1, hS s.2⟩) ?_
    intro s s' h
    have h' := (QuotientAddGroup.eq (s := f.range)).1 h
    obtain ⟨z, hz⟩ := h'
    apply Subtype.ext
    symm
    refine hd s'.1 s'.2 s.1 s.2 ⟨(z : A), ?_⟩
    have hz' := congrArg Subtype.val hz
    change l • (z : A) = -s.1 + s'.1 at hz'
    rw [hz']; abel
  have e2 : Nat.card f.ker ≤ Nat.card {x : A | l • x = 0} := by
    refine Nat.card_le_card_of_injective (fun g => ⟨(g.1 : A), ?_⟩) ?_
    · have hg := g.2
      rw [AddMonoidHom.mem_ker] at hg
      have := congrArg Subtype.val hg
      exact this
    · intro g g' h
      have h2 : ((g : G) : A) = ((g' : G) : A) := congrArg (fun x : {x : A | l • x = 0} => (x : A)) h
      exact Subtype.ext (Subtype.ext h2)
  rw [← Nat.card_coe_set_eq]
  exact e1.trans ((card_quotient_range_eq_card_ker f).le.trans e2)

theorem exists_finite_representatives_mod_nsmul {A : Type} [AddCommGroup A] (l : ℕ) (hT : {x : A | l • x = 0}.Finite)
    (hG : ∀ S : Set A, S.Finite → ∃ G : AddSubgroup A, (G : Set A).Finite ∧ S ⊆ G) :
    ∃ S : Set A, S.Finite ∧ ∀ a : A, ∃ s ∈ S, ∃ z : A, a = s + l • z := by
  classical
  let L := (NsmulGroupHom A l).range
  have hfin : Finite (A ⧸ L) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨T, hT'⟩ := Infinite.exists_subset_card_eq (A ⧸ L) (Nat.card {x : A | l • x = 0} + 1)
    let S : Set A := (fun q : A ⧸ L => q.out) '' (T : Set (A ⧸ L))
    have hSf : S.Finite := T.finite_toSet.image _
    obtain ⟨G, hGf, hSG⟩ := hG S hSf
    have hinj : Set.InjOn (fun q : A ⧸ L => q.out) (T : Set (A ⧸ L)) := fun q _ q' _ h => by
      have h2 := congrArg (QuotientAddGroup.mk (s := L)) h
      simp only [QuotientAddGroup.out_eq'] at h2
      exact h2
    have hcard : S.ncard = Nat.card {x : A | l • x = 0} + 1 := by
      rw [hinj.ncard_image, Set.ncard_coe_finset, hT']
    have hb := ncard_le_card_torsion_of_incongruent l hT G hGf S hSG ?_
    · omega
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ ⟨z, hz⟩
      have e : (QuotientAddGroup.mk q.out : A ⧸ L) = QuotientAddGroup.mk q'.out := by
        apply (QuotientAddGroup.eq).2
        refine ⟨-z, ?_⟩
        change l • (-z) = _
        rw [smul_neg, ← hz]; abel
      simp only [QuotientAddGroup.out_eq'] at e
      rw [e]
  refine ⟨Set.range (fun q : A ⧸ L => q.out), Set.finite_range _, fun a => ?_⟩
  refine ⟨(QuotientAddGroup.mk a : A ⧸ L).out, Set.mem_range_self _, ?_⟩
  have h := (QuotientAddGroup.eq (s := L)).1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk a : A ⧸ L))
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  change l • z = _ at hz
  rw [hz]; abel

end K
end PadicSections
