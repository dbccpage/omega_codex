import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Subgroup IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem fixedField_le_of_fixingSubgroup_le {X : Fr p} (C' : IntermediateField (Qb p) X.T.KK) (S : Subgroup X.P) (le : fx (Qb p) X.T.af ⊤ ≤ C') (h : ∀ u, (∀ a ∈ C', X.T.af u a = a) → u ∈ S) : fx (Qb p) X.T.af S ≤ C' := fun z hz => by
  have := tower_isGalois_fixedField_top X.T
  show z ∈ extendScalars le
  rw [← InfiniteGalois.fixedField_fixingSubgroup (extendScalars le), mem_fixedField_iff]
  intro τ hτ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
  obtain ⟨c, -, e1⟩ := ((towerGaloisCorrespondence_holds _ _ X.T).2.1 ⊤ isOpen_univ).2.2 τ.toRingEquiv fun z hz => hτ z (le hz)
  have e' : ∀ z, X.T.af c z = τ z := fun z => by rw [← e1]; rfl
  exact (e' z).symm.trans ((tower_mem_fixedField_iff X.T S z).1 hz c (h c fun a m => (e' a).trans (hτ a m)))
theorem exists_finset_fixing_mem_openSubgroup₂ {X : Fr p} (M : Subfield X.T.KK) (O : OpenSubgroup X.P) (h : ∀ u, (∀ a ∈ M, X.T.af u a = a) → u ∈ O) : ∃ t : Finset X.T.KK, (∀ a ∈ t, a ∈ M) ∧ ∀ u, (∀ a ∈ t, X.T.af u a = a) → u ∈ O := by
  classical
  let S : M → Subgroup X.P := fun a => (MulAction.stabilizer _ a.1).comap X.T.af
  obtain ⟨s, e⟩ := O.isOpen.isClosed_compl.isCompact.elim_finite_subcover (fun a => (S a : Set X.P)ᶜ) (fun a => ((S a).isClosed_of_isOpen (X.T.lin.2 a)).isOpen_compl) fun u n => by
    by_contra k
    exact n (h u fun a m => by_contra fun o => k (Set.mem_iUnion.2 ⟨⟨a, m⟩, o⟩))
  refine ⟨s.image (·.1), fun a m => let ⟨b, _, o⟩ := Finset.mem_image.1 m; o ▸ b.2, fun u k => by_contra fun n => ?_⟩
  obtain ⟨a, m, o⟩ := Set.mem_iUnion₂.1 (e n)
  exact o (k _ (Finset.mem_image_of_mem _ m))
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
