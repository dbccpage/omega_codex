import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Moments
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
theorem semisimpleOfExactInvariants_holds : SemisimpleOfExactInvariants := by
  intro E G _ _ _ N hN V _ _ _ ρ h W hW
  let St : Submodule E V → Prop := fun U => ∀ g ∈ N, ∀ v ∈ U, ρ g v ∈ U
  have sup : ∀ A B, St A → St B → St (A ⊔ B) := fun A B a b g hg v hv => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]; exact Submodule.add_mem_sup (a g hg x hx) (b g hg y hy)
  let At : Set (Submodule E V) := {A | St A ∧ ∀ B, St B → B ≤ A → B = ⊥ ∨ A ≤ B}
  have cm : ∀ g A, St A → St (A.comap (ρ g)) := fun g A a x hx v hv => by
    have := a _ (hN.conj_mem x hx g) _ hv
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at this
    exact this
  have inv : ∀ g v, ρ g⁻¹ (ρ g v) = v := fun g v => by rw [← Module.End.mul_apply, ← map_mul]; simp
  have cA : ∀ g, ∀ A ∈ At, A.comap (ρ g⁻¹) ∈ At := fun g A a => ⟨cm _ _ a.1, fun B b l => by
    rcases a.2 _ (cm g B b) (fun v hv => by have := l hv; rwa [Submodule.mem_comap, inv] at this) with e | e
    · refine Or.inl (eq_bot_iff.2 fun v hv => ?_)
      have i := inv g⁻¹ v
      rw [inv_inv] at i
      have : ρ g⁻¹ v ∈ B.comap (ρ g) := by rwa [Submodule.mem_comap, i]
      rw [e, Submodule.mem_bot] at this
      rw [← i, this]; simp
    · refine Or.inr fun v hv => ?_
      have i := inv g⁻¹ v
      rw [inv_inv] at i
      rw [← i]; exact e hv⟩
  obtain ⟨C, hC, sC⟩ := h (sSup At) fun g => by
    have : sSup At ≤ (sSup At).comap (ρ g) := sSup_le fun A a v hv =>
      le_sSup (cA g A a) (by rwa [Submodule.mem_comap, inv])
    exact this
  have C0 : C = ⊥ := by
    by_contra c
    obtain ⟨A, ⟨a1, a2, a3⟩, m⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule E V)) {A | St A ∧ A ≠ ⊥ ∧ A ≤ C} ⟨C, sC, c, le_rfl⟩
    refine a2 (eq_bot_iff.2 (hC.1 (le_sSup ⟨a1, fun B b l => ?_⟩) a3))
    by_contra n
    push Not at n
    exact m B ⟨b, n.1, l.trans a3⟩ (lt_of_le_not_ge l n.2)
  obtain ⟨A, ⟨a1, a2⟩, m⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule E V)) {A | St A ∧ Disjoint W A} ⟨⊥, fun g _ v hv => by simp_all, disjoint_bot_right⟩
  refine ⟨A, ⟨a2, codisjoint_iff_le_sup.2 ?_⟩, a1⟩
  rw [← hC.2.eq_top, C0, sup_bot_eq]
  refine sSup_le fun B b => ?_
  rcases b.2 ((W ⊔ A) ⊓ B) (fun g hg v hv => ⟨sup _ _ hW a1 g hg v hv.1, b.1 g hg v hv.2⟩) inf_le_right with e | e
  · have := a2.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.2 e)
    have := m _ ⟨sup _ _ a1 b.1, this⟩
    rw [left_lt_sup, not_not] at this
    exact this.trans le_sup_right
  · exact e.trans inf_le_left
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
