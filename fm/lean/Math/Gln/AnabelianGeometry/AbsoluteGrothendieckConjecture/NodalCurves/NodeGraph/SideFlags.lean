import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.SideGraphOfGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.SideConnected

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section

theorem pre_flags {n k : ℕ} (J : Fin (n + (k + k)) × Bool → Prop)
    (h3 : ∀ (j : Fin k) (s : Bool), J (Fin.natAdd n (Fin.castAdd k j), s) ∧
      ¬ J (Fin.natAdd n (Fin.natAdd k j), s))
    (h4 : ∀ b : Fin n, J (Fin.castAdd (k + k) b, false) ↔ ¬ J (Fin.castAdd (k + k) b, true)) :
    ∃ fl : GraphFlag k n → Fin (n + (k + k)) × Bool, Function.Injective fl ∧
      (∀ (e : Fin k) (s : Bool), fl (Sum.inl (e, s)) = (Fin.natAdd n (Fin.castAdd k e), s)) ∧
      (∀ j : Fin n, (fl (Sum.inr j)).1 = Fin.castAdd (k + k) j) ∧
      ∀ f : Fin (n + (k + k)) × Bool, J f ↔ ∃ b : GraphFlag k n, fl b = f := by
  have hs : ∀ b : Fin n, ∃ s : Bool, ∀ s' : Bool, J (Fin.castAdd (k + k) b, s') ↔ s = s' := by
    intro b
    by_cases h : J (Fin.castAdd (k + k) b, true)
    · refine ⟨true, fun s' => ?_⟩
      cases s'
      · exact ⟨fun q => absurd h ((h4 b).1 q), fun q => by cases q⟩
      · exact ⟨fun _ => rfl, fun _ => h⟩
    · refine ⟨false, fun s' => ?_⟩
      cases s'
      · exact ⟨fun _ => rfl, fun _ => (h4 b).2 h⟩
      · exact ⟨fun q => absurd q h, fun q => by cases q⟩
  choose sd hsd using hs
  refine ⟨Sum.elim (fun q => (Fin.natAdd n (Fin.castAdd k q.1), q.2))
    (fun j => (Fin.castAdd (k + k) j, sd j)), ?_, fun _ _ => rfl, fun _ => rfl, ?_⟩
  · rintro (⟨e, s⟩ | j) (⟨e', s'⟩ | j') h
    all_goals
      have h1 := congrArg (fun f => f.1.val) h
      have h2 := congrArg Prod.snd h
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_natAdd, Fin.val_castAdd] at h1 h2
    · rw [h2, (Fin.ext (by omega) : e = e')]
    · have := j'.2
      omega
    · have := j.2
      omega
    · rw [Fin.ext h1]
  · rintro ⟨s, t⟩
    constructor
    · revert s
      refine pre_fam_cases _ (fun j h => ⟨Sum.inr j, ?_⟩) (fun e _ => ⟨Sum.inl (e, t), rfl⟩)
        (fun e h => absurd h (h3 e t).2)
      rw [← (hsd j t).1 h]
      rfl
    · rintro ⟨⟨e, u⟩ | j, h⟩ <;> rw [← h]
      · exact (h3 e u).1
      · exact (hsd j _).2 rfl
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
