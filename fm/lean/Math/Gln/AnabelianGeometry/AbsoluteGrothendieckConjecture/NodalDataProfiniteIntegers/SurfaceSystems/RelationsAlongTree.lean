import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SystemsOnGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.RootedMaximalTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.DeterminedByFreeFlags

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
variable {k n : ℕ} {S : NodalGraphShape k n}

theorem exists_flag_choice_height (hS : S.IsStableConnectedWithLeg) : ∃ (b0 : Fin (S.r + 1) → GraphFlag k n) (ht : Fin (S.r + 1) → ℕ), (∀ v, S.vx (b0 v) = v) ∧
    ∀ (b : GraphFlag k n) (w : Fin (S.r + 1)), flagEdgeOrLeg b = flagEdgeOrLeg (b0 w) → b = b0 w ∨ ht (S.vx b) < ht w := by
  classical
  let j0 : Fin n := ⟨0, hS.1⟩
  have h1 : ∀ v, (∃ m, joinedToRootByLength S.vx flip (S.vl j0) m v) ↔ ∃ m, joinedToRootByLength S.vx flip (S.vl j0) m 0 :=
    hS.2.2 {v | (∃ m, joinedToRootByLength S.vx flip (S.vl j0) m v) ↔ ∃ m, joinedToRootByLength S.vx flip (S.vl j0) m 0} Iff.rfl fun e =>
      iff_congr ⟨fun ⟨m, h⟩ => ⟨m + 1, Sum.inl (e, true), rfl, h⟩, fun ⟨m, h⟩ => ⟨m + 1, Sum.inl (e, false), rfl, h⟩⟩
        Iff.rfl
  have hall : ∀ v, ∃ m, joinedToRootByLength S.vx flip (S.vl j0) m v := fun v => (h1 v).2 ((h1 _).1 ⟨0, rfl⟩)
  have hb : ∀ v, ∃ b : GraphFlag k n, S.vx b = v ∧ (flip b = b ∨ Nat.find (hall (S.vx (flip b))) < Nat.find (hall v)) := by
    intro v
    have h := Nat.find_spec (hall v)
    generalize Nat.find (hall v) = m at h
    cases m with
    | zero => exact ⟨Sum.inr j0, Eq.symm h, .inl rfl⟩
    | succ m =>
      obtain ⟨b, hb, hm⟩ := h
      exact ⟨b, hb, .inr (Nat.lt_succ_of_le (Nat.find_min' _ hm))⟩
  choose b0 h2 h3 using hb
  refine ⟨b0, fun v => Nat.find (hall v), h2, fun b w h => ?_⟩
  rcases flag_eq_or_eq_flip_of_edge_eq h.symm with e | e
  · exact .inl e
  · subst e
    exact h3 w

variable {P : Type} [Group P]
def flagElementsOfEdges (s : Fin k → P) (η : Fin k ⊕ Fin n → P) : GraphFlag k n → P
  | Sum.inl (e, false) => η (Sum.inl e)
  | Sum.inl (e, true) => (s e * η (Sum.inl e) * (s e)⁻¹)⁻¹
  | Sum.inr j => η (Sum.inr j)

theorem flagElementsOfEdges_eq_iff (s : Fin k → P) (η η' : Fin k ⊕ Fin n → P) (b : GraphFlag k n) :
    flagElementsOfEdges s η b = flagElementsOfEdges s η' b ↔ η (flagEdgeOrLeg b) = η' (flagEdgeOrLeg b) := by
  rcases b with ⟨e, _ | _⟩ | j <;> simp [flagElementsOfEdges, flagEdgeOrLeg]

theorem exists_solution_graphSystemRelations (hS : S.IsStableConnectedWithLeg) : ∃ T : Finset (Fin k ⊕ Fin n), T.card + (S.r + 1) = k + n ∧
    ∀ (P : Type) [Group P] [Finite P] (a b : ∀ v : Fin (S.r + 1), Fin (S.gv v) → P) (s : Fin k → P)
      (η0 : Fin k ⊕ Fin n → P), ∃ η : Fin k ⊕ Fin n → P, graphSystemRelations (⟨a, b, flagElementsOfEdges s η, s⟩ : graphSystem₂ S P) ∧
        ∀ x ∈ T, η x = η0 x := by
  classical
  obtain ⟨b0, ht, h1, h2⟩ := exists_flag_choice_height hS
  have hi : Function.Injective fun v => flagEdgeOrLeg (b0 v) := fun v w h => by
    rcases h2 _ _ h with e | e
    · rw [← h1 v, e, h1]
    rcases h2 _ _ (Eq.symm h) with e' | e'
    · rw [← h1 v, ← e', h1]
    rw [h1] at e e'
    omega
  refine ⟨(Finset.univ.image fun v => flagEdgeOrLeg (b0 v))ᶜ, ?_, fun P _ _ a b s η0 => ?_⟩
  · have := Finset.card_compl_add_card (Finset.univ.image fun v => flagEdgeOrLeg (b0 v))
    rw [Finset.card_image_of_injective _ hi] at this
    simpa using this
  let R : (Fin k ⊕ Fin n → P) → Fin (S.r + 1) → P := fun η v => rel (a v) (b v) fun j => flagElementsOfEdges s η (S.ev v j).1
  let Φ : (Fin k ⊕ Fin n → P) → Fin k ⊕ Fin n → P := fun η x =>
    if h : ∃ v, flagEdgeOrLeg (b0 v) = x then R η h.choose else η x
  have f1 : ∀ η v, Φ η (flagEdgeOrLeg (b0 v)) = R η v := fun η v => by
    have h : ∃ w, flagEdgeOrLeg (b0 w) = flagEdgeOrLeg (b0 v) := ⟨v, rfl⟩
    simp only [Φ, dif_pos h]
    rw [hi h.choose_spec]
  have f2 : ∀ η x, (¬ ∃ v, flagEdgeOrLeg (b0 v) = x) → Φ η x = η x := fun η x h => dif_neg h
  have hΦ : Function.Injective Φ := fun η η' h => by
    obtain ⟨M, hM⟩ : ∃ M, ∀ v, ht v ≤ M := ⟨Finset.univ.sup ht, fun v => Finset.le_sup (Finset.mem_univ v)⟩
    have main : ∀ (m : ℕ) (v : Fin (S.r + 1)), M - ht v = m → η (flagEdgeOrLeg (b0 v)) = η' (flagEdgeOrLeg (b0 v)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
      intro v hm
      have e1 : R η v = R η' v := by rw [← f1, ← f1, h]
      have := eq_of_prod_eq_of_eq_off_index _ _ ((S.ev v).symm ⟨b0 v, h1 v⟩) (fun j hj => (flagElementsOfEdges_eq_iff s η η' _).2 (by
        by_cases hx : ∃ w, flagEdgeOrLeg (b0 w) = flagEdgeOrLeg (S.ev v j).1
        · obtain ⟨w, hw⟩ := hx
          rcases h2 _ _ hw.symm with e | e
          · have e2 : v = w := by rw [← (S.ev v j).2, e, h1]
            subst e2
            exact absurd ((Equiv.eq_symm_apply _).2 (Subtype.ext e)) hj
          · rw [(S.ev v j).2] at e
            have := hM w
            rw [← hw]
            exact ih (M - ht w) (by omega) w rfl
        · rw [← f2 η _ hx, ← f2 η' _ hx, h])) (mul_left_cancel e1)
      exact (flagElementsOfEdges_eq_iff s η η' _).1 (by simpa using this)
    funext x
    by_cases hx : ∃ w, flagEdgeOrLeg (b0 w) = x
    · obtain ⟨w, rfl⟩ := hx
      exact main _ w rfl
    · rw [← f2 η _ hx, ← f2 η' _ hx, h]
  obtain ⟨η, hη⟩ := Finite.injective_iff_surjective.1 hΦ fun x => if ∃ v, flagEdgeOrLeg (b0 v) = x then 1 else η0 x
  refine ⟨η, ⟨fun v => ?_, fun e => mul_inv_cancel _⟩, fun x hx => ?_⟩
  · show R η v = 1
    rw [← f1, hη]
    exact if_pos ⟨v, rfl⟩
  · have h : ¬ ∃ v, flagEdgeOrLeg (b0 v) = x := by simpa using hx
    rw [← f2 η x h, hη]
    exact if_neg h

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
