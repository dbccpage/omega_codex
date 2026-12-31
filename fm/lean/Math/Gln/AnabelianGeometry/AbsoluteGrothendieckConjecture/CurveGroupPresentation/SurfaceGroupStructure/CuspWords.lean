import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

def wd (g m : ℕ) : List ((Fin g ⊕ Fin g ⊕ Fin m) × Bool) :=
  (List.ofFn fun i : Fin g => [(Sum.inl i, true), (Sum.inr (Sum.inl i), true), (Sum.inl i, false),
    (Sum.inr (Sum.inl i), false)]).flatten ++ List.ofFn fun c : Fin m => (Sum.inr (Sum.inr c), true)

theorem as_ev_eq {G α : Type} [Group G] (e : α → G) (l : List (α × Bool)) :
    ev e l = (l.map fun a => cond a.2 (e a.1) (e a.1)⁻¹).prod := FreeGroup.lift_mk

theorem as_wd_nodup (g m : ℕ) : (wd g m).Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_flatten.2 ⟨?_, ?_⟩, List.nodup_ofFn.2 fun c c' h => by simpa using h, ?_⟩
  · simp [List.mem_ofFn]
  · rw [List.pairwise_ofFn]
    intro i j hij
    simp [List.Disjoint, hij.ne, hij.ne']
  · simp [List.mem_ofFn]

theorem as_word : Word_Cut := by
  intro g m
  let v : Fin (m + 1) → List ((Fin g ⊕ Fin g ⊕ Fin m) × Bool) :=
    Fin.snoc (fun c : Fin m => [(Sum.inr (Sum.inr c), true)]) (FreeGroup.invRev (wd g m))
  have hm : ∀ (a : Fin g ⊕ Fin g ⊕ Fin m) (b : Bool), (a, b) ∈ FreeGroup.invRev (wd g m) ↔ (a, !b) ∈ wd g m := by
    intro a b
    simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map, Prod.mk.injEq]
    exact ⟨by rintro ⟨⟨a', b'⟩, h, rfl, rfl⟩; simpa using h, fun h => ⟨_, h, rfl, by simp⟩⟩
  have hw : ∀ (a : Fin g ⊕ Fin g ⊕ Fin m) (b : Bool), (a, b) ∈ wd g m ↔ (b = true ∨ ∀ c, a ≠ Sum.inr (Sum.inr c)) := by
    rintro (i | i | c) (_ | _) <;> simp [wd, List.mem_ofFn]
  have hall : ∀ (a : Fin g ⊕ Fin g ⊕ Fin m) (b : Bool), ∃ j, (a, b) ∈ v j := by
    intro a b
    by_cases h : (a, !b) ∈ wd g m
    · exact ⟨Fin.last m, by simpa [v, hm] using h⟩
    · rw [hw] at h
      push Not at h
      obtain ⟨h1, c, rfl⟩ := h
      exact ⟨c.castSucc, by simpa [v] using h1⟩
  refine ⟨v, ⟨List.nodup_flatten.2 ⟨?_, ?_⟩, fun _ a b _ => hall a _⟩, fun G _ α β x h c => ?_⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    refine Fin.lastCases ?_ (fun c => by simp [v]) j
    simp only [v, Fin.snoc_last, FreeGroup.invRev, List.nodup_reverse]
    exact (as_wd_nodup g m).map fun a b h => by
      simp only [Prod.mk.injEq, Bool.not_inj_iff] at h
      exact Prod.ext h.1 h.2
  · rw [List.pairwise_ofFn]
    intro i j hij
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
    simp only [v, Fin.snoc_castSucc, List.singleton_disjoint]
    revert hij
    refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j
    · simp [hm, hw]
    · simpa using (Fin.castSucc_lt_castSucc_iff.1 hij).ne
  · refine Fin.lastCases ?_ (fun c => by simp [v, as_ev_eq, bs]) c
    have e : ev (bs α β x) (FreeGroup.invRev (wd g m)) = (ev (bs α β x) (wd g m))⁻¹ := by
      unfold ev
      rw [← FreeGroup.inv_mk, map_inv]
    simp only [v, Fin.snoc_last]
    rw [e]
    unfold rel at h
    rw [List.ofFn_succ', List.prod_concat, ← mul_assoc] at h
    rw [eq_inv_of_mul_eq_one_right h, as_ev_eq]
    simp [wd, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def, bs, mul_assoc]

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
