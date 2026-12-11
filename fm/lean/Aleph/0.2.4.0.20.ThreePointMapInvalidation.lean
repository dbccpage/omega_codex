import Aleph.«0.0.2.3.2.DiffInterface»

/-!
# Aleph.«0.2.4.0.20.ThreePointMapInvalidation»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ThreePointMapInvalidation.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

namespace DiffInterface

namespace ClosureStep

variable {X R : Type} {S : Stage X R} {G : StageMaps S}

/-- Every original map preserves the refined zero relation on live inputs. -/
def PreservesMaps (C : ClosureStep S G) : Prop :=
  ∀ f ∈ G.maps, ∀ x y, S.live x → S.live y →
    ZeroRel C.obs' x y → ZeroRel C.obs' (f x) (f y)

theorem preservesMaps_iff_exists_stageMaps (C : ClosureStep S G) :
    C.PreservesMaps ↔ ∃ H : StageMaps C.apply, H.maps = G.maps := by
  constructor
  · intro h
    let H : StageMaps C.apply :=
      { maps := G.maps
        id_mem := G.id_mem
        live_pres := G.live_pres
        retained_pres := G.retained_pres
        guarded_pres := G.guarded_pres
        zero_pres := h }
    exact ⟨H, rfl⟩
  · intro h f hf x y hx hy hz
    obtain ⟨H, hmaps⟩ := h
    have hf' : f ∈ H.maps := by
      rw [hmaps]
      exact hf
    exact H.zero_pres f hf' x y hx hy hz

end ClosureStep

namespace ThreePoint

def oldView (_ : Fin 3) : Nat := 0

def newView (x : Fin 3) : Nat :=
  if x = 2 then 1 else 0

def g (x : Fin 3) : Fin 3 :=
  if x = 1 then 2 else if x = 2 then 1 else 0

def D (x y : Fin 3) : Prop :=
  (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)

def S : Stage (Fin 3) (Nat × Nat) where
  live := fun _ => True
  retained := fun _ _ => True
  guarded := D
  obs := kernelObs oldView

private theorem old_zero (x y : Fin 3) : ZeroRel S.obs x y := rfl

private theorem D_symm (x y : Fin 3) (h : D x y) : D y x := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inr ⟨hy, hx⟩
  · exact Or.inl ⟨hy, hx⟩

private theorem D_offdiag (x y : Fin 3) (h : D x y) : x ≠ y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem D_preserved_by_g (x y : Fin 3) (h : D x y) :
    D (g x) (g y) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private theorem D_separated (x y : Fin 3) (h : D x y) :
    ¬ ZeroRel (kernelObs newView) x y := by
  change newView x ≠ newView y
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def declared : List (Fin 3 → Fin 3) :=
  [fun x => x, g]

private theorem declared_preserve_D (f : Fin 3 → Fin 3)
    (hf : f ∈ declared) (x y : Fin 3) (h : D x y) :
    D (f x) (f y) := by
  change f ∈ [fun x => x, g] at hf
  rcases List.mem_cons.mp hf with rfl | ht
  · exact h
  · rcases List.mem_cons.mp ht with rfl | hn
    · exact D_preserved_by_g x y h
    · cases hn

def G : StageMaps S where
  maps := declared
  id_mem := by
    change (fun x : Fin 3 => x) ∈ [fun x => x, g]
    exact List.mem_cons_self
  live_pres := fun _ _ _ _ => True.intro
  retained_pres := fun _ _ _ _ _ => True.intro
  guarded_pres := declared_preserve_D
  zero_pres := fun f _ x y _ _ _ => old_zero (f x) (f y)

def C : ClosureStep S G where
  D := D
  demands_active := fun x y h => ⟨True.intro, old_zero x y, h⟩
  demand_offdiag := D_offdiag
  map_saturated := ⟨D_symm, declared_preserve_D⟩
  obs' := kernelObs newView
  refines := fun x y _ => old_zero x y
  discharges := fun x y h _ => D_separated x y h

theorem no_active_after : ∀ x y, ¬ ActiveObstruction C.apply x y := by
  intro x y h
  have hd : C.D x y := by
    rcases h with ⟨_, _, hguard⟩
    exact hguard
  exact closure_kills_demanded C x y hd h

theorem g_mem : g ∈ G.maps := by
  change g ∈ [fun x => x, g]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The live zero-pair `(0, 1)` maps to the nonzero pair `(0, 2)`. -/
theorem g_zero_pres_counterexample :
    g ∈ G.maps ∧
    C.apply.live 0 ∧ C.apply.live 1 ∧
    ZeroRel C.apply.obs 0 1 ∧
    ¬ ZeroRel C.apply.obs (g 0) (g 1) := by
  refine ⟨g_mem, True.intro, True.intro, ?_, ?_⟩
  · rfl
  · change (0 : Nat) ≠ 1
    decide

theorem not_preservesMaps : ¬ C.PreservesMaps := by
  intro h
  obtain ⟨hg, hx, hy, hz, hn⟩ := g_zero_pres_counterexample
  exact hn (h g hg 0 1 hx hy hz)

theorem no_same_list_stageMaps :
    ¬ ∃ H : StageMaps C.apply, H.maps = G.maps :=
  fun h => not_preservesMaps
    ((ClosureStep.preservesMaps_iff_exists_stageMaps C).mpr h)

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem eq_of_preserves_g_and_separates
    (r : Fin 3 → Fin 3 → Prop) (hr : Equivalence r)
    (hmap : ∀ x y, r x y → r (g x) (g y))
    (h12 : ¬ r 1 2) :
    ∀ x y, r x y ↔ x = y := by
  have h01 : ¬ r 0 1 := by
    intro h
    have h02 : r 0 2 := hmap 0 1 h
    exact h12 (hr.trans (hr.symm h) h02)
  have h02 : ¬ r 0 2 := by
    intro h
    have h' : r 0 1 := hmap 0 2 h
    exact h01 h'
  intro x y
  constructor
  · intro h
    rcases fin3_cases x with rfl | rfl | rfl <;>
      rcases fin3_cases y with rfl | rfl | rfl
    · rfl
    · exact False.elim (h01 h)
    · exact False.elim (h02 h)
    · exact False.elim (h01 (hr.symm h))
    · rfl
    · exact False.elim (h12 h)
    · exact False.elim (h02 (hr.symm h))
    · exact False.elim (h12 (hr.symm h))
    · rfl
  · intro h
    subst y
    exact hr.refl x

end ThreePoint
end DiffInterface

#print axioms DiffInterface.ClosureStep.PreservesMaps
#print axioms DiffInterface.ClosureStep.preservesMaps_iff_exists_stageMaps
#print axioms DiffInterface.ThreePoint.oldView
#print axioms DiffInterface.ThreePoint.newView
#print axioms DiffInterface.ThreePoint.g
#print axioms DiffInterface.ThreePoint.D
#print axioms DiffInterface.ThreePoint.S
#print axioms DiffInterface.ThreePoint.G
#print axioms DiffInterface.ThreePoint.C
#print axioms DiffInterface.ThreePoint.no_active_after
#print axioms DiffInterface.ThreePoint.g_mem
#print axioms DiffInterface.ThreePoint.g_zero_pres_counterexample
#print axioms DiffInterface.ThreePoint.not_preservesMaps
#print axioms DiffInterface.ThreePoint.no_same_list_stageMaps
#print axioms DiffInterface.ThreePoint.eq_of_preserves_g_and_separates
