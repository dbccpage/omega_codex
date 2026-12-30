import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.CompositeSteps

namespace AbsoluteGrothendieck.W77.ClassPeriods
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X} {Φ : Fam A}

theorem anc_of_anc_parent {m l : ℕ} {x : Φ.I (m + 1)} {x' : Φ.I l} (h : Φ.IsAncestor₆ (Φ.par m x) l x') : Φ.IsAncestor₆ x l x' := by
  induction h with
  | refl => exact Fam.IsAncestor₆.step m x Fam.IsAncestor₆.refl
  | step l x' _ ih => exact Fam.IsAncestor₆.step l x' ih

theorem anc_composite_ancestor (l : ℕ) : ∀ n (x : Φ.I (l + n)), Φ.IsAncestor₆ x l (ppA Φ l n x)
  | 0, _ => Fam.IsAncestor₆.refl
  | n + 1, x => anc_of_anc_parent (m := l + n) (x := x) (anc_composite_ancestor l n _)

theorem exists_anc_succ_of_lt {m l : ℕ} {x : Φ.I m} {x' : Φ.I l} (h : Φ.IsAncestor₆ x l x') (hl : l < m) :
    ∃ x'', Φ.IsAncestor₆ x (l + 1) x'' ∧ Φ.par l x'' = x' := by
  cases h with
  | refl => exact absurd hl (lt_irrefl _)
  | step _ x'' h => exact ⟨x'', h, rfl⟩

theorem anc_map_of_parent_comm {i m l : ℕ} {T : ∀ l, Φ.I l → Φ.I l}
    (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) {x : Φ.I m} {x' : Φ.I l}
    (h : Φ.IsAncestor₆ x l x') : i ≤ l → Φ.IsAncestor₆ (T m x) l (T l x') := by
  induction h with
  | refl => exact fun _ => Fam.IsAncestor₆.refl
  | step l x' _ ih =>
    intro hl
    rw [← hT l hl]
    exact Fam.IsAncestor₆.step l _ (ih (by omega))

theorem exists_dvd_factorial_iterate_eq {α : Type} [Finite α] (S : Set α) (T : α → α) (hT : Function.Injective T)
    (hS : ∀ u ∈ S, T u ∈ S) (R : ℕ) (hR : S.ncard < R) (u : α) (hu : u ∈ S) :
    ∃ N, N ∣ R.factorial ∧ T^[N] u = u := by
  classical
  by_contra hc
  have hne : ∀ a b, a < b → b < R → T^[a] u ≠ T^[b] u := fun a b hab hb e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [add_assoc, Function.iterate_add_apply] at e
    exact hc ⟨d + 1, Nat.dvd_factorial (by omega) (by omega), ((hT.iterate a) e).symm⟩
  have hinj : Set.InjOn (fun a => T^[a] u) (Finset.range R : Set ℕ) := fun a ha b hb e => by
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (hne a b h (by simpa using hb))
    · exact h
    · exact absurd e.symm (hne b a h (by simpa using ha))
  have hmem : ∀ a, T^[a] u ∈ S := fun a => by
    induction a with
    | zero => exact hu
    | succ a ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have h1 : (((Finset.range R).image fun a => T^[a] u : Finset α) : Set α) ⊆ S := fun w hw => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    exact hmem a
  have h2 := Set.ncard_le_ncard h1
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_range] at h2
  omega

theorem iterate_parent_and_cluster_shift {α β : Type} {h : ℕ} (T : α → α) (par : α → β) (x : β) (clu : α → Fin h → ℤ_[p])
    (c : Fin h → ℤ_[p]) (d : ℤ_[p]) (hp : ∀ u, par u = x → par (T u) = x)
    (hs : ∀ u, par u = x → ∀ i, d ∣ clu (T u) i - (clu u i + c i)) (u : α) (hu : par u = x) (N : ℕ) :
    par (T^[N] u) = x ∧ ∀ i, d ∣ clu (T^[N] u) i - (clu u i + N * c i) := by
  induction N with
  | zero => exact ⟨hu, fun i => by simp⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨hp _ ih.1, fun i => ?_⟩
    have := dvd_add (hs _ ih.1 i) (ih.2 i)
    convert this using 1
    push_cast
    ring

end
end AbsoluteGrothendieck.W77.ClassPeriods
