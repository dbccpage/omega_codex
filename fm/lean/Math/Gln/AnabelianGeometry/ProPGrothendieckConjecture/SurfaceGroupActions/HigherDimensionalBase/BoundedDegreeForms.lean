import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical

def vanishingBoundedDegreeForms {k : Type} [Field k] {d : ℕ} (e : ℕ) (S : Finset (Fin d → k)) : Submodule k (restrictTotalDegree (Fin d) k e) where
  carrier := {f | ∀ y ∈ S, eval y f.1 = 0}
  zero_mem' := fun y _ => by simp
  add_mem' := fun {f g} a b y h => by simp [a y h, b y h]
  smul_mem' := fun c f a y h => by simp [smul_eval, a y h]

theorem seq_of_sml : SmallSetProperties → GenericSequenceInNonSmallSet := fun hS k _ _ _ _ d N hN => by
  obtain ⟨-, s2, s3, s4, -⟩ := hS k d
  have nx : ∀ T : Finset (Fin d → k), ∃ y : N, ∀ e, ∀ S ⊆ T, vanishingBoundedDegreeForms e S ≠ ⊥ → ∃ f ∈ vanishingBoundedDegreeForms e S, eval y.1 f.1 ≠ 0 := fun T => by
    have : ∀ q : ℕ × T.powerset, ∃ f : MvPolynomial (Fin d) k, f ≠ 0 ∧ (vanishingBoundedDegreeForms q.1 q.2.1 ≠ ⊥ → ∃ g ∈ vanishingBoundedDegreeForms q.1 q.2.1, g.1 = f) := fun q => by
      by_cases c : vanishingBoundedDegreeForms q.1 q.2.1 = ⊥
      · exact ⟨1, one_ne_zero, fun n => (n c).elim⟩
      · obtain ⟨g, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c
        exact ⟨g.1, fun e => n (Subtype.ext e), fun _ => ⟨g, m, rfl⟩⟩
    choose f f0 hf using this
    obtain ⟨y, o, n⟩ := Set.not_subset.1 fun h => hN (s2 N _ h (s3 _ _ fun q => s4 _ (f0 q)))
    refine ⟨⟨y, o⟩, fun e S h c => ?_⟩
    obtain ⟨g, m, r⟩ := hf (e, ⟨S, Finset.mem_powerset.2 h⟩) c
    exact ⟨g, m, fun z => n (Set.mem_iUnion.2 ⟨(e, ⟨S, Finset.mem_powerset.2 h⟩), r ▸ z⟩)⟩
  choose nx hx using nx
  let T : ℕ → Finset (Fin d → k) := fun l => Nat.rec ∅ (fun _ A => insert (nx A).1 A) l
  refine ⟨fun l => nx (T l), fun f f0 => ?_⟩
  let W : ℕ → Submodule k _ := fun l => vanishingBoundedDegreeForms f.totalDegree ((T l).filter fun y => eval y f = 0)
  have an : Antitone W := antitone_nat_of_succ_le fun l g m y h =>
    m y (Finset.filter_subset_filter _ (Finset.subset_insert _ _) h)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := k) ⟨fun l => OrderDual.toDual (W l), an⟩
  refine eventually_atTop.2 ⟨n, fun l hl z => ?_⟩
  have e : W l = W (l + 1) := (hn l hl).symm.trans (hn _ (hl.trans l.le_succ))
  obtain ⟨g, m, r⟩ := hx (T l) f.totalDegree _ (Finset.filter_subset (fun y => eval y f = 0) _) fun b => f0 (congrArg Subtype.val
    ((Submodule.eq_bot_iff _).1 b ⟨f, (mem_restrictTotalDegree _ _ _).2 le_rfl⟩ fun y h => (Finset.mem_filter.1 h).2))
  exact r ((e.le m) _ (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, z⟩))
end ProPGrothendieck.SurfaceActionLimitTower.M
