import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LimitOfPlaces

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res Classical
open scoped IntermediateField
section
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {U : Ultrafilter ℕ} {μ : (ℕ → k) →+* K} {T : ℕ → BranchedGaloisCover k Q} {L : Type} [Field L] [Algebra K L] {af : Q →* RingAut L}
  {B : Subring (∀ l, (T l).KK)} {ν : B →+* L} {g : ℕ}

theorem ut0_le (hK : DegreesAndPolesOnLevel k Q) (hK' : DegreesAndPolesOnLevel K Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (hμ : Function.Surjective μ)
    (hμ0 : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (h0 : U0 U μ T af B ν) (hd : UltraproductDegreeBound (K := K) U T af B ν) {n : ℕ}
    (hn : IsFunctionFieldOfGenus K (fx K af ⊤) n) : n ≤ g := by
  let O := fun l => (nonempty_place_level hK hT l).some
  obtain ⟨P, hP⟩ := exists_limit_place hK hT hg hμ h0 O
  choose f h1 h2 h3 h4 using fun l => exists_linearIndependent_hasOnlyPoleBelow (T l).lin (hT l).1 (O l) (2 * (n + g)) (by omega)
  have h5 : ∀ l i, dN k (T l).af ⊤ (f l i) ≤ 2 * (n + g) := fun l i => (h4 l i).elim
    (fun h => (((hK _ _ ⊤ g (T l).lin (hT l).1).2.1 _ (h2 l i)).1.2 h).trans_le (Nat.zero_le _)) id
  let F : Fin (2 * (n + g) + 1 - g) → B := fun i =>
    ⟨fun l => f l i, (h0.mem _).2 ⟨⊤, _, Eventually.of_forall fun l => ⟨h2 l i, h5 l i⟩⟩⟩
  have := card_add_le_of_linearIndependent_hasOnlyPoleBelow h0.lin hn P (2 * (n + g)) (by omega) _ (limitTower_linearIndependent_of_forall_linearIndependent hK hT hμ hμ0 h0 F h1) fun i =>
    ⟨(h0.lev (F i) ⊤).2 ⟨_, Eventually.of_forall fun l => ⟨h2 l i, h5 l i⟩⟩, fun P' hi z hz => ?_, ?_⟩
  · omega
  · obtain ⟨O', hO'⟩ := exists_place_seq_mem_iff_eventually hK hK' hT hg hμ h0 hn P'
    obtain ⟨z, rfl⟩ := h0.sur z
    obtain ⟨D, hD⟩ := (h0.lev z ⊤).1 hz
    rw [hO', ← Ultrafilter.eventually_not] at hi
    rw [hP, hO']
    exact eventually_congr ((hi.and hD).mono fun l hl => h3 l i (O' l) hl.1 _ hl.2.1)
  · have h6 : ∀ᶠ l in U, ∃ D ∈ Set.Iic (2 * (n + g)), dN k (T l).af ⊤ (f l i) = D :=
      Eventually.of_forall fun l => ⟨_, h5 l i, rfl⟩
    obtain ⟨D, hD, h7⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 h6
    exact (hd (F i) ⊤ D (h7.mono fun l hl => ⟨h2 l i, hl⟩)).trans_le hD
end

theorem allUltraproductTowerBase_of_levelDegree : allTowerSecondProperty → allBoundedDegreeSequences → allUltraproductLevelDegree → allUltraproductTowerBase := by
  intro hKD ha hd p _ k _ _ _ K _ _ _ Q _ _ _ _ _ _ g a b hs U μ T hμ hμ0 hT
  obtain ⟨L, _, _, af, B, ν, h0⟩ := ha p k K Q a b hs U μ T hμ hμ0 hT
  obtain ⟨h1, h2⟩ := hd p k K Q a b hs U μ T hμ hμ0 hT L af B ν h0
  obtain ⟨n, hn⟩ := h2 ⊤
  have hg : 2 ≤ g := hs.2.2.1
  have hK := hKD k Q
  have hK' := hKD K Q
  have hf := limitTower_eq_one_of_fixes_place hK hK' hT hg hμ h0 hn
  obtain ⟨P, -⟩ := exists_limit_place hK hT hg hμ h0 fun l => (nonempty_place_level hK hT l).some
  let T' : BranchedGaloisCover K Q := ⟨L, af, h0.lin, (injective_iff_map_eq_one af).2 fun q hq => hf P q fun z => by rw [hq]; rfl, ⟨n, hn⟩,
    ⟨∅, fun O d h3 h4 => (h3 (hf O d h4)).elim⟩⟩
  have h3 := functionFieldTower_RK p K Q a b hs T' n ∅ hn fun O d h3 h4 => (h3 (hf O d h4)).elim
  have h4 := ut0_le hK hK' hT hg hμ hμ0 h0 h1 hn
  obtain rfl : n = g := by
    rw [Finset.card_empty] at h3
    omega
  exact ⟨T', B, ν, ⟨h0.mem, h0.sur, h0.ker, h0.cst, h0.eqv, h1, exists_place_seq_mem_iff_eventually hK hK' hT hg hμ h0 hn⟩, hn, hf⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
