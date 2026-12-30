import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.SinglePole

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res Classical
open scoped IntermediateField
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {U : Ultrafilter ℕ} {μ : (ℕ → k) →+* K} {T : ℕ → BranchedGaloisCover k Q} {L : Type} [Field L] [Algebra K L] {af : Q →* RingAut L}
  {B : Subring (∀ l, (T l).KK)} {ν : B →+* L} {g : ℕ}

theorem limit_map_eq_iff_eventually_eq (h0 : U0 U μ T af B ν) (f f' : B) : ν f = ν f' ↔ ∀ᶠ l in U, f.1 l = f'.1 l := by
  rw [← sub_eq_zero, ← map_sub, h0.ker]
  simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero]

theorem algebraMap_seq_mem_bounded (hK : DegreesAndPolesOnLevel k Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (h0 : U0 U μ T af B ν) (c : ℕ → k) :
    (fun l => algebraMap k (T l).KK (c l)) ∈ B :=
  (h0.mem _).2 ⟨⊤, 0, Eventually.of_forall fun l => ⟨algebraMap_mem _ _,
    ((((hK _ _ ⊤ g (T l).lin (hT l).1).2.1 _ (algebraMap_mem _ _)).1).2 ⟨_, rfl⟩).le⟩⟩

theorem mv_one_refl {k L : Type} [Field k] [Field L] [Algebra k L] (af : Q →* RingAut L) (O : Place k L) : ProfiniteSurfaceGroupLocal.MapsPlaceTo af 1 O O :=
  fun z => by simp

theorem exists_poles_eq_orbit (hK : DegreesAndPolesOnLevel k Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (h0 : U0 U μ T af B ν) (N : OpenSubgroup Q)
    (O : ∀ l, Place k (T l).KK) : ∃ f : B, ∀ l (O' : Place k (T l).KK), f.1 l ∉ O'.1 ↔ ∃ d ∈ N, ProfiniteSurfaceGroupLocal.MapsPlaceTo (T l).af d (O l) O' := by
  have := fun l => (hK _ _ N _ (T l).lin (mem_lev (T l) (hT l) hg N N.isOpen)).2.2.2.2.2.1 (O l) _ (Nat.lt_succ_self _)
  choose f h1 h2 h3 using this
  exact ⟨⟨f, (h0.mem _).2 ⟨N, _, Eventually.of_forall fun l => ⟨h1 l, (h2 l).le⟩⟩⟩, h3⟩

theorem exists_limit_place (hK : DegreesAndPolesOnLevel k Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (hμ : Function.Surjective μ) (h0 : U0 U μ T af B ν)
    (O : ∀ l, Place k (T l).KK) : ∃ P : Place K L, ∀ f, ν f ∈ P.1 ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1 := by
  let A : Subring B :=
    { carrier := {f | ∀ᶠ l in U, f.1 l ∈ (O l).1}
      mul_mem' := fun ha hb => (ha.and hb).mono fun l h => mul_mem h.1 h.2
      one_mem' := Eventually.of_forall fun l => one_mem (O l).1
      add_mem' := fun ha hb => (ha.and hb).mono fun l h => add_mem h.1 h.2
      zero_mem' := Eventually.of_forall fun l => zero_mem (O l).1
      neg_mem' := fun ha => Eventually.mono ha fun l h => neg_mem h }
  have hA : ∀ f, ν f ∈ A.map ν ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1 := fun f =>
    ⟨fun ⟨f', h1, h2⟩ => (Eventually.and h1 ((limit_map_eq_iff_eventually_eq h0 _ _).1 h2)).mono fun l h => h.2 ▸ h.1, fun h => ⟨f, h, rfl⟩⟩
  refine ⟨⟨ValuationSubring.ofSubring (A.map ν) fun y => ?_, fun c => ?_, fun ht => ?_⟩, hA⟩
  · by_cases hy : y = 0
    · exact Or.inl (hy ▸ zero_mem _)
    obtain ⟨f, rfl⟩ := h0.sur y
    obtain ⟨f', hf'⟩ := h0.sur (ν f)⁻¹
    have h1 : ν (f * f') = ν 1 := by rw [map_mul, hf', map_one, mul_inv_cancel₀ hy]
    rw [← hf', hA, hA, ← Ultrafilter.eventually_or]
    refine ((limit_map_eq_iff_eventually_eq h0 _ _).1 h1).mono fun l h => ?_
    have h2 : f'.1 l = (f.1 l)⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [h2]
    exact (O l).1.mem_or_inv_mem _
  · obtain ⟨c, rfl⟩ := hμ c
    rw [← h0.cst ⟨_, algebraMap_seq_mem_bounded hK hT h0 c⟩ c fun _ => rfl]
    exact (hA _).2 (Eventually.of_forall fun l => (O l).2.1 _)
  · obtain ⟨f, hf⟩ := exists_poles_eq_orbit hK hT hg h0 ⊤ O
    have h1 : ν f ∈ A.map ν := SetLike.ext_iff.1 ht (ν f) |>.2 trivial
    obtain ⟨l, hl⟩ := ((hA f).1 h1).exists
    exact (hf l (O l)).2 ⟨1, one_mem _, mv_one_refl _ _⟩ hl

theorem nonempty_place_level (hK : DegreesAndPolesOnLevel k Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (l : ℕ) : Nonempty (Place k (T l).KK) := by
  obtain ⟨-, h2, h3, -, -, -, u, hu, -, -, h4, -⟩ := hK _ _ ⊤ g (T l).lin (hT l).1
  by_contra hn
  have := (h2 u hu).1.2 (h3 u fun O => (hn ⟨O⟩).elim)
  omega

theorem exists_place_seq_mem_iff_eventually (hK : DegreesAndPolesOnLevel k Q) (hK' : DegreesAndPolesOnLevel K Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (hμ : Function.Surjective μ)
    (h0 : U0 U μ T af B ν) {n : ℕ} (hn : IsFunctionFieldOfGenus K (fx K af ⊤) n) (P : Place K L) :
    ∃ O : ∀ l, Place k (T l).KK, ∀ f, ν f ∈ P.1 ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1 := by
  obtain ⟨y, -, -, hy⟩ := (hK' L af ⊤ n h0.lin hn).2.2.2.2.2.1 P _ (Nat.lt_succ_self _)
  obtain ⟨f, rfl⟩ := h0.sur y
  have h1 : ∀ l, ∃ (O : Place k (T l).KK) (c : k), f.1 l ∈ O.1 → algebraMap k _ c = f.1 l := fun l => by
    by_cases h : ∀ O : Place k (T l).KK, f.1 l ∈ O.1
    · obtain ⟨c, hc⟩ := (hK _ _ ⊤ g (T l).lin (hT l).1).2.2.1 _ h
      exact ⟨(nonempty_place_level hK hT l).some, c, fun _ => hc⟩
    · obtain ⟨O, hO⟩ := not_forall.1 h
      exact ⟨O, 0, fun h => (hO h).elim⟩
  choose O c hc using h1
  obtain ⟨P', hP'⟩ := exists_limit_place hK hT hg hμ h0 O
  have h2 : ν f ∉ P'.1 := fun h => by
    refine (hy P).2 ⟨1, one_mem _, mv_one_refl _ _⟩ ?_
    rw [← (limit_map_eq_iff_eventually_eq h0 ⟨_, algebraMap_seq_mem_bounded hK hT h0 c⟩ f).2 (((hP' f).1 h).mono hc), h0.cst _ c fun _ => rfl]
    exact P.2.1 _
  obtain ⟨d, -, hd⟩ := (hy P').1 h2
  refine ⟨fun l => placeComapAction (T l).lin d (O l), fun f => ?_⟩
  rw [hd, ← h0.eqv f ⟨_, h0.act f d⟩ d fun _ => rfl, hP']
  rfl

theorem limitTower_eq_one_of_fixes_place (hK : DegreesAndPolesOnLevel k Q) (hK' : DegreesAndPolesOnLevel K Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (hμ : Function.Surjective μ)
    (h0 : U0 U μ T af B ν) {n : ℕ} (hn : IsFunctionFieldOfGenus K (fx K af ⊤) n) (P : Place K L) (q : Q) (hq : ProfiniteSurfaceGroupLocal.MapsPlaceTo af q P P) : q = 1 := by
  by_contra h1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) (U := {q}ᶜ) isOpen_compl_singleton
    (fun h => h1 (Set.mem_singleton_iff.1 h).symm)
  obtain ⟨O, hO⟩ := exists_place_seq_mem_iff_eventually hK hK' hT hg hμ h0 hn P
  obtain ⟨f, hf⟩ := exists_poles_eq_orbit hK hT hg h0 N.toOpenSubgroup O
  have h2 : ν f ∉ P.1 := fun h => by
    obtain ⟨l, hl⟩ := ((hO f).1 h).exists
    exact (hf l (O l)).2 ⟨1, one_mem _, mv_one_refl _ _⟩ hl
  rw [hq, ← h0.eqv f ⟨_, h0.act f q⟩ q fun _ => rfl, hO, ← Ultrafilter.eventually_not] at h2
  obtain ⟨l, hl⟩ := h2.exists
  obtain ⟨d, hd, h3⟩ := (hf l (placeComapAction (T l).lin q (O l))).1 hl
  have h4 : q * d = 1 := (hT l).2 (O l) _ fun z => by rw [h3 z, map_mul]; rfl
  have h5 : q ∈ N := by
    rw [eq_inv_of_mul_eq_one_left h4]
    exact inv_mem hd
  exact hN h5 rfl

theorem limitTower_linearIndependent_of_forall_linearIndependent (hK : DegreesAndPolesOnLevel k Q) (hT : ∀ l, (T l).IsFreeOnPlacesWithGenus g) (hμ : Function.Surjective μ) (hμ0 : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0)
    (h0 : U0 U μ T af B ν) {r : ℕ} (f : Fin r → B) (hf : ∀ l, LinearIndependent k fun i => (f i).1 l) :
    LinearIndependent K fun i => ν (f i) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  choose c hc using fun i => hμ (a i)
  have h1 : ν (∑ i, ⟨_, algebraMap_seq_mem_bounded hK hT h0 (c i)⟩ * f i) = 0 := by
    rw [map_sum, ← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, h0.cst _ (c i) fun _ => rfl, hc, Algebra.smul_def]
  rw [← hc, hμ0]
  refine ((h0.ker _).1 h1).mono fun l hl => Fintype.linearIndependent_iff.1 (hf l) (fun i => c i l) ?_ i
  rw [← hl, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
end ProPGrothendieck.SurfaceActionLimitTower.C
