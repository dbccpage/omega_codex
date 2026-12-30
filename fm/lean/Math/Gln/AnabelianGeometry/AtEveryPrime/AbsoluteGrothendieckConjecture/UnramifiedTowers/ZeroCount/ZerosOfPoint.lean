import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.ZeroCount.ZerosOfPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FormZeroCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_distinct_zeros_of_point_atEveryPrime (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) {g : Fin (M.d + 1) → T.KK} (hz : z.Alg A) (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g)
    (hne : g ≠ 0) : ∃ (m : ℕ) (f : Fin (m + 1) → T.M M.V), LinearIndependent (Qb p) f ∧
      (∀ a : T.M M.V, (a : T.KK) ∈ Submodule.span (Qb p) (Set.range g) → a ∈ Submodule.span (Qb p) (Set.range f)) ∧
      (∀ j, g j ∈ T.M M.V) ∧ ∀ N : ℕ, (N : ℤ) ≤ FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f →
        ∃ io : Fin N → (T.KK →+* z.G.CC), (∀ i : Fin N, W83.IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g (io i)) ∧
          ∀ i i' : Fin N, (∀ a ∈ T.M M.V, io i a = io i' a) → i = i' := by
  classical
  have hW := (W82.towerBranchPoint_hypotheses_atEveryPrime p).h
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have := (hW.gal X A T.toPre0AtEveryPrime M.V hV).1
  have := (hW.gal X A T.toPre0AtEveryPrime M.V hV).2.1
  have hw := (algebraicFormsSpan_holds₉_atEveryPrime p hW X A M z hz).1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, characterDifferential_mem_atEveryPrime hW.gal hW.om T hV (hw l) (hg l)⟩
  obtain ⟨m', f, hfi, hfs⟩ : ∃ (m : ℕ) (f : Fin m → T.M M.V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g0)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g0)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g0))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  rcases m' with _ | m
  · refine (hne (funext fun l => ?_)).elim
    have h1 : g0 l ∈ Submodule.span (Qb p) (Set.range f) := hfs ▸ Submodule.subset_span ⟨l, rfl⟩
    have h2 : g0 l = 0 := by simpa using h1
    exact congrArg Subtype.val h2
  refine ⟨m, f, hfi, fun a ha => ?_, fun j => (g0 j).2, fun N hN => ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
    have : a = ∑ j, c j • g0 j := Subtype.ext (by
      rw [← hc, IntermediateField.coe_sum]
      rfl)
    rw [hfs, this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨hfin, hcard, -⟩ := orbitCountBound_holds₅ (Qb p) (T.M M.V) z.G.CC _ _ g0 z.G.θ f (algebraicIndependent_theta_over_algClosure z.G) hfi m.succ_pos hfs
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  have hle : N ≤ hfin.toFinset.card := by omega
  let e := hfin.toFinset.equivFin.symm
  have he : ∀ i, (e i).1 ∈ HyperplanePointSet (Qb p) g0 z.G.θ := fun i => hfin.mem_toFinset.mp (e i).2
  have hcls : ∀ i, ∃ io : T.KK →+* z.G.CC, (∀ a : T.M M.V, io a = (e i).1 a) ∧ W83.IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io := fun i => by
    letI : Algebra (T.M M.V) z.G.CC := ((e i).1 : T.M M.V →+* z.G.CC).toAlgebra
    let j : T.KK →ₐ[T.M M.V] z.G.CC := IsAlgClosed.lift
    have hj : ∀ a : T.M M.V, (j : T.KK →+* z.G.CC) a = (e i).1 a := fun a => j.commutes a
    exact ⟨j, hj, fun s => (hj (algebraMap (Qb p) (T.M M.V) s)).trans ((e i).1.commutes s),
      Eq.trans (Finset.sum_congr rfl fun l _ => congrArg (z.G.θ l * ·) (hj (g0 l))) (he i)⟩
  choose io c1 c2 using hcls
  refine ⟨fun i => io (Fin.castLE hle i), fun i => c2 _, fun i i' h => Fin.castLE_injective hle
    (e.injective (Subtype.ext (AlgHom.ext fun a => ?_)))⟩
  rw [← c1, ← c1]
  exact h a a.2

theorem transcendental_tower_x_atEveryPrime (T : Pre0AtEveryPrime A) : Transcendental (Qb p) T.x := by
  have h : Transcendental (Qb p) (RatFunc.X : RatFunc (Qb p)) := RatFunc.transcendental_X
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 h

theorem not_ratiosGenerateField_of_proportional_atEveryPrime (T : Pre0AtEveryPrime A) {S : Set T.KK} (hS : RatiosGenerateFieldAtEveryPrime T S) (f : T.KK) (hf : ∀ g ∈ S, ∃ c : Qb p, g = c • f) :
    False := by
  have h1 : IntermediateField.adjoin (Qb p) {z : T.KK | ∃ g ∈ S, ∃ g' ∈ S, z = g / g'} ≤ ⊥ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨c, rfl⟩ := hf a ha
    obtain ⟨c', rfl⟩ := hf b hb
    by_cases h0 : f = 0
    · simp [h0]
    refine IntermediateField.mem_bot.2 ⟨c / c', ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_right _ _ h0, map_div₀]
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (hS T.x ((T.M ⊤).algebraMap_mem RatFunc.X)))
  exact transcendental_tower_x_atEveryPrime T (hc ▸ isAlgebraic_algebraMap c)

theorem zeros_of_point_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.Zer_Cut_atEveryPrime p := by
  intro X A T M z g hz hg hB
  have hne : g ≠ 0 := fun h => not_ratiosGenerateField_of_proportional_atEveryPrime T.toPre0AtEveryPrime hB 0 (by rintro _ ⟨j, rfl⟩; exact ⟨0, by simp [h]⟩)
  have := ((W82.towerBranchPoint_hypotheses_atEveryPrime p).h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨m, f, h1, h2, h3, h4⟩ := exists_distinct_zeros_of_point_atEveryPrime T z hz hg hne
  have hm : 1 ≤ m := by
    rcases m with _ | m
    · refine (not_ratiosGenerateField_of_proportional_atEveryPrime T.toPre0AtEveryPrime hB (f 0) ?_).elim
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h2 ⟨g j, h3 j⟩ (Submodule.subset_span ⟨j, rfl⟩))
      refine ⟨c 0, ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
      exact (congrArg Subtype.val hc).symm
    · omega
  obtain ⟨io, h5, -⟩ := h4 1 (le_trans (by exact_mod_cast hm) (FunctionFieldAdelesRiemannRoch.le_sysDeg_and_rational_of_eq f h1 hm).1)
  exact ⟨hne, io 0, h5 0⟩

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.FormZeroCount
