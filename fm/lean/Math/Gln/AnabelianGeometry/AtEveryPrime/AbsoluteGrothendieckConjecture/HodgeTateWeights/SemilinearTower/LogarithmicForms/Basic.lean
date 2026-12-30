import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.BranchPlacesFinite

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def negBranchDivisor₅AtEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V) :=
  ∑ b ∈ (branch_places_finite_atEveryPrime T V hV).toFinset, Finsupp.single b (-1)

open Classical in
theorem negBranchDivisor_apply₄_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (b : Place (Qb p) (T.M V)) :
    negBranchDivisor₅AtEveryPrime T V hV b = if b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V then -1 else 0 := by
  unfold negBranchDivisor₅AtEveryPrime
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (branch_places_finite_atEveryPrime T V hV).toFinset b (fun _ => (-1 : ℤ))]
  simp

theorem ordw_bounds_iff_mem_space_negBranchDivisor_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : PreAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (z : T.M V) :
    (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) ↔ z ∈ FunctionFieldAdelesRiemannRoch.WW (negBranchDivisor₅AtEveryPrime T V hV) := by
  classical
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    refine Or.inr fun b => ?_
    obtain ⟨O, hO⟩ := exists_place_comap_fixed_field_eq_atEveryPrime T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    rw [negBranchDivisor_apply₄_atEveryPrime]
    by_cases hb : b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V
    · rw [if_pos hb]; exact (h b O ν hO hν).1
    · rw [if_neg hb]
      refine (h b O ν hO hν).2 ?_
      by_contra hne
      exact hb ⟨O, ν, hO, hν, hne⟩
  · intro h b O ν hO hν
    rcases h with h | h
    · subst h; simp [FunctionFieldAdelesRiemannRoch.ordw_zero_eq_zero]
    have h1 := h b
    rw [negBranchDivisor_apply₄_atEveryPrime] at h1
    by_cases hb : b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V
    · rw [if_pos hb] at h1
      exact ⟨h1, fun h1' => absurd h1' (gen_ne_one_of_mem_branch_places₂_atEveryPrime hGal hV hb hO hν)⟩
    · rw [if_neg hb] at h1
      exact ⟨by omega, fun _ => h1⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_basis_logarithmic_forms₂_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : PreAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) :
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧ ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z) := by
  set D := negBranchDivisor₅AtEveryPrime T V hV
  set W := Submodule.span (Qb p) (FunctionFieldAdelesRiemannRoch.WW D)
  have hfin : FiniteDimensional (Qb p) W := ((FunctionFieldAdelesRiemannRoch.riemannRochTheorem_holds (Qb p) (T.M V)) D).2.1
  have hset : (W : Set (T.M V)) = FunctionFieldAdelesRiemannRoch.WW D := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).2.2 D).2
  let b := Module.finBasis (Qb p) W
  refine ⟨Module.finrank (Qb p) W, fun i => (b i : T.M V), ?_, fun z => ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · have hspan : Submodule.span (Qb p) (Set.range fun i => (b i : T.M V)) = W := by
      have : (Set.range fun i => (b i : T.M V)) = W.subtype '' Set.range b := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hspan, ordw_bounds_iff_mem_space_negBranchDivisor_atEveryPrime hGal T V hV z, ← hset]
    rfl

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
