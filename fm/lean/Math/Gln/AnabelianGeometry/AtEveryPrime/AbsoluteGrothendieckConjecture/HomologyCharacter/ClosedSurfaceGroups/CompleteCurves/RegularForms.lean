import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.RegularForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F g n)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem weightOne_mem_congr_atEveryPrime {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) (h : ∀ v ∈ V, w v = w' v) :
    w' ∈ SplitWeightOneHomsAtEveryPrime A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr fun v hv => (h v hv).symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, ?_⟩⟩
  · rw [← h v hv, ← h v' hv', ← h _ (V.mul_mem hv hv'), h2 v hv v' hv']
  · rw [← h v hv, ← h _ (h3 u hu v hv).1, (h3 u hu v hv).2]

theorem differential_of_eqOn_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} {g : T.KK} (hw : T.IsSplitFormOfHom V w g)
    (h : ∀ v ∈ V, w v = w' v) : T.IsSplitFormOfHom V w' g := by
  obtain ⟨n, c, P, h1, h2, h3⟩ := hw
  exact ⟨n, c, P, h1, fun v hv => (h v hv).symm.trans (h2 v hv), h3⟩

theorem exists_towerPlace_over₂_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.CrossedProductTowers.DE.exists_valuationSubring_comap_eq₁₆ (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

theorem inertia_generator_eq_one₂_atEveryPrime (T : PreAtEveryPrime A) {V : Subgroup X.F} {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) : ν = 1 := by
  have hν : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
  obtain ⟨-, h1, h2⟩ := (h.1 ν).1 hν
  have h1' : SemidirectProduct.inl ν ∈ T.E := h1
  have h3 := T.cusp O ⟨_, h1'⟩ rfl fun z => by simpa only [Pre0AtEveryPrime.a, dif_pos h1'] using h2 z
  exact SemidirectProduct.inl_injective ((congrArg Subtype.val h3).trans (map_one _).symm)

section
variable (hg : GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem differential_weightOne_unique_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) {g g' : T.KK} (h : T.IsSplitFormOfHom V w g) (h' : T.IsSplitFormOfHom V w g') :
    g = g' := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem differential_weightOne_exists_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) : ∃ g, T.IsSplitFormOfHom V w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem differential_add_algebraMap_mul_atEveryPrime {w w' : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) (hw' : w' ∈ SplitWeightOneHomsAtEveryPrime A V) {g g' : T.KK} (h : T.IsSplitFormOfHom V w g)
    (h' : T.IsSplitFormOfHom V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SplitWeightOneHomsAtEveryPrime A V ∧
      T.IsSplitFormOfHom V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem differential_sum_algebraMap_mul_atEveryPrime {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} {w0 : X.F → ℂ_[p]} (h0 : w0 ∈ SplitWeightOneHomsAtEveryPrime A V)
    (hw : ∀ j, w j ∈ SplitWeightOneHomsAtEveryPrime A V) (h : ∀ j, T.IsSplitFormOfHom V (w j) (g j)) (a : Fin n → Qb p) (S : Finset (Fin n)) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ SplitWeightOneHomsAtEveryPrime A V ∧
      T.IsSplitFormOfHom V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g0, hg0⟩ := differential_weightOne_exists_atEveryPrime hg ho T hV h0
    simpa using differential_add_algebraMap_mul_atEveryPrime hg ho T hV h0 h0 hg0 hg0 (-1)
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := differential_add_algebraMap_mul_atEveryPrime hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨weightOne_mem_congr_atEveryPrime h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      differential_of_eqOn_atEveryPrime _ h2 fun v _ => add_comm _ _⟩

theorem differential_eq_sum_of_spanning_family_atEveryPrime {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} (hw : ∀ j, w j ∈ SplitWeightOneHomsAtEveryPrime A V)
    (h : ∀ j, T.IsSplitFormOfHom V (w j) (g j)) {u : X.F → ℂ_[p]} (hu : u ∈ SplitWeightOneHomsAtEveryPrime A V) {z : T.KK} (hz : T.IsSplitFormOfHom V u z)
    {c : Fin n → Qb p} (hc : ∀ v ∈ V, u v = ∑ j, algebraMap (Qb p) ℂ_[p] (c j) * w j v) :
    z = ∑ j, algebraMap (Qb p) T.KK (c j) * g j :=
  differential_weightOne_unique_atEveryPrime hg ho T hV hu hz (differential_of_eqOn_atEveryPrime _ (differential_sum_algebraMap_mul_atEveryPrime hg ho T hV hu hw h c Finset.univ).2 fun v hv => (hc v hv).symm)

theorem differential_weightOne_regular_atEveryPrime [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) {g : T.KK}
    (h : T.IsSplitFormOfHom V w g) : ∃ g0 : T.M V, (g0 : T.KK) = g ∧ g0 ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V)) := by
  obtain ⟨g0, h0, h1⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  refine ⟨g0, h0, or_iff_not_imp_left.mpr fun hne b => ?_⟩
  obtain ⟨O, hO⟩ := exists_towerPlace_over₂_atEveryPrime T V b
  obtain ⟨ν, hν, -⟩ := ((hg X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
  refine ((h1 b O ν hO hν).1.resolve_left hne).2 ?_
  have h2 := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h2
  rw [inertia_generator_eq_one₂_atEveryPrime T hν]
  exact left_eq_add.mp h2

end

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms
