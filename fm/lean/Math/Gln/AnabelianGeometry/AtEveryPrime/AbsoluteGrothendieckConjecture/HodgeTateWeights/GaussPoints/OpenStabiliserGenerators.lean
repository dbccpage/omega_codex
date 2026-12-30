import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.OpenStabiliserGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X}

theorem dep_a_atEveryPrime (T : R.Pre0AtEveryPrime A) {d : X.F} (h : d ∈ T.D) (z : T.KK) :
    T.a d z = T.act ⟨SemidirectProduct.inl d, h⟩ z := by
  have h' : SemidirectProduct.inl d ∈ T.E := h
  simp only [R.Pre0AtEveryPrime.a, dif_pos h']

def dep_Gens_atEveryPrime (T : R.Pre0AtEveryPrime A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : R.ArithmeticSemidirectProductAtEveryPrime A).left ∈ V ∧ (((e : R.ArithmeticSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b

theorem dep_gens_atEveryPrime (hg : R.GaloisTheoryStatementAtEveryPrime p) (T : R.Pre0AtEveryPrime A) (V : Subgroup X.F) (B0 : Finset T.KK)
    (hV : IsOpen (V : Set X.F)) (hB0 : ∀ b ∈ B0, b ∈ T.M V) : ∃ B U, B0 ⊆ B ∧ dep_Gens_atEveryPrime T V B U := by
  classical
  have := (hg X A T V hV).1
  let bs := Module.finBasis (RatFunc (Qb p)) (T.M V)
  let B : Finset T.KK := B0 ∪ Finset.univ.image (fun i => ((bs i : T.M V) : T.KK)) ∪ {T.x}
  have hbB : ∀ i, ((bs i : T.M V) : T.KK) ∈ B := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hxB : T.x ∈ B := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hBM : ∀ b ∈ B, b ∈ T.M V := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hB0 b hb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
        exact (bs i).2
    · rw [Finset.mem_singleton.mp hb]
      exact (T.M V).algebraMap_mem RatFunc.X
  choose N U hN hU hact using T.cont
  obtain ⟨WN, hWN, hWNs⟩ := TowerFormsPoints.PT.pt_finOpen B N (fun b _ => hN b)
  obtain ⟨WU, hWU, hWUs⟩ := TowerFormsPoints.PT.pt_finOpen B U (fun b _ => hU b)
  obtain ⟨U1, hU1, hU1e⟩ := T.img (V ⊓ WN) (by rw [Subgroup.coe_inf]; exact hV.inter hWN)
  refine ⟨B, (U1 ⊓ WU).comap (padicInertiaSubgroup p).subtype, ?_, ?_, hBM, ?_, ?_⟩
  · intro b hb
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  · rw [Subgroup.coe_comap, Subgroup.coe_inf]
    exact (hU1.inter hWU).preimage continuous_subtype_val
  · intro a ha
    have hr : ∀ r : RatFunc (Qb p),
        algebraMap (RatFunc (Qb p)) T.KK r ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK) := by
      intro r
      refine IntermediateField.adjoin.mono (Qb p) _ _ ?_ (TowerFormsPoints.PT.pt_rat r)
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, Finset.mem_coe]
      exact hxB
    have key := congrArg (fun y : T.M V => (y : T.KK)) (bs.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at key
    rw [← key]
    refine IntermediateField.sum_mem _ (fun i _ => IntermediateField.mul_mem _ (hr _) ?_)
    exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (hbB i))
  · intro u hu
    have hu' : (u : padicAbsGaloisGroup p) ∈ U1 ⊓ WU := hu
    obtain ⟨e, he1, he2⟩ := hU1e _ hu'.1
    refine ⟨e, he1.1, he2, fun b hb => hact b e (hWNs b hb he1.2) ?_⟩
    rw [he2]
    exact hWUs b hb hu'.2

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.GaussPoints
