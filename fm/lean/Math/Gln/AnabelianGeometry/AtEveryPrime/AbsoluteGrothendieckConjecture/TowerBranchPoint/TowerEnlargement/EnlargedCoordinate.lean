import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.EnlargedCoordinate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Coordinate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.RamifiedPlaces


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include H hT hV hMx

def enlargedCoordinate₂AtEveryPrime : RatFunc (Qb p) →ₐ[Qb p] T.KK := (exists_invariant_coordinate_finite_span₂_atEveryPrime H T hT hV hMx).choose

theorem enlargedAction_enlargedCoordinate_atEveryPrime (e : curveStabiliserAtEveryPrime H T hT) (he : (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1) (r : RatFunc (Qb p)) :
    enlargedActionAtEveryPrime H T hT e (enlargedCoordinate₂AtEveryPrime H T hT hV hMx r) = enlargedCoordinate₂AtEveryPrime H T hT hV hMx r :=
  (exists_invariant_coordinate_finite_span₂_atEveryPrime H T hT hV hMx).choose_spec.1 e he r

@[reducible] def enlargedPreTower₂AtEveryPrime : Pre0AtEveryPrime A where
  KK := T.KK
  iF := T.iF
  iR := (enlargedCoordinate₂AtEveryPrime H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
  iK := T.iK
  iT := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (enlargedCoordinate₂AtEveryPrime H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun s => ((enlargedCoordinate₂AtEveryPrime H T hT hV hMx).commutes s).symm
  E := curveStabiliserAtEveryPrime H T hT
  act := enlargedActionAtEveryPrime H T hT
  faith := enlargedAction_injective_atEveryPrime H T hT hV hMx
  semi := fun e s => (enlargedHom_good_atEveryPrime H T hT e).1 s
  cont := fun z => exists_open_enlargedAction_fix_atEveryPrime H T hT z
  img := fun N hN => exists_open_subset_image_curveStabiliser_atEveryPrime H T hT N hN
  D_closed := isClosed_inl_mem_curveStabiliser_atEveryPrime H T hT hV hMx
  fixX := fun e he r => enlargedAction_enlargedCoordinate_atEveryPrime H T hT hV hMx e he r
  fin := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (enlargedCoordinate₂AtEveryPrime H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
    obtain ⟨B, hB⟩ := (exists_invariant_coordinate_finite_span₂_atEveryPrime H T hT hV hMx).choose_spec.2
    refine ⟨B, fun z hz => hB (fun u => u ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK))
      (fun b hb => Submodule.subset_span hb) (Submodule.zero_mem _) (fun a b => Submodule.add_mem _)
      (fun r u hu => Submodule.smul_mem _ r hu) z fun d hd => ?_⟩
    have hE : SemidirectProduct.inl d ∈ T.E := hd.1
    rw [Pre0AtEveryPrime.a, dif_pos hE, ← enlargedAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩]
    exact hz ⟨_, le_curveStabiliser_atEveryPrime H T hT hE⟩ rfl

@[reducible] def enlargedTower₂AtEveryPrime : PreAtEveryPrime A where
  toPre0AtEveryPrime := enlargedPreTower₂AtEveryPrime H T hT hV hMx
  ram := enlarged_finitely_many_ramified_places_atEveryPrime H T hT hV hMx
  cusp := fun O => enlarged_place_stabiliser_mem_cusp_atEveryPrime H T hT hV hMx O

theorem enlargedPreTower_a_eq_enlargedAction_atEveryPrime {d : X.F} (hd : SemidirectProduct.inl d ∈ curveStabiliserAtEveryPrime H T hT) (z : T.KK) :
    (enlargedPreTower₂AtEveryPrime H T hT hV hMx).a d z = enlargedActionAtEveryPrime H T hT ⟨_, hd⟩ z := by
  have hE : SemidirectProduct.inl d ∈ (enlargedPreTower₂AtEveryPrime H T hT hV hMx).E := hd
  rw [Pre0AtEveryPrime.a, dif_pos hE]

theorem enlargedPreTower_a_of_mem_D₂_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : (enlargedPreTower₂AtEveryPrime H T hT hV hMx).a d z = T.a d z := by
  have hE : SemidirectProduct.inl d ∈ T.E := hd
  rw [enlargedPreTower_a_eq_enlargedAction_atEveryPrime H T hT hV hMx (le_curveStabiliser_atEveryPrime H T hT hE), Pre0AtEveryPrime.a, dif_pos hE]
  exact enlargedAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩ z

end

end

end AbsoluteGrothendieck.W82.En
