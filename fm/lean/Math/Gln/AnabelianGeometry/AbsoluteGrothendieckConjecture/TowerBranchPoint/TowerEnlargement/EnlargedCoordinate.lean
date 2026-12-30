import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.RamifiedPlaces

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

section
variable (H : towerEnlargementHypotheses X A) (T : Pre A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : Mx T.toPre0 V)
include H hT hV hMx

def enlargedCoordinate₂ : RatFunc (Qb p) →ₐ[Qb p] T.KK := (exists_invariant_coordinate_finite_span₂ H T hT hV hMx).choose

theorem enlargedAction_enlargedCoordinate (e : curveStabiliser H T hT) (he : (e : ArithSemidirectProduct₂ A).right = 1) (r : RatFunc (Qb p)) :
    enlargedAction H T hT e (enlargedCoordinate₂ H T hT hV hMx r) = enlargedCoordinate₂ H T hT hV hMx r :=
  (exists_invariant_coordinate_finite_span₂ H T hT hV hMx).choose_spec.1 e he r

@[reducible] def enlargedPreTower₂ : Pre0 A where
  KK := T.KK
  iF := T.iF
  iR := (enlargedCoordinate₂ H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
  iK := T.iK
  iT := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (enlargedCoordinate₂ H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun s => ((enlargedCoordinate₂ H T hT hV hMx).commutes s).symm
  E := curveStabiliser H T hT
  act := enlargedAction H T hT
  faith := enlargedAction_injective H T hT hV hMx
  semi := fun e s => (enlargedHom_good H T hT e).1 s
  cont := fun z => exists_open_enlargedAction_fix H T hT z
  img := fun N hN => exists_open_subset_image_curveStabiliser H T hT N hN
  D_closed := isClosed_inl_mem_curveStabiliser H T hT hV hMx
  fixX := fun e he r => enlargedAction_enlargedCoordinate H T hT hV hMx e he r
  fin := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (enlargedCoordinate₂ H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
    obtain ⟨B, hB⟩ := (exists_invariant_coordinate_finite_span₂ H T hT hV hMx).choose_spec.2
    refine ⟨B, fun z hz => hB (fun u => u ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK))
      (fun b hb => Submodule.subset_span hb) (Submodule.zero_mem _) (fun a b => Submodule.add_mem _)
      (fun r u hu => Submodule.smul_mem _ r hu) z fun d hd => ?_⟩
    have hE : SemidirectProduct.inl d ∈ T.E := hd.1
    rw [Pre0.a, dif_pos hE, ← enlargedAction_eq_act H T hT ⟨_, hE⟩]
    exact hz ⟨_, le_curveStabiliser H T hT hE⟩ rfl

@[reducible] def enlargedTower₂ : Pre A where
  toPre0 := enlargedPreTower₂ H T hT hV hMx
  ram := enlarged_finitely_many_ramified_places H T hT hV hMx
  cusp := fun O => enlarged_place_stabiliser_mem_cusp H T hT hV hMx O

theorem enlargedPreTower_a_eq_enlargedAction {d : X.F} (hd : SemidirectProduct.inl d ∈ curveStabiliser H T hT) (z : T.KK) :
    (enlargedPreTower₂ H T hT hV hMx).a d z = enlargedAction H T hT ⟨_, hd⟩ z := by
  have hE : SemidirectProduct.inl d ∈ (enlargedPreTower₂ H T hT hV hMx).E := hd
  rw [Pre0.a, dif_pos hE]

theorem enlargedPreTower_a_of_mem_D₂ {d : X.F} (hd : d ∈ T.D) (z : T.KK) : (enlargedPreTower₂ H T hT hV hMx).a d z = T.a d z := by
  have hE : SemidirectProduct.inl d ∈ T.E := hd
  rw [enlargedPreTower_a_eq_enlargedAction H T hT hV hMx (le_curveStabiliser H T hT hE), Pre0.a, dif_pos hE]
  exact enlargedAction_eq_act H T hT ⟨_, hE⟩ z

theorem D_new : (enlargedPreTower₂ H T hT hV hMx).D = (curveStabiliser H T hT).comap SemidirectProduct.inl := rfl

end
end
end AbsoluteGrothendieck.W82.En
