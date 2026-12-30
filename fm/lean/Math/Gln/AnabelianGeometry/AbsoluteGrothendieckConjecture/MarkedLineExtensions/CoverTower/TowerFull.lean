import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.FieldActions

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {ι : Kb k →+* Qb p}
  {X : Ctx p} {A : Arith X} {q : Uab pr M →* X.F} {s : A.G1 →* E} {cb : Fin X.n → Fin (m + 3)} {tb : Fin X.n → E}
  {Mf : Type} [Field Mf] [Algebra (RatFunc (Qb p)) Mf] [FiniteDimensional (RatFunc (Qb p)) Mf] [Algebra (Qb p) Mf]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) Mf] {π1 : GaM Mf →* X.F} {κ' : Gam pr p ι →* MulAut X.F}
  {ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1)} {a1 : X.F →* RingAut (KernelFixedField₃ π1)} {κ : E →* MulAut X.F}
  {b : Fin X.n → Place (Qb p) Mf} {S : Finset (Place (Qb p) Mf)} {ε1 : ℕ → Qb p} {g : ℕ} {a : A.G1 →* RingAut Mf}
variable (t : Mf) [Fact (Transcendental (Qb p) t)] {r : A.G1 →* RingAut (CoverFieldWithCoordinate π1 t)}

theorem tw_full (hH : compatibleActions (FieldWithCoordinate t) (A := A) (coordinateFieldAction a1 t) r)
    (hP : cuspPlaceStabilizers (p := p) (X := X) (M := FieldWithCoordinate t) (K := CoverFieldWithCoordinate π1 t) (coordinateFieldAction a1 t) (bt t b)) (hTw : TowerProperty p)
    (hZ : Zen_Cut p) (hI : ProPCurveIsomorphisms.In p) (hg : FunctionFieldAdelesRiemannRoch.gen (Qb p) Mf = X.g) :
    ∃ _ : FiniteDimensional (RatFunc (Qb p)) ((compatibleActionsRamifiedTower hH hP).M ⊤), (compatibleActionsRamifiedTower hH hP).Full := by
  obtain ⟨i, hgen⟩ := exists_finiteDimensional_genus_eq (compatibleActionsTower hH) (IsScalarTower.toAlgHom (RatFunc (Qb p)) (FieldWithCoordinate t) (CoverFieldWithCoordinate π1 t)) (mem_compatibleActionsTower_base_iff hH)
  have hF0 := isFullTower_compatibleActionsTower hH hP (hZ X).1 (hI.w.w.cuspCondition₂ X A ⊤ isOpen_univ).1
  exact ⟨i, hF0.1, @hTw X A (compatibleActionsRamifiedTower hH hP) i hF0 (hgen.trans ((genus_fieldWithCoordinate t).trans hg)).le, hF0.2⟩

theorem tw_x (hH : compatibleActions (FieldWithCoordinate t) (A := A) (coordinateFieldAction a1 t) r)
    (hP : cuspPlaceStabilizers (p := p) (X := X) (M := FieldWithCoordinate t) (K := CoverFieldWithCoordinate π1 t) (coordinateFieldAction a1 t) (bt t b)) :
    @Eq (CoverFieldWithCoordinate π1 t) (compatibleActionsRamifiedTower hH hP).x (algebraMap Mf (KernelFixedField₃ π1) t) := algebraMap_X_coverFieldWithCoordinate π1 t

def ack (f : RingAut (KernelFixedField₃ π1)) : CoverFieldWithCoordinate π1 t ≃+* CoverFieldWithCoordinate π1 t := f

theorem tw_a (hH : compatibleActions (FieldWithCoordinate t) (A := A) (coordinateFieldAction a1 t) r)
    (hP : cuspPlaceStabilizers (p := p) (X := X) (M := FieldWithCoordinate t) (K := CoverFieldWithCoordinate π1 t) (coordinateFieldAction a1 t) (bt t b)) (d : X.F) (z : CoverFieldWithCoordinate π1 t) :
    (compatibleActionsRamifiedTower hH hP).a d z = a1 d z := compatibleActionsTower_action hH d z

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
