import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.TowerFull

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

theorem ex_over (hH : compatibleActions (FieldWithCoordinate t) (A := A) (coordinateFieldAction a1 t) r)
    (hP : cuspPlaceStabilizers (p := p) (X := X) (M := FieldWithCoordinate t) (K := CoverFieldWithCoordinate π1 t) (coordinateFieldAction a1 t) (bt t b))
    (hex : ∀ V : Place (Qb p) Mf, ∃ O : Place (Qb p) (KernelFixedField₃ π1), O.1.comap (algebraMap Mf (KernelFixedField₃ π1)) = V.1)
    [FiniteDimensional (RatFunc (Qb p)) ((compatibleActionsRamifiedTower hH hP).M ⊤)] (B : Place (Qb p) ((compatibleActionsRamifiedTower hH hP).M ⊤)) :
    ∃ O : Place (Qb p) (compatibleActionsRamifiedTower hH hP).KK,
      O.1.comap (algebraMap ((compatibleActionsRamifiedTower hH hP).M ⊤) (compatibleActionsRamifiedTower hH hP).KK) = B.1 := by
  let T := compatibleActionsRamifiedTower hH hP
  let f : Mf →+* T.M ⊤ := (algebraMap Mf (KernelFixedField₃ π1)).codRestrict (T.M ⊤).toSubalgebra.toSubsemiring
    fun m => (mem_compatibleActionsTower_base_iff hH _).2 ⟨m, rfl⟩
  have hf : ∀ z : T.M ⊤, ∃ m : Mf, f m = z := fun z => by
    obtain ⟨m, hm⟩ := (mem_compatibleActionsTower_base_iff hH z.1).1 z.2
    exact ⟨m, Subtype.ext hm⟩
  let V : ValuationSubring Mf := B.1.comap f
  have hV : (∀ c : Qb p, algebraMap (Qb p) Mf c ∈ V) ∧ V ≠ ⊤ := by
    refine ⟨fun c => B.2.1 c, fun e => B.2.2 (eq_top_iff.2 fun z _ => ?_)⟩
    obtain ⟨m, rfl⟩ := hf z
    have : m ∈ V := by rw [e]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨O, hO⟩ := hex ⟨V, hV⟩
  refine ⟨O, ValuationSubring.ext _ _ fun z => ?_⟩
  obtain ⟨m, rfl⟩ := hf z
  have := SetLike.ext_iff.1 hO m
  exact this

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
