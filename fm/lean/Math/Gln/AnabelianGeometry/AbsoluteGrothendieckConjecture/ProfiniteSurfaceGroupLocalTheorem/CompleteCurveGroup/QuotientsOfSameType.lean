import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.CompleteCurveGroup.UnramifiedQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.ArithmeticGroup

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_completeCurve_surfaceGroup_presentation (hT : CurveGroupType.TypeTheorem) (hX : CurveGroupType.Ex_Cut p) (hM : CurveGroupType.Mod_Cut p) (M : Type) [Field M]
    [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
    [IsScalarTower (Qb p) (RatFunc (Qb p)) M] :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (ρ : GaM M →* F) (α β : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → F)
      (ε : ℕ+ → Qb p), CurveGroupType.IsUnramifiedOutsideGroup (∅ : Finset (Place (Qb p) M)) ρ ∧ PreAll α β (nil F) ∧ IsCompatiblePrimitiveRootSystem₃ ε := by
  have hL : CurveGroupType.Lists (nil (Place (Qb p) M)) ∅ := ⟨fun c => c.elim0, fun V => by simp⟩
  obtain ⟨Γ, a, a1, a2⟩ := hM.1 M 0 (nil _)
  obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, e1, -, e3, -⟩ := hX Γ M 0 _ ∅ a a1 hL a2
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p e1
  obtain ⟨α, β, x, ε, t1, -, t3, -⟩ := hT (Qb p) M π.ker 0 _ ∅ ρ (CurveGroupType.SurfaceGroupStructure.as_card p) hL e3
  obtain rfl : x = nil _ := Subsingleton.elim _ _
  exact ⟨π.ker, _, _, inferInstance, inferInstance, inferInstance, inferInstance, ρ, α, β, ε, e3, t1, t3⟩

theorem surface_relation_map_eq_one {F P : Type} [Group F] [Group P] (t : F →* P) {g : ℕ} {α β : Fin g → F} (h : rel α β (nil F) = 1) :
    rel (fun i => t (α i)) (fun i => t (β i)) (nil P) = 1 := by
  have e := congrArg t h
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, map_one, Function.comp_def, map_inv, List.ofFn_zero,
    List.prod_nil, mul_one] at e ⊢
  exact e

theorem locallyConstant_hom_ext_closed_surface {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g : ℕ} {α β : Fin g → F}
    (h : PreAll α β (nil F)) {P : Type} [Group P] [Finite P] {t t' : F →* P} (h1 : IsLocallyConstant t)
    (h2 : IsLocallyConstant t') (ha : ∀ i, t (α i) = t' (α i)) (hb : ∀ i, t (β i) = t' (β i)) : t = t' :=
  (h.2 P _ _ (nil P) (surface_relation_map_eq_one t' h.1)).unique ⟨h1, ha, hb, fun c => c.elim0⟩
    ⟨h2, fun _ => rfl, fun _ => rfl, fun c => c.elim0⟩

theorem sameGenusQuotientIsWhole_of_typeTheorem (hT : CurveGroupType.TypeTheorem) (hX : CurveGroupType.Ex_Cut p) (hM : CurveGroupType.Mod_Cut p) : SameGenusQuotientIsWhole p := by
  intro M _ _ _ _ _ F _ _ _ _ _ _ ρ α β hc hs hin hP γ hγ
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨F0, _, _, _, _, _, _, ρ0, α0, β0, -, hC, hP0, -⟩ := exists_completeCurve_surfaceGroup_presentation p hT hX hM M
  obtain ⟨r, hr, hr1⟩ := CurveSurfaceGroup.as_lift ρ0 ρ hC.1 hC.2.1 hc fun δ h => hin δ ((hC.2.2 δ).1 h)
  have hrs : Function.Surjective r := fun f => by
    obtain ⟨δ, rfl⟩ := hs f
    exact ⟨_, hr1 δ⟩
  refine (hC.2.2 γ).1 (tr_one _ fun N hN _ => ?_)
  have : Finite (F0 ⧸ N) := N.quotient_finite_of_isOpen hN
  have : DiscreteTopology (F0 ⧸ N) := QuotientGroup.discreteTopology hN
  let R : Type := {z : (Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → F0 ⧸ N) × (Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → F0 ⧸ N) //
    rel z.1 z.2 (nil (F0 ⧸ N)) = 1}
  choose T h1 h2 h3 _h4 using fun z : R => (hP.2 (F0 ⧸ N) z.1.1 z.1.2 (nil _) z.2).exists
  let u : R → R := fun z => ⟨(fun i => (T z).comp r (α0 i), fun i => (T z).comp r (β0 i)), surface_relation_map_eq_one _ hP0.1⟩
  have hu : Function.Injective u := fun z w h => by
    have e := locallyConstant_hom_ext_closed_surface hP0 (t := (T z).comp r) (t' := (T w).comp r) ((h1 z).comp_continuous hr)
      ((h1 w).comp_continuous hr) (congrFun (congrArg (fun y : R => y.1.1) h))
      (congrFun (congrArg (fun y : R => y.1.2) h))
    have e1 : T z = T w := MonoidHom.ext fun f => by
      obtain ⟨y, rfl⟩ := hrs f
      exact DFunLike.congr_fun e y
    exact Subtype.ext (Prod.ext (funext fun i => by rw [← h2, ← h2, e1]) (funext fun i => by rw [← h3, ← h3, e1]))
  obtain ⟨z, hz⟩ := Finite.injective_iff_surjective.1 hu
    ⟨(fun i => QuotientGroup.mk' N (α0 i), fun i => QuotientGroup.mk' N (β0 i)), surface_relation_map_eq_one _ hP0.1⟩
  have e := locallyConstant_hom_ext_closed_surface hP0 (t := (T z).comp r) (t' := QuotientGroup.mk' N) ((h1 z).comp_continuous hr)
    ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (congrFun (congrArg (fun y : R => y.1.1) hz))
    (congrFun (congrArg (fun y : R => y.1.2) hz))
  have e2 := DFunLike.congr_fun e (ρ0 γ)
  rw [MonoidHom.comp_apply, hr1, hγ, map_one] at e2
  exact (QuotientGroup.eq_one_iff _).1 e2.symm

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup
