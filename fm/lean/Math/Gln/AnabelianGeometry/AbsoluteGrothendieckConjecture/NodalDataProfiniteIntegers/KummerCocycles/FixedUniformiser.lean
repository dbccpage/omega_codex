import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.CurveWithTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.InvariantUniformiser

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ NuA)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ+ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ProfiniteInt₂ˣ} {g : ℕ}

theorem continuous_projection_of_isA [IsTopologicalGroup E] (hI : IsMaximalUnramifiedTower C ε ι pr y h g) : Continuous pr := by
  refine continuous_of_continuousAt_one pr ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, hL, hLs⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
  let b := Module.finBasis ℚ_[p] L
  have hop : ∀ c : Qb p, IsOpen {e : E | pr e c = c} := fun c => by
    convert hI.2.2.2.2.2.2.1 (algebraMap (Qb p) (Fx C.π) c) using 2
    ext e
    rw [tower_act_algebraMap_const hI, (algebraMap (Qb p) (Fx C.π)).injective.eq_iff]
  have h1 : IsOpen (⋂ i, {e : E | pr e (b i : Qb p) = b i}) := isOpen_iInter_of_finite fun i => hop _
  refine Filter.mem_map.2 (Filter.mem_of_superset (h1.mem_nhds (by simp)) fun e he => hLs ?_)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at he
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have h2 : ((pr e : Qb p →ₐ[ℚ_[p]] Qb p).comp L.val).toLinearMap = L.val.toLinearMap :=
    b.ext fun i => he i
  exact LinearMap.congr_fun h2 ⟨x, hx⟩

theorem valuation_act_uniformizer_div_eq_one (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (c : J) {t : C.M} (ht : IsUnif (C.b c) t) (e : E) :
    (C.b c).1.valuation (C.a e t / t) = 1 := by
  have hk : ∀ e : E, C.a e t / t ∈ (C.b c).1 := fun e =>
    div_uniformiser_mem ht ((valuation_map_lt_one_iff₄ (T := C.a e) ((hI.2.2.2.2.1 e).2 c) t).2 ht.2.1)
  rw [valuation_eq_one_iff_mem_and_inv_mem₆ _ (div_ne_zero ((map_ne_zero _).2 ht.1) ht.1), inv_div]
  refine ⟨hk e, ?_⟩
  have h1 := ((hI.2.2.2.2.1 e).2 c _).1 (hk e⁻¹)
  rwa [map_div₀, map_inv, show C.a e ((C.a e)⁻¹ t) = t from (C.a e).apply_symm_apply t] at h1

theorem exists_fixed_parameter [IsTopologicalGroup E] [CompactSpace E] (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hr : ι.range = pr.ker)
    (c : J) : ∃ s : C.M, C.Par c s := by
  classical
  obtain ⟨t, ht⟩ := exists_isUnif_thm (C.b c)
  have hR := constantsSurjectOnResidue_place (C.b c)
  have hm : ∀ (a b : E) (z : C.M), C.a (a * b) z = C.a a (C.a b z) := fun a b z => by rw [map_mul]; rfl
  let U : Subgroup E := (MulAction.stabilizer (RingAut C.M) t).comap C.a
  have hUm : ∀ e : E, e ∈ U ↔ C.a e t = t := fun e => Iff.rfl
  have hU : IsOpen (U : Set E) := by
    convert hI.2.2.2.2.2.2.1 (algebraMap C.M (Fx C.π) t) using 1
    ext e
    rw [SetLike.mem_coe, hUm, Set.mem_ofPred_eq, hI.2.2.2.2.2.2.2.2.1, (algebraMap C.M (Fx C.π)).injective.eq_iff]
  have hk : pr.ker ≤ U := by
    rw [← hr]
    rintro _ ⟨d, rfl⟩
    exact geometric_act_functionField_eq_self hI d t
  have := U.quotient_finite_of_isOpen hU
  have := Fintype.ofFinite (E ⧸ U)
  choose d hd0 hd using fun q : E ⧸ U => hR.2 _ (valuation_act_uniformizer_div_eq_one hI c ht q.out)
  obtain ⟨l, hl, hs⟩ := exists_fixed_twisted_sum_ne_zero (continuous_projection_of_isA hI) U hU hk d hd0
  set z := algebraMap (Qb p) C.M l * t with hz
  have hw : ∀ e : E, C.a (e : E ⧸ U).out z = C.a e z := fun e => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U e
    rw [hu, hm, hz, map_mul (C.a u), (hUm u).1 u.2]
    exact congrArg (fun w => C.a e (w * t)) (((hI.2.2.2.2.1 u).1 l).trans (by rw [hl u u.2]))
  refine ⟨∑ q : E ⧸ U, C.a q.out z, isUnif_of_valuation_div_eq_one ht (congruentToConstant_valuation_eq_one hR.1 hs ?_), fun e => ?_⟩
  · rw [Finset.sum_div]
    refine congruentToConstant_sum _ _ _ fun q => ?_
    rw [hz, map_mul, mul_div_assoc, show C.a q.out (algebraMap (Qb p) C.M l) = _ from (hI.2.2.2.2.1 q.out).1 l]
    exact congruentToConstant_mul hR.1 (eq_cst _) (hd q)
  · rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm e) _ _ fun q => ?_
    rw [← hm, ← hw]
    congr 3
    rw [MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
