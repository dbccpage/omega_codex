import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.CurveTowerBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.SubfieldUnitResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]ˣ} {g : ℕ}

theorem continuous_constant_action [IsTopologicalGroup E] (hI : C.IsCurveGaloisGroup ε ι pr y h g) : Continuous pr := by
  refine continuous_of_continuousAt_one pr ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, hL, hLs⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
  let b := Module.finBasis ℚ_[p] L
  have hop : ∀ c : Qb p, IsOpen {e : E | pr e c = c} := fun c => by
    convert hI.2.2.2.2.2.2.1 (algebraMap (Qb p) (Fx C.π) c) using 2
    ext e
    rw [curveTower_action_constant hI, (algebraMap (Qb p) (Fx C.π)).injective.eq_iff]
  have h1 : IsOpen (⋂ i, {e : E | pr e (b i : Qb p) = b i}) := isOpen_iInter_of_finite fun i => hop _
  refine Filter.mem_map.2 (Filter.mem_of_superset (h1.mem_nhds (by simp)) fun e he => hLs ?_)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at he
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have h2 : ((pr e : Qb p →ₐ[ℚ_[p]] Qb p).comp L.val).toLinearMap = L.val.toLinearMap :=
    b.ext fun i => he i
  exact LinearMap.congr_fun h2 ⟨x, hx⟩

theorem constantsSurjectOnResidue_place (V : Place (Qb p) C.M) : constantsSurjectOnResidue p V.1 := by
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.CrossedProductTowers.LN.exists_valuationSubring_comap_eq₁₇ (algebraMap C.M (AlgebraicClosure C.M)) V.1
  refine ⟨V.2.1, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact zero_ne_one hz
  rw [← hO] at hz
  obtain ⟨c, hc, hcz⟩ := exists_ne_zero_congruentToConstant V hO (valuation_map_eq_one_of_comap _ O hz0 hz)
  refine ⟨c, hc, ?_⟩
  unfold congruentToConstant at *
  rw [← hO, comap_valuation_lt_one_iff₆, map_sub, ← IsScalarTower.algebraMap_apply]
  exact hcz

theorem div_uniformiser_mem {V : Place (Qb p) C.M} {t a : C.M} (ht : IsUnif V t) (ha : V.1.valuation a < 1) :
    a / t ∈ V.1 := by
  rw [← V.1.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht.1))]
  exact ht.2.2 a ha

theorem valuation_div_uniformisers_eq_one {V : Place (Qb p) C.M} {t s : C.M} (ht : IsUnif V t) (hs : IsUnif V s) :
    V.1.valuation (s / t) = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv_mem₆ _ (div_ne_zero hs.1 ht.1), inv_div]
  exact ⟨div_uniformiser_mem ht hs.2.1, div_uniformiser_mem hs ht.2.1⟩

theorem isUnif_of_valuation_div_eq_one {V : Place (Qb p) C.M} {t s : C.M} (ht : IsUnif V t) (hs : V.1.valuation (s / t) = 1) :
    IsUnif V s := by
  have h0 : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht.1
  rw [map_div₀, div_eq_one_iff_eq h0] at hs
  refine ⟨(Valuation.ne_zero_iff _).1 (hs ▸ h0), hs ▸ ht.2.1, fun a ha => hs ▸ ht.2.2 a ha⟩

theorem valuation_action_div_uniformiser_eq_one (hI : C.IsCurveGaloisGroup ε ι pr y h g) (c : J) {t : C.M} (ht : IsUnif (C.b c) t) (e : E) :
    (C.b c).1.valuation (C.a e t / t) = 1 := by
  have hk : ∀ e : E, C.a e t / t ∈ (C.b c).1 := fun e =>
    div_uniformiser_mem ht ((valuation_map_lt_one_iff₄ (T := C.a e) ((hI.2.2.2.2.1 e).2 c) t).2 ht.2.1)
  rw [valuation_eq_one_iff_mem_and_inv_mem₆ _ (div_ne_zero ((map_ne_zero _).2 ht.1) ht.1), inv_div]
  refine ⟨hk e, ?_⟩
  have h1 := ((hI.2.2.2.2.1 e).2 c _).1 (hk e⁻¹)
  rwa [map_div₀, map_inv, show C.a e ((C.a e)⁻¹ t) = t from (C.a e).apply_symm_apply t] at h1

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
