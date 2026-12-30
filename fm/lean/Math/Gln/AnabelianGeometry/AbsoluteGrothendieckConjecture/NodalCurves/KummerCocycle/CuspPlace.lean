import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.CurveTowerBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.ValuationRingStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]ˣ} {g : ℕ}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem tower_action_comp_fixes_base_field (hI : C.IsCurveGaloisGroup ε ι pr y h g) (d : F) (m : C.M) :
    (C.Φ.comp ι) d (algebraMap C.M (Fx C.π) m) = algebraMap C.M (Fx C.π) m := by
  rw [MonoidHom.comp_apply, hI.2.2.2.2.2.2.2.2.1, curve_action_inclusion_trivial hI]

omit [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem stabilizesValuationSubring_comap_iff (hI : C.IsCurveGaloisGroup ε ι pr y h g) {O1 : ValuationSubring (AlgebraicClosure C.M)} (d : F) :
    stabilizesValuationSubring (C.Φ.comp ι) (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) d ↔
      ∃ δ : GaM C.M, (∀ z, z ∈ O1 ↔ δ z ∈ O1) ∧ C.π δ = d := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, hs, -⟩ := group_property_aux hI
  exact stabilises_iff_exists_lift_stabilises hc hs (curveTower_acts hI) rfl d

theorem exists_cusp_place (hIn : In p) (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) (c : J) :
    ∃ O : ValuationSubring (Fx C.π), C.IsPlaceWithCyclicStabiliser ι c (y c) O := by
  have := charZero_curve_functionField (C := C)
  have hF := curveTower_proP hIn hI
  obtain ⟨hc, hs, -⟩ := group_property_aux hI
  obtain ⟨O0', hO0'⟩ := (hIn.pow (Qb p) C.M (AlgebraicClosure C.M) ε (C.b c) hε).1
  obtain ⟨γc, w, hNu, hPw, hcj⟩ := hI.2.2.2.2.2.2.2.2.2.2 c
  obtain ⟨t, ht⟩ := exists_mem_cyc_conj_iff_exists_inertia hIn.pow hc hF hε ⟨γc, hNu, hcj⟩ hO0'
  set ac := C.Φ.comp ι
  set O0 := O0'.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))
  have hst0 : ∀ d, stabilizesValuationSubring ac O0 d ↔ d ∈ Cyc (t * y c * t⁻¹) := by
    intro d
    rw [stabilizesValuationSubring_comap_iff hI, mem_cyc_conj_iff₄, ← cyc_eq_of_padicPower_unit hPw, ← mem_cyc_conj_iff₄, ht]
    exact exists_congr fun δ => and_congr_left fun _ => (and_iff_right hO0').symm
  refine ⟨movedValuationSubring ac O0 t, ?_, fun d => ?_⟩
  · ext m
    rw [ValuationSubring.mem_comap, mem_movedValuationSubring_iff, tower_action_comp_fixes_base_field hI]
    show algebraMap C.M (AlgebraicClosure C.M) m ∈ O0' ↔ _
    rw [← ValuationSubring.mem_comap, hO0']
  · show stabilizesValuationSubring ac (movedValuationSubring ac O0 t) d ↔ d ∈ Cyc (y c)
    rw [mv_st, hst0, mem_cyc_conj_iff₄]
    have e : t⁻¹ * (t * d * t⁻¹) * t = d := by group
    rw [e]

theorem cusp_place_unique (hI : C.IsCurveGaloisGroup ε ι pr y h g) (c : J)
    (hN : ∀ d : F, Cyc (d * y c * d⁻¹) = Cyc (y c) → d ∈ Cyc (y c)) {O1 O2 : ValuationSubring (Fx C.π)}
    (h1 : C.IsPlaceWithCyclicStabiliser ι c (y c) O1) (h2 : C.IsPlaceWithCyclicStabiliser ι c (y c) O2) : O1 = O2 := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, -, -⟩ := group_property_aux hI
  set ac := C.Φ.comp ι
  obtain ⟨d, hd⟩ := exists_conj_valuationSubring_of_comap_eq hc (curveTower_acts hI) O1 O2 (h1.1.trans h2.1.symm)
  have hcyc : Cyc (d * y c * d⁻¹) = Cyc (y c) := by
    ext z
    rw [mem_cyc_conj_iff₄, ← h1.2, ← h2.2]
    exact (stabilizesValuationSubring_conj_iff ac hd z).symm
  have hd1 : stabilizesValuationSubring ac O1 d := (h1.2 d).2 (hN d hcyc)
  ext z
  obtain ⟨z0, rfl⟩ := (ac d).surjective z
  rw [← hd z0, ← hd1 z0]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
