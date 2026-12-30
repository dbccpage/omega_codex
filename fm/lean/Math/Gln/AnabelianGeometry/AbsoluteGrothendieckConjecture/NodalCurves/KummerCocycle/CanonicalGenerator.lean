import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.CuspPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOfLifts.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]ˣ} {g : ℕ}

theorem pow_prime_pow_ne_one_of_curve (hIn : In p) (hI : C.IsCurveGaloisGroup ε ι pr y h g) (c : J) {x : F} (hx : x ≠ 1) (m : ℕ) : x ^ p ^ m ≠ 1 := by
  obtain ⟨n, e, he, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroup_freeness_holds p (Qb p) C.M (AlgebraicClosure C.M) F C.π C.S (group_property_aux hI)
    ⟨C.b c, (hI.2.2.1 _).2 ⟨c, rfl⟩⟩
  exact fun h1 => hx (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_tors p (curveTower_proP hIn hI) ⟨n, e, he⟩ x _
    (pow_pos (Fact.out : p.Prime).pos m) h1)

theorem exists_canonical_generator_at_place (hIn : In p) (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) (c : J) (hy : y c ≠ 1)
    (hN : ∀ d : F, Cyc (d * y c * d⁻¹) = Cyc (y c) → d ∈ Cyc (y c)) {O : ValuationSubring (Fx C.π)}
    (hO : C.IsPlaceWithCyclicStabiliser ι c (y c) O) : ∃ (O1 : ValuationSubring (AlgebraicClosure C.M)) (γ : GaM C.M),
      O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M)) = O ∧ AbsoluteGrothendieck.CurveSurfaceGroup.NuO p ε (C.b c) O1 γ ∧
      IsPadicPower₄ p (y c) h (C.π γ) ∧ ∀ m : ℕ, C.π γ ^ p ^ m ≠ 1 := by
  have := charZero_curve_functionField (C := C)
  have hF := curveTower_proP hIn hI
  obtain ⟨hc, hs, -⟩ := group_property_aux hI
  obtain ⟨O1, h1⟩ := AbsoluteGrothendieck.CrossedProductTowers.LN.exists_valuationSubring_comap_eq₁₇ (algebraMap (Fx C.π) (AlgebraicClosure C.M)) O
  have h2 : O1.comap (algebraMap C.M (AlgebraicClosure C.M)) = (C.b c).1 := by
    rw [← hO.1]
    ext m
    exact SetLike.ext_iff.1 h1 (algebraMap C.M (Fx C.π) m)
  obtain ⟨γ, w, ⟨O0, h0⟩, hPw, hcj⟩ := hI.2.2.2.2.2.2.2.2.2.2 c
  obtain ⟨a, ha⟩ := (hIn.pow (Qb p) C.M (AlgebraicClosure C.M) ε (C.b c) hε).2.1 O0 O1 h0.1.1 h2
  have h3 := canonicalGenerator_conj_of_mem_iff h0 ha
  obtain ⟨u, hu⟩ := isConj_iff.1 hcj.symm
  have h4 : C.π (a * γ * a⁻¹) = (C.π a * u) * w * (C.π a * u)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ← hu]
    group
  have h5 : Cyc ((C.π a * u) * y c * (C.π a * u)⁻¹) = Cyc (y c) := by
    ext z
    rw [mem_cyc_conj_iff₄, ← cyc_eq_of_padicPower_unit hPw, ← mem_cyc_conj_iff₄, ← h4, mem_cyc_iff_exists_inertia hIn.pow hc hF hε h3, cyc_eq_of_padicPower_unit hPw, ← hO.2]
    subst h1
    exact (exists_congr fun δ => and_congr_left fun _ => and_iff_right h2).trans (stabilizesValuationSubring_comap_iff hI z).symm
  have h6 : C.π (a * γ * a⁻¹) = w := by
    rw [h4, grp_cyc_comm (hN _ h5) (power_mem_aux hPw), mul_inv_cancel_right]
  refine ⟨O1, _, h1, h3, h6 ▸ hPw, pow_prime_pow_ne_one_of_curve hIn hI c ?_⟩
  rw [h6]
  rintro rfl
  exact hy (padicPower_unique (padicPower_symm hPw) ⟨1, continuous_const, rfl, rfl⟩)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
