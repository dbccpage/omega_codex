import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.HyperbolicTowerSignature
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaFreeGroups.FreeQuotientCusps
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section

namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField CurvesBelowTowersStatements ProPGrothendieck.ProSigmaSurfaceGroups ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck.L0 (Qb)

section
variable {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [T2Space Q]
  {M : IntermediateField K Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q} {p : ℕ} {P : Set ℕ}

theorem towerHasGroupType_of_hyperbolic_curve_atEveryPrime [Fact p.Prime] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [IsTopologicalGroup Q] (hp : 2 ≤ p) (hm : p ∈ P)
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {𝓘} (H : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h) {T e} (hT : Rep M h T e) : TowerHasGroupTypeAtEveryPrime p P T := by
  have ⟨hC, hc, hs, hk, _⟩ := H
  obtain ⟨⟨n, hn⟩, -, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison p K Ω M C hC
  obtain ⟨⟨-, -, hP⟩, -, hR⟩ := res_main K Ω M C hC P Q h hc hs hk.ge
  obtain ⟨hf, hu⟩ := hR T e hT
  have := hC.2.2.2.1
  obtain rfl | o := S.eq_empty_or_nonempty
  · obtain ⟨E, _, _, _, _, α, β, π, h', πc, πs, πk⟩ := exists_proP_surface_quotient_ker_NuS P hC hι hn
    have d : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap M Ω) ∉ C := fun V hV hD => by
      obtain ⟨W, hW⟩ := rep_dn (L := M) (GeometricFunctionField M).val (fun a => ⟨geometricFunctionFieldInclusion M a, rfl⟩) hV
      refine Finset.notMem_empty W ((hS W).2 ?_)
      convert hD using 1
      ext a
      exact (hW (geometricFunctionFieldInclusion M a)).symm
    have k : NuS M ∅ P = h.ker := (congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right'
      (and_congr_right' (forall₂_congr fun V hV => imp_congr_left (iff_of_true id (d V hV))))))).trans hk.symm
    obtain ⟨q, hq⟩ := existsUnique_locallyConstant_hom_descend hC hc hs πc πs (πk.trans k)
    have pre : proPSurfacePresentation P (q ∘ α) (q ∘ β) := ⟨by rw [rel_comp_map, h'.1, map_one],
      fun G _ _ a x y b => hq G (fun t => t ∘ α = x ∧ t ∘ β = y) (h'.2 G a x y b)⟩
    let φ := ((equivMap (fx (algebraicClosure K Ω) T.af ⊤) e).trans (equivOfEq hf)).symm
    refine .inl ⟨n, q ∘ α, q ∘ β, ⟨hp, hm, ⟨?_, pre⟩, hP⟩,
      ((genusBasicProperties_holds _ _ _ n hn).1 (RingEquiv.refl _) φ.toRingEquiv φ.commutes n).2 rfl, hu.2 k.le⟩
    by_contra hg
    refine not_commute_of_generatesAbelianBasis hm H (generatesAbelianBasis_of_surfacePresentation pre) ?_
    have c : ∀ i j, Commute ((q ∘ α) i) ((q ∘ β) j) := fun i j => by
      obtain rfl : n = 1 := by have := i.pos; omega
      have := pre.1
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [ProPGrothendieck.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at this
      exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)
    have s : ∀ i j : Fin n, i = j := fun i j => Fin.ext (by omega)
    rintro (i | i) (j | j)
    exacts [s i j ▸ .refl _, c i j, (c j i).symm, s i j ▸ .refl _]
  · have := o.card_pos
    obtain ⟨E, _, _, _, _, α, π, h', πc, πs, πk⟩ := openCurveProPFree_holds K Ω M C hC p P n (2 * n + (S.card - 1)) S hι hn hS o (by omega)
    generalize 2 * n + (S.card - 1) = r at α h'
    obtain ⟨q, hq⟩ := existsUnique_locallyConstant_hom_descend hC hc hs πc πs (πk.trans hk.symm)
    have pre : FeP P (q ∘ α) := fun G _ _ a x => hq G (fun t => t ∘ α = x) (h' G a x)
    have hr : 2 ≤ r := by
      by_contra hg
      exact not_commute_of_generatesAbelianBasis hm H (generatesAbelianBasis_of_free pre) fun i j => (Fin.ext (by omega) : i = j) ▸ .refl _
    have hF : IsFreeProSigmaOfRankAtEveryPrime p P Q r := ⟨hp, hm, ⟨_, hr, pre⟩, hP⟩
    exact .inr ⟨r, hF, max_of_ker_eq_unramifiedKernel_atEveryPrime openCurveProPFree_holds hF hC hc hs hk.ge hι hT hk⟩

end

end ProPGrothendieck.TowerLevels₃
