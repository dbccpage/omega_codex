import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Polynomial IntermediateField ProPGrothendieck.CurveTowers AbsoluteGrothendieck
open AbsoluteGrothendieck.L0 (Qb)
theorem closedSurfaceExamples_holds : ClosedSurfaceExamples := by
  classical
  intro g hg H
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  obtain ⟨K, W, _, nf, _, _, _, _, _, x, y, hM, hG, tx, -⟩ := exists_hyperelliptic_curve_over_numberField (p := 0) (Φ := X ^ (2 * (m + 1) + 1) + C 1) ((isMonicOfDegree_X_pow ℤ _).add_right (by rw [natDegree_C]; omega)) (by simp) (C.c0_pol (by simp))
  generalize ht : K⟮x, y⟯ = M at hM hG
  let A := algebraicClosure K W
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ K _
  obtain ⟨Q, _, _, _, _, a, b, h, pre, h1, h2, hk⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS .univ hM ⟨(IsAlgClosed.lift : A →ₐ[ℚ] PadicAlgCl 2).toRingHom⟩ hG
  have := hM.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨⟨c1, c2, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main K W M ∅ hM .univ Q h h1 h2 hk.ge
  obtain ⟨E, _, _, _, _, j, i, j1, j2, i1, i2, i3, i4⟩ := FreeGroupTowers.exists_quotient_by_ker_map_subtype (Ge M) (isClosed_Ge M) h h1 h2 (hk ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel _ _ _)
  have : CompactSpace E := i2.compactSpace i1
  have : IsGalois K A := inferInstance
  let r := restrictRestrictAlgEquivMapHom K A M W
  have ra : ∀ s (x : A), (r s x : W) = s x := restrictRestrictAlgEquivMapHom_apply A M
  have rk : ∀ s, r s = 1 ↔ s ∈ Ge M := fun s => by
    rw [mem_Ge_iff_fixes_algebraic]
    exact ⟨fun hs x hx => (ra s ⟨x, mem_algebraicClosure_iff.2 hx⟩).symm.trans (by rw [hs]; rfl),
      fun hs => AlgEquiv.ext fun x => Subtype.ext ((ra s x).trans (hs _ (mem_algebraicClosure_iff.1 x.2)))⟩
  let π : E →* (A ≃ₐ[K] A) := i.liftOfRightInverse _ (Function.rightInverse_surjInv i2) ⟨r, fun s hs => (rk s).2 (Subgroup.map_subtype_le _ (i3.le hs))⟩
  have e : ∀ s, π (i s) = r s := fun x => i.liftOfRightInverse_comp_apply _ _ _ x
  have πk : π.ker = j.range := Subgroup.ext fun y => by
    obtain ⟨s, rfl⟩ := i2 y
    refine ⟨fun hy => ⟨_, i4 ⟨s, (rk s).1 ((e s).symm.trans hy)⟩⟩, fun ⟨q, hq⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := h2 q
    rw [← hq, i4, MonoidHom.mem_ker, e]
    exact (rk _).2 x.2
  obtain ⟨V₀, v0, -⟩ : ∃ V, IsPlaceTrivialOnConstants K V ∧ x ∉ V := by
    have : IsIntegrallyClosedIn (integralClosure K W).toSubring W := inferInstanceAs (IsIntegrallyClosedIn (integralClosure K W) W)
    obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := x) (R := (integralClosure K W).toSubring) fun o => tx (IsIntegral.isAlgebraic o)
    exact ⟨V, ⟨fun o => b (o ▸ trivial), fun z o => a o.isIntegral⟩, b⟩
  have i0 : ∀ V, IsPlaceTrivialOnConstants K V → h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V v => Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, by
    rintro _ ⟨u, l, rfl⟩
    exact hk.ge (Subgroup.mem_sInf.2 fun U w => w.2.2.2 V v id u l)⟩
  have πc : Continuous π := (i1.isClosedMap.isQuotientMap i1 i2).continuous_iff.2 ((FinitelyGeneratedFields.gh_cont A M).congr fun s => (e s).symm)
  have πs : Function.Surjective π := fun σ => let ⟨s, hs⟩ := FinitelyGeneratedFields.gh_surj A M hM.2.2.1 σ; ⟨i s, (e s).trans hs⟩
  have : TotallyDisconnectedSpace E := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension j π j1 j2 πc πk
  have : MeasureValuedCocycles.Pf Q := {}
  have : MeasureValuedCocycles.Pf E := {}
  have mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup 2 .univ {{1}} M ∅ h := ⟨hM, h1, h2, hk, by
    obtain ⟨Q, _, _, _, _, a, b, h, hS, h1, h2, hk⟩ := ProSigmaSurfaceGroups.completeCurveProPGroup_holds K W M ∅ hM 2 {2} _ ⟨(IsAlgClosed.lift : A →ₐ[ℚ] PadicAlgCl 2).toRingHom⟩ hG hg
    obtain ⟨x, y, n⟩ := mvN (surfaceGroup_singleton_iff_isProPSurfaceGroup.1 hS)
    obtain ⟨x, rfl⟩ := h2 x
    obtain ⟨y, rfl⟩ := h2 y
    refine ⟨x, y, fun o => n ?_⟩
    have o' : h _ = 1 := hk.ge o
    simpa [mul_inv_eq_iff_eq_mul] using o', Set.ext fun _ => ⟨fun o => ⟨V₀, v0, o.trans (i0 _ v0).symm⟩, fun ⟨V, v, o⟩ => o.trans (i0 V v)⟩⟩
  refine H K A Q E j π ⟨j1, j2, πc, πs, πk⟩ nf (m + 1) a b hg ⟨by rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators]; exact pre.1, fun T _ _ u v ξ r => ?_⟩ rfl
    ⟨2, Nat.prime_two, W, _, _, ‹_›, M, _, A.val, h, i, mc, i1, i2, i4, fun s y => e s ▸ ra s y⟩
  obtain ⟨t, ⟨t0, ta, tb⟩, tu⟩ := pre.2 T (fun _ _ _ => trivial) u v ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators u v ξ).symm.trans r)
  exact ⟨t, ⟨t0, congrFun ta, congrFun tb, fun c => c.elim0⟩, fun s ⟨s0, sa, sb, _⟩ => tu s ⟨s0, funext sa, funext sb⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
