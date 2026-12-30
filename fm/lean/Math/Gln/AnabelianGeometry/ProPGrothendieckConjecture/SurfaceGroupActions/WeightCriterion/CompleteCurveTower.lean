import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Assembly.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem isLocallyConstant_algEquiv_apply₄ {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (x : Ω) : IsLocallyConstant fun s : Ω ≃ₐ[L] Ω => s x :=
  isLocallyConstant_orbit_map₂ (af := MulSemiringAction.toRingAut (Ω ≃ₐ[L] Ω) Ω) (fun z => stabilizer_isOpen_of_isIntegral (K := L) z) x

theorem exists_algEquiv_algebraicClosure_eq_algHom {K κ Ω : Type} [Field K] [Field κ] [Field Ω] [Algebra K κ] [Algebra K Ω] [IsAlgClosed κ] [Algebra.IsAlgebraic K κ] (θ : κ →ₐ[K] Ω) :
    ∃ ι : κ ≃ₐ[K] algebraicClosure K Ω, ∀ c, (ι c : Ω) = θ c := by
  let f : κ →ₐ[K] algebraicClosure K Ω := θ.codRestrict (algebraicClosure K Ω).toSubalgebra fun c =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ)
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower K κ (algebraicClosure K Ω) := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.IsAlgebraic κ (algebraicClosure K Ω) := Algebra.IsAlgebraic.tower_top (K := K) κ
  exact ⟨AlgEquiv.ofBijective f IsAlgClosed.algebraMap_bijective_of_isIntegral, fun _ => rfl⟩

theorem exists_tower_embedding_equivariant {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {M : IntermediateField K Ω}
    (ι : Qb p ≃+* algebraicClosure K Ω) {h : ProPGrothendieck.Ge M →* Y.Q} (hC : Cv M ∅) (hq : IsStableUnramifiedProPQuotient M ∅ p h) (hk : h.ker = MaxProPUnramifiedKernel M ∅ p) :
    ∃ (T : BranchedGaloisCover (Qb p) Y.Q) (ε : T.KK →+* Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ c, ε (algebraMap _ _ c) = ι c) ∧ (∀ u z, ε (T.af (h u) z) = u.1 (ε z)) ∧
      ∀ s : Ω ≃ₐ[M] Ω, ∃ τ : RingAut T.KK, ∀ z, ε (τ z) = s (ε z) := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨⟨T0, e, hR⟩, -, h1⟩ := br1_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq
  have h2 := (gk_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq ⟨ι.symm⟩ T0 e hR).2 hk
  obtain ⟨T, J, hJ⟩ := bcx_holds _ (Qb p) Y.Q (ι.symm : _ →+* _) T0
  have h3 : ∀ c, J (algebraMap _ _ (ι c)) = algebraMap _ _ c := fun c => (hJ.cst _).trans (congrArg _ (ι.symm_apply_apply c))
  have h4 : Function.Surjective J := fun z => by
    have : adjoin (Qb p) (Set.range J) ≤ J.fieldRange.toIntermediateField fun c => ⟨_, h3 c⟩ := adjoin_le_iff.2 fun _ h => h
    exact this (hJ.gen ▸ mem_top)
  let J' := RingEquiv.ofBijective J ⟨J.injective, h4⟩
  have h5 : ∀ z, J'.symm (J z) = z := J'.symm_apply_apply
  refine ⟨T, e.toRingHom.comp J'.symm.toRingHom, ((glu_holds₂ _ (Qb p) Y.Q _ T0 T0 T T J J hJ hJ).2.2.2.2 _).1 h2, fun c => ?_, fun u z => ?_, fun s => ?_⟩
  · show e (J'.symm _) = _
    rw [← h3, h5, e.commutes]
    rfl
  · obtain ⟨z, rfl⟩ := h4 z
    show e (J'.symm _) = u.1 (e (J'.symm _))
    rw [← hJ.eqv, h5, h5, hR.2]
  · obtain ⟨-, τ, -, -, h6, -⟩ := h1 T0 e hR s
    exact ⟨(J'.symm.trans τ).trans J', fun z => (congrArg e (J'.symm_apply_apply _)).trans (h6 _)⟩

theorem curveFibreComparison_holds : CurveFibreComparison := by
  rintro p _ Y Z A - k hk ⟨Ω, _, _, _, M, θ, h, hC, h1, h2, h3, h4⟩
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have hn := Ge_normal₃ M
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨T, ε, t1, t2, t3, t4⟩ := exists_tower_embedding_equivariant Y ι.toRingEquiv hC hq h3
  replace t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => (t2 c).trans (hι c)
  refine ⟨T, t1, fun B => ?_⟩
  let cj : (Ω ≃ₐ[M] Ω) → ProPGrothendieck.Ge M → ProPGrothendieck.Ge M := fun s u => ⟨s * u.1 * s⁻¹, hn.conj_mem _ u.2 s⟩
  let C : Set (Z.E × (Ω ≃ₐ[M] Ω)) := {x | (∀ y, x.2 (θ y) = θ (Z.pr x.1 y)) ∧ ∀ u, h (cj x.2 u) = Z.κ x.1 (h u)}
  have c1 : IsClosed C := by
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun y => ?_).inter (isClosed_iInter fun u => ?_)
    · exact ⟨(((isLocallyConstant_algEquiv_apply₄ (θ y)).comp_continuous continuous_snd).prodMk
        ((isLocallyConstant_algEquiv_apply₄ y).comp_continuous (Z.con.2.2.comp continuous_fst))) {w | w.1 = θ w.2}ᶜ⟩
    · simp only [← Z.con.2.1.eq_iff, (Z.inn _ _).1]
      exact isClosed_eq (Z.con.1.comp (h1.comp (Continuous.subtype_mk (by fun_prop) _))) (by fun_prop)
  have c2 : IsOpen {s : Ω ≃ₐ[M] Ω | ∀ z ∈ B, s (ε z) = ε z} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun z _ => isOpen_stabilizer_algEquiv M _
  have c3 := ((c1.inter (c2.isClosed_compl.preimage continuous_snd)).isCompact.image continuous_fst).isClosed.isOpen_compl
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c3.inter (k.fixingSubgroup_isOpen.preimage Z.con.2.2)) ⟨by
    rintro ⟨⟨e, s⟩, ⟨⟨a1, a2⟩, a3⟩, rfl : e = 1⟩
    have a4 : s ∈ ProPGrothendieck.Ge M := (mem_Ge_iff_fixes_algebraic M s).2 fun x hx => by
      have := a1 (ι.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      simpa [← hι] using this
    have a5 : h ⟨s, a4⟩ = 1 := NodalSurfaceGroup.as_center (compact_totallyDisconnected_proP_of_qt M hq).2.2 (surfaceSystem_top_of_isProPSurfaceGroup Y.sf) fun q => by
      obtain ⟨u, rfl⟩ := h2 q
      have : h (⟨s, a4⟩ * u * ⟨s, a4⟩⁻¹) = h u := (a2 u).trans (by simp)
      rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    exact a3 fun z _ => ((t3 ⟨s, a4⟩ z).symm.trans (by simp [a5])), by simp⟩
  refine ⟨N.toOpenSubgroup, fun e he heN => ?_⟩
  obtain ⟨b1, b2⟩ := hN heN
  let σ : Qb p ≃ₐ[k] Qb p := k.fixingSubgroupEquiv ⟨Z.pr e, b2⟩
  obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ M hC.2.2.1 ((ι.symm.trans σ).trans ι)
  have b3 : ∀ y, θ (σ y) = s (θ y) := fun y => by
    rw [← hι, ← hι, ← restrictToConstants_apply, hs]
    simp
  obtain ⟨q, b4⟩ := h4 s σ _ b3 ⟨e, he, rfl, rfl⟩
  obtain ⟨u, rfl⟩ := h2 q
  have b5 : (e, u⁻¹.1 * s) ∈ C := ⟨fun y => by
    show u⁻¹.1 (s (θ y)) = θ (σ y)
    rw [← b3]
    exact (mem_Ge_iff_fixes_algebraic M _).1 u⁻¹.2 _ ((Algebra.IsAlgebraic.isAlgebraic _).algHom θ), fun v => by
    have : cj (u⁻¹.1 * s) v = u⁻¹ * cj s v * u := Subtype.ext (by simp [cj, mul_assoc])
    show h (cj (u⁻¹.1 * s) v) = Z.κ e (h v)
    rw [this, map_mul, map_mul, b4 v (cj s v) rfl, map_inv]
    group⟩
  generalize u⁻¹.1 * s = s' at b5
  obtain ⟨τ, hτ⟩ := t4 s'
  refine ⟨τ, fun c => ε.injective ?_, fun d z => ε.injective ?_, fun z hz => ε.injective ?_⟩
  · rw [hτ, t2, t2]
    exact b5.1 c
  · obtain ⟨v, rfl⟩ := h2 d
    rw [hτ, t3, ← b5.2 v, t3, hτ]
    simp [cj]
  · rw [hτ]
    by_contra hz'
    exact b1 ⟨(e, s'), ⟨b5, fun a => hz' (a z hz)⟩, rfl⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
