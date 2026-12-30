import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise

theorem exists_geometric_surjective_hom {p : ℕ} [Fact p.Prime] {K κ Ω Q E : Type} [Field K] [Field κ] [Field Ω] [Algebra K κ] [Algebra K Ω] [IsAlgClosed κ] [Algebra.IsAlgebraic K κ]
    [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [T2Space E] {M : IntermediateField K Ω} {θ : κ →ₐ[K] Ω} {i : (Ω ≃ₐ[M] Ω) →* E}
    {π : E →* (κ ≃ₐ[K] κ)} {j : Q →* E} (hjc : Continuous j) (hj : Function.Injective j) (hk : π.ker = j.range) (hic : Continuous i) (his : Function.Surjective i)
    (hi : i.ker = (MaxProPUnramifiedKernel M ∅ p).map (ProPGrothendieck.Ge M).subtype) (hπi : ∀ s y, θ (π (i s) y) = s (θ y)) :
    ∃ h : ProPGrothendieck.Ge M →* Q, (∀ s, j (h s) = i s.1) ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel M ∅ p := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  have hG : ∀ s, s ∈ ProPGrothendieck.Ge M ↔ i s ∈ j.range := fun s => by
    rw [← hk, mem_Ge_iff_fixes_algebraic]
    refine ⟨fun H => AlgEquiv.ext fun c => θ.injective ?_, fun H x hx => ?_⟩
    · exact (hπi s c).trans (H _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ))
    · obtain ⟨c, hc⟩ := σ.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
      obtain rfl : θ c = x := (hσ c).symm.trans (congrArg Subtype.val hc)
      rw [← hπi, MonoidHom.mem_ker.1 H]
      rfl
  choose u hu using fun s : ProPGrothendieck.Ge M => (hG s.1).1 s.2
  let h : ProPGrothendieck.Ge M →* Q := MonoidHom.mk' u fun _ _ => hj (by simp [hu])
  have hh : ∀ s : ProPGrothendieck.Ge M, j (h s) = i s.1 := hu
  refine ⟨h, hh, ?_, fun q => ?_, ?_⟩
  · rw [(hjc.isClosedEmbedding hj).isInducing.continuous_iff]
    exact (hic.comp continuous_subtype_val).congr fun s => (hh s).symm
  · obtain ⟨s, e⟩ := his (j q)
    exact ⟨⟨s, (hG s).2 ⟨q, e.symm⟩⟩, hj ((hh _).trans e)⟩
  · ext s
    rw [MonoidHom.mem_ker, ← hj.eq_iff, hh, map_one, ← MonoidHom.mem_ker, hi]
    exact Subgroup.mem_map_iff_mem Subtype.val_injective

theorem exists_tower_embedding_compatible_with_automorphisms {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {k K Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {M : IntermediateField K Ω} (η : k →+* Qb p) (ι : k ≃+* algebraicClosure K Ω) {h : ProPGrothendieck.Ge M →* Y.Q} (hC : Cv M ∅) (hq : IsStableUnramifiedProPQuotient M ∅ p h) (hk : h.ker = MaxProPUnramifiedKernel M ∅ p) :
    ∃ (T : BranchedGaloisCover k Y.Q) (ε : T.KK →+* Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ c, ε (algebraMap _ _ c) = ι c) ∧ (∀ u z, ε (T.af (h u) z) = u.1 (ε z)) ∧
      ∀ s : Ω ≃ₐ[M] Ω, ∃ τ : RingAut T.KK, ∀ z, ε (τ z) = s (ε z) := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨⟨T0, e, hR⟩, -, h1⟩ := br1_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq
  have h2 := (gk_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq ⟨η.comp ι.symm⟩ T0 e hR).2 hk
  obtain ⟨T, J, hJ⟩ := bcx_holds _ k Y.Q (ι.symm : _ →+* _) T0
  have h3 : ∀ c, J (algebraMap _ _ (ι c)) = algebraMap _ _ c := fun c => (hJ.cst _).trans (congrArg _ (ι.symm_apply_apply c))
  have h4 : Function.Surjective J := fun z => by
    have : adjoin k (Set.range J) ≤ J.fieldRange.toIntermediateField fun c => ⟨_, h3 c⟩ := adjoin_le_iff.2 fun _ h => h
    exact this (hJ.gen ▸ mem_top)
  let J' := RingEquiv.ofBijective J ⟨J.injective, h4⟩
  have h5 : ∀ z, J'.symm (J z) = z := J'.symm_apply_apply
  refine ⟨T, e.toRingHom.comp J'.symm.toRingHom, ((glu_holds₂ _ k Y.Q _ T0 T0 T T J J hJ hJ).2.2.2.2 _).1 h2, fun c => ?_, fun u z => ?_, fun s => ?_⟩
  · show e (J'.symm _) = _
    rw [← h3, h5, e.commutes]
    rfl
  · obtain ⟨z, rfl⟩ := h4 z
    show e (J'.symm _) = u.1 (e (J'.symm _))
    rw [← hJ.eqv, h5, h5, hR.2]
  · obtain ⟨-, τ, -, -, h6, -⟩ := h1 T0 e hR s
    exact ⟨(J'.symm.trans τ).trans J', fun z => (congrArg e (J'.symm_apply_apply _)).trans (h6 _)⟩

theorem towerActionOfCurve_of_fullTowerExistence : ProPGrothendieck.SurfaceActionWeightCriterion.FullTowerExistence → ProPGrothendieck.SurfaceActionWeightCriterion.TowerActionOfCurve := by
  rintro tx p _ Y Z W K _ _ _ _ _ F D π cv pc ps pe hP hF hn ⟨Ω, _, _, _, M, θ, i, hC, ic, is, ik, ie⟩
  obtain ⟨η⟩ := (tx p W.X).1
  have := cv.2.2.2.1
  have := hC.2.2.2.1
  have : CharZero F := (algebraMap F W.X.Ω).charZero
  have hk : π.ker = Z.j.range := by
    rw [← W.rng.2.1]
    ext e
    simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff, pe, AlgEquiv.one_apply]
  obtain ⟨h, hh, h1, h2, h3⟩ := exists_geometric_surjective_hom Z.con.1 Z.con.2.1 hk ic is ik ie
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨T, ε, t1, t2, t3, t4⟩ := exists_tower_embedding_compatible_with_automorphisms Y η ι.toRingEquiv hC hq h3
  replace t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => (t2 c).trans (hι c)
  have ex : ∀ e, ∃ τ : RingAut T.KK, ∀ s, i s = e → ∀ z, ε (τ z) = s (ε z) := fun e => by
    obtain ⟨s, rfl⟩ := is e
    obtain ⟨τ, hτ⟩ := t4 s
    refine ⟨τ, fun s' a z => (hτ z).trans ?_⟩
    obtain ⟨u, a1, a2⟩ := ik.le (show s⁻¹ * s' ∈ i.ker by simp [a])
    have a3 := t3 u z
    rw [MonoidHom.mem_ker.1 (h3.ge a1), map_one, show u.1 = s⁻¹ * s' from a2] at a3
    have a4 := congrArg s a3
    simpa using a4
  choose f hf using ex
  let Φ : Z.E →* RingAut T.KK := MonoidHom.mk' f fun d e => by
    obtain ⟨s, rfl⟩ := is d
    obtain ⟨t, rfl⟩ := is e
    refine RingEquiv.ext fun z => ε.injective ?_
    rw [hf _ (s * t) (map_mul _ _ _)]
    show _ = ε (f (i s) (f (i t) z))
    rw [hf _ s rfl, hf _ t rfl]
    rfl
  have hΦ : ∀ s z, ε (Φ (i s) z) = s (ε z) := fun s => hf _ s rfl
  have hj : ∀ q, Φ (Z.j q) = T.af q := fun q => by
    obtain ⟨u, rfl⟩ := h2 q
    exact RingEquiv.ext fun z => ε.injective (by rw [hh, hΦ, t3])
  refine ⟨T, Φ, t1, fun e => ⟨fun c => ε.injective ?_, fun d z => ?_, by simp⟩, hj, fun z => ?_, W.rng.2.1, W.rng.2.2⟩
  · obtain ⟨s, rfl⟩ := is e
    rw [hΦ, t2, t2, ← pe, ie]
  · rw [← hj, ← hj, (Z.inn e d).1, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · have := isGalois_of_isAlgClosed_of_charZero M
    refine (ic.isClosedMap.isQuotientMap ic is).isOpen_preimage.1 ?_
    convert isOpen_stabilizer_algEquiv M (ε z) using 1
    exact Set.ext fun s => ⟨fun a => (hΦ s z).symm.trans (congrArg ε a), fun a => ε.injective ((hΦ s z).trans a)⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
