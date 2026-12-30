import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_branchedGaloisCover_embedding {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {k K Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {M : IntermediateField K Ω} (η : k →+* Qb p) (ι : k ≃+* algebraicClosure K Ω) {h : ProPGrothendieck.Ge M →* Y.Q} (hC : Cv M ∅) (hq : IsStableUnramifiedProPQuotient M ∅ p h) (hk : h.ker = MaxProPUnramifiedKernel M ∅ p) :
    ∃ (T : BranchedGaloisCover k Y.Q) (ε : T.KK →+* Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ c, ε (algebraMap _ _ c) = ι c) ∧ (∀ u z, ε (T.af (h u) z) = u.1 (ε z)) ∧
      ∀ s : Ω ≃ₐ[M] Ω, ∃ τ : RingAut T.KK, ∀ z, ε (τ z) = s (ε z) := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨⟨T0, e, hR⟩, -, h1⟩ := br1_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq
  have h2 := (gk_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq ⟨η.comp ι.symm.toRingHom⟩ T0 e hR).2 hk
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

theorem familyTower_holds : FamilyTower := by
  rintro p _ Y k F E _ _ _ _ _ _ _ _ _ _ _ j π κ ⟨η⟩ ⟨j1, j2, -, -, j3, j4⟩ ⟨Ω, _, _, _, M, θ, i, hC, i1, i2, i3, i4⟩
  have : CharZero F := (algebraMap F k).charZero
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have hn := Ge_normal₃ M
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  have g1 : ∀ s, s ∈ ProPGrothendieck.Ge M ↔ i s ∈ j.range := fun s => by
    rw [← j3, MonoidHom.mem_ker, mem_Ge_iff_fixes_algebraic]
    refine ⟨fun a => AlgEquiv.ext fun y => θ.injective ?_, fun a x hx => ?_⟩
    · exact (i4 s y).trans (a _ ((Algebra.IsAlgebraic.isAlgebraic _).algHom θ))
    · have := i4 s (ι.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      simpa [← hι, a] using this.symm
  let h : ProPGrothendieck.Ge M →* Y.Q := (MonoidHom.ofInjective j2).symm.toMonoidHom.comp ((i.comp (ProPGrothendieck.Ge M).subtype).codRestrict _ fun s => (g1 s.1).1 s.2)
  have g2 : ∀ s, j (h s) = i s.1 := fun s => MonoidHom.apply_ofInjective_symm j2 _
  have h1 : Continuous h := by
    rw [(j1.isClosedEmbedding j2).isInducing.continuous_iff]
    exact (i1.comp continuous_subtype_val).congr fun s => (g2 s).symm
  have h2 : Function.Surjective h := fun q => by
    obtain ⟨s, hs⟩ := i2 (j q)
    exact ⟨⟨s, (g1 s).2 ⟨q, hs.symm⟩⟩, j2 ((g2 _).trans hs)⟩
  have h3 : h.ker = MaxProPUnramifiedKernel M ∅ p := by
    ext s
    rw [MonoidHom.mem_ker, ← j2.eq_iff, g2, map_one, ← MonoidHom.mem_ker, i3]
    exact Subgroup.mem_map_iff_mem (f := (ProPGrothendieck.Ge M).subtype) Subtype.val_injective
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨T, ε, t1, t2, t3, t4⟩ := exists_branchedGaloisCover_embedding Y η ι.toRingEquiv hC hq h3
  replace t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => (t2 c).trans (hι c)
  refine ⟨T, t1, fun B => ?_⟩
  let S : Subgroup (Ω ≃ₐ[M] Ω) := ⨅ z ∈ B, MulAction.stabilizer _ (ε z)
  have c1 : ∀ s, s ∈ S ↔ ∀ z ∈ B, s (ε z) = ε z := fun s => by simp [S, Subgroup.mem_iInf]
  have c2 : IsOpen (S : Set (Ω ≃ₐ[M] Ω)) := by
    rw [show (S : Set (Ω ≃ₐ[M] Ω)) = ⋂ z ∈ B, {s | s (ε z) = ε z} from Set.ext fun s => (c1 s).trans (by simp)]
    exact isOpen_biInter_finset fun z _ => isOpen_stabilizer_algEquiv M _
  have c3 := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (i1.isClosedMap.isQuotientMap i1 i2)).isOpenMap _ c2
  refine ⟨⟨S.map i, c3⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨τ, hτ⟩ := t4 s
  refine ⟨τ, fun c => ε.injective ?_, fun d z => ε.injective ?_, fun z hz => ε.injective ?_⟩
  · rw [hτ, t2, t2, i4]
  · obtain ⟨v, rfl⟩ := h2 d
    have : κ (i s) (h v) = h ⟨s * v.1 * s⁻¹, hn.conj_mem _ v.2 s⟩ := j2 (by simp [j4, g2])
    rw [hτ, t3, this, t3, hτ]
    simp
  · rw [hτ]
    exact (c1 s).1 hs z hz
end ProPGrothendieck.TowerLevels₃
