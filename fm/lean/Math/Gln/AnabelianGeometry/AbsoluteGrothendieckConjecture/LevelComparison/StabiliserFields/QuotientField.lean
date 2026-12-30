import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.LargerFixedFieldPlaces

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fd_l_stab {k G KK : Type} [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field KK]
    [Algebra k KK] {af : G →* RingAut KK} (hL : Lin k af) {O : Place k KK} {z f : G} (hz : MapsPlaceTo af z O O)
    (hf : f ∈ Cyc z) : MapsPlaceTo af f O O := by
  let S : Subgroup G :=
    { carrier := {g : G | MapsPlaceTo af g O O}
      one_mem' := fun w => by rw [ringAutAction_one_apply]
      mul_mem' := fun {a b} ha hb w => by rw [ringAutAction_mul_apply₂]; exact (hb w).trans (ha _)
      inv_mem' := fun {a} ha w => by
        have h := ha (af a⁻¹ w)
        rw [← ringAutAction_mul_apply₂, mul_inv_cancel, ringAutAction_one_apply] at h
        exact h.symm }
  have hc : IsClosed (S : Set G) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    obtain ⟨w, hw⟩ := not_forall.1 hg
    have h1 : IsOpen {a : G | af (g⁻¹ * a) w = w} := (hL.2 w).preimage (continuous_const.mul continuous_id)
    filter_upwards [h1.mem_nhds (show af (g⁻¹ * g) w = w by rw [inv_mul_cancel, ringAutAction_one_apply])] with a ha ha'
    apply hw
    have h2 : af a w = af g w := by rw [← mul_inv_cancel_left g a, ringAutAction_mul_apply₂, ha]
    rw [← h2]; exact ha' w
  exact Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le (H := S)).2 hz) hc hf

theorem fd_L_main : fd_L p := by
  intro G _ _ _ _ _ _ D _ _ _ _ _ _ KK _ _ af M _ _ j q al z O hLin hFix hqc hqs hker hst hinj hfree
  have hcl : IsClosed (q.ker : Set G) := isClosed_singleton.preimage hqc
  have : CompactSpace q.ker := isCompact_iff_compactSpace.1 hcl.isCompact
  have hk : ∀ f ∈ Set.range q.ker.subtype, ∀ c : Qb p, af f (algebraMap (Qb p) KK c) = algebraMap (Qb p) KK c :=
    fun f _ c => hLin.1 f c
  have hS : ∀ e : G, ∀ f ∈ Set.range q.ker.subtype, e⁻¹ * f * e ∈ Set.range q.ker.subtype := by
    rintro e _ ⟨g, rfl⟩
    exact ⟨⟨e⁻¹ * g * e, by simpa using (MonoidHom.normal_ker q).conj_mem _ g.2 e⁻¹⟩, rfl⟩
  have hO : ∀ w : KK, IsOpen {g : q.ker | af (q.ker.subtype g) w = w} := fun w =>
    (hLin.2 w).preimage continuous_subtype_val
  obtain ⟨hG, hA⟩ := isGalois_fixedFieldOfSet_range_and_surjective (hk := hk) hO
  have hle : q.ker ≤ (fixedFieldOfSetAction (hk := hk) hS).ker := fun f hf => RingEquiv.ext fun w => Subtype.ext (w.2 _ ⟨⟨f, hf⟩, rfl⟩)
  let ad : D →* RingAut (fixedFieldOfSet af _ hk) := q.liftOfSurjective hqs ⟨fixedFieldOfSetAction hS, hle⟩
  have had : ∀ f : G, ad (q f) = fixedFieldOfSetAction hS f := fun f => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ f
  have hjm : ∀ m : M, j m ∈ fixedFieldOfSet af _ hk := fun m f _ => (hFix (j m)).2 ⟨m, rfl⟩ f
  let j' : M →ₐ[Qb p] fixedFieldOfSet af _ hk :=
    { toFun := fun m => ⟨j m, hjm m⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j a b)
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun a b => Subtype.ext (map_add j a b)
      commutes' := fun s => Subtype.ext (j.commutes s) }
  let dn : Place (Qb p) KK → Place (Qb p) (fixedFieldOfSet af _ hk) := fun A =>
    ⟨A.1.comap (algebraMap _ KK), fun s => A.2.1 s, valuationSubring_comap_ne_top_of_isAlgebraic₂ A.2.2⟩
  have hdn : ∀ (f : G) (A B : Place (Qb p) KK), MapsPlaceTo af f A B → MapsPlaceTo ad (q f) (dn A) (dn B) := fun f A B h w => by
    rw [had]; exact h w
  have hup : ∀ (f : G) (A B : Place (Qb p) KK), MapsPlaceTo ad (q f) (dn A) (dn B) → ∃ g : G, q g = q f ∧ MapsPlaceTo af g A B := by
    intro f A B h
    obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := fixedFieldOfSet af _ hk) A.1 (B.1.comap (af f : KK →+* KK))
      fun l => by have := h l; rw [had] at this; exact this
    obtain ⟨g, hg⟩ := hA δ
    refine ⟨f * g, by rw [map_mul, show q g = 1 from g.2, mul_one], fun w => (hδ w).trans ?_⟩
    show af f (δ w) ∈ B.1 ↔ _
    rw [← hg, ← ringAutAction_mul_apply₂]; rfl
  have hq0 := hqc.isClosedMap.isQuotientMap hqc hqs
  have hLd : Lin (Qb p) ad := by
    refine ⟨fun d c => ?_, fun w => hq0.isOpen_preimage.1 ?_⟩
    · obtain ⟨f, rfl⟩ := hqs d
      rw [had]; exact Subtype.ext (hLin.1 f c)
    · have : q ⁻¹' {d : D | ad d w = w} = {f : G | af f w = w} := Set.ext fun f => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, had]; exact Subtype.ext_iff
      rw [this]; exact hLin.2 w
  refine ⟨fixedFieldOfSet af _ hk, inferInstance, inferInstance, (fixedFieldOfSet af _ hk).val, ad, j', fun i => dn (O i),
    hLd, fun d => ⟨fun h => ?_, fun h => ?_⟩, fun w => ⟨fun h => ?_, ?_⟩,
    ⟨fun i d => ?_, fun B => ?_⟩, fun i i' d h => ?_, fun w => ⟨?_, fun h => ?_⟩, fun f l => by rw [had]; rfl⟩
  · obtain ⟨f, rfl⟩ := hqs d
    rw [had] at h
    obtain ⟨g, hg⟩ := hA (AlgEquiv.ofRingEquiv (f := af f) fun l => congrArg Subtype.val (DFunLike.congr_fun h l))
    have h2 := hker ((g : G)⁻¹ * f) (RingEquiv.ext fun w => by
      rw [ringAutAction_mul_apply₂, show af f w = af (q.ker.subtype g) w from (hg w).symm]
      exact ringAutAction_inv_apply_apply af _ w)
    rw [map_mul, map_inv, show q g = 1 from g.2, inv_one, one_mul] at h2
    exact Subgroup.mem_bot.2 h2
  · rw [Subgroup.mem_bot.1 h, map_one]
  · obtain ⟨m, hm⟩ := (hFix w).1 fun f => by have := h (q f); rw [had] at this; exact congrArg Subtype.val this
    exact ⟨m, Subtype.ext hm⟩
  · rintro ⟨m, rfl⟩ d
    obtain ⟨f, rfl⟩ := hqs d
    rw [had]; exact Subtype.ext ((hFix (j m)).2 ⟨m, rfl⟩ f)
  · rw [sup_bot_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨f, rfl⟩ := hqs d
      obtain ⟨g, hg, h1⟩ := hup f _ _ h
      exact hg ▸ (hst i).2 g h1
    · exact fd_l_stab hLd (hdn _ _ _ (hst i).1) h
  · obtain ⟨A, hA'⟩ := exists_valuationSubring_comap_algebraMap_eq₄ (M := fixedFieldOfSet af _ hk) (KK := KK) B.1
    have hAn : A ≠ ⊤ := fun ht => B.2.2 (by
      rw [← hA', ht]
      exact ValuationSubring.ext _ _ fun _ => ⟨fun _ => ValuationSubring.mem_top _,
        fun _ => ValuationSubring.mem_top _⟩)
    let Ap : Place (Qb p) KK := ⟨A, fun s => by have := B.2.1 s; rw [← hA'] at this; exact this, hAn⟩
    have hB : dn Ap = B := Subtype.ext hA'
    rw [← hB]
    rcases hfree Ap with ⟨c, f, hf⟩ | h
    · exact Or.inl ⟨c, q f, hdn f _ _ hf⟩
    · refine Or.inr fun d hd => ?_
      obtain ⟨f, rfl⟩ := hqs d
      obtain ⟨g, hg, h1⟩ := hup f _ _ hd
      exact Subgroup.mem_bot.2 (hg ▸ h g h1)
  · obtain ⟨f, rfl⟩ := hqs d
    obtain ⟨g, -, h1⟩ := hup f _ _ h
    exact hinj i i' g h1
  · rintro ⟨l, rfl⟩ f hf
    exact l.2 _ ⟨⟨f, hf⟩, rfl⟩
  · exact ⟨⟨w, by rintro _ ⟨g, rfl⟩; exact h g g.2⟩, rfl⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
