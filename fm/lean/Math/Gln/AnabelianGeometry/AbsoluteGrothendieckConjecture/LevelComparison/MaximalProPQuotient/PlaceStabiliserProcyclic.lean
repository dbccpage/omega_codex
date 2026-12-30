import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.ProPResidual
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.CurveGroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CyclicInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.ProfiniteGroups

namespace AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]
theorem procyclic_of_cyclic_quotient_images {H : Subgroup G} (hH : IsClosed (H : Set G)) (h : ∀ W : OpenNormalSubgroup G, ∃ ν : G, ∀ s ∈ H,
    QuotientGroup.mk' W.toSubgroup s ∈ Subgroup.zpowers (QuotientGroup.mk' W.toSubgroup ν)) : ∃ ν ∈ H, H ≤ Cyc ν := by
  let T : OpenNormalSubgroup G → Set G := fun W => (H : Set G) ∩ QuotientGroup.mk' W.toSubgroup ⁻¹'
    {a | ∀ s ∈ H, QuotientGroup.mk' W.toSubgroup s ∈ Subgroup.zpowers a}
  have hc : ∀ W : OpenNormalSubgroup G, IsClosed (T W) := fun W => by
    have : DiscreteTopology (G ⧸ W.toSubgroup) := QuotientGroup.discreteTopology W.isOpen
    exact hH.inter ((isClosed_discrete _).preimage QuotientGroup.continuous_mk)
  have hm : ∀ W W' : OpenNormalSubgroup G, W.toSubgroup ≤ W'.toSubgroup → T W ⊆ T W' := fun W W' k ν hν =>
    ⟨hν.1, fun s hs => by
      obtain ⟨i, hi⟩ := hν.2 s hs
      refine ⟨i, ?_⟩
      dsimp only at hi ⊢
      rw [← map_zpow] at hi ⊢
      exact QuotientGroup.eq.2 (k (QuotientGroup.eq.1 hi))⟩
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup G).Normal⟩⟩
  obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun W W' => ⟨W ⊓ W', hm _ _ fun a ha => ha.1, hm _ _ fun a ha => ha.2⟩) (fun W => by
      obtain ⟨ν, hν⟩ := h W
      obtain ⟨m, hm⟩ := (Subgroup.le_zpowers_iff _ (H.map (QuotientGroup.mk' W.toSubgroup))).1 (by
        rintro _ ⟨s, hs, rfl⟩; exact hν s hs)
      obtain ⟨a, ha, e⟩ := hm.ge (Subgroup.mem_zpowers _)
      exact ⟨a, ha, fun s hs => by rw [e, ← hm]; exact ⟨s, hs, rfl⟩⟩) (fun W => (hc W).isCompact) hc
  rw [Set.mem_iInter] at hν
  refine ⟨ν, (hν this.some).1, fun s hs => mem_procyclic_of_forall_open_normal fun N h1 h2 => ?_⟩
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen h2
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 ((hν ⟨⟨N, h2⟩, h1⟩).2 s hs)
  refine ⟨i, (QuotientGroup.eq_one_iff _).1 ?_⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, mul_inv_eq_one]
  exact hi.symm

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {KK : Type} [Field KK] [Algebra k KK]
  {af : G →* RingAut KK} {M1 : Type} [Field M1] [Algebra (RatFunc k) M1] [FiniteDimensional (RatFunc k) M1]
  [Algebra k M1] [IsScalarTower k (RatFunc k) M1] {j : M1 →ₐ[k] KK}
theorem procyclic_of_fixes_place (hL : Lin k af) (hfa : ∀ d : G, af d = 1 → d = 1) (hFx : Fix af j) (O : Place k KK) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hO : ∀ s ∈ H, MapsPlaceTo af s O O) : ∃ ν ∈ H, H ≤ Cyc ν := by
  let : Algebra M1 KK := (j : M1 →+* KK).toAlgebra
  have : CharZero M1 := charZero_of_injective_algebraMap (algebraMap k M1).injective
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M1 (AlgebraicClosure M1)
  obtain ⟨ι, ρ, hρc, hρs, hb, hc, hd, he⟩ := absoluteGalois_surjective_onto_compact_group (M := M1) hL.2 (fun z h => (hFx z).1 h)
    (fun f m => (hFx (j m)).2 ⟨m, rfl⟩ f) (MonoidHom.id G) continuous_id (fun f => ⟨f, rfl⟩) hfa
  have hR : isEquivariantClosureEmbedding af ι ρ := ⟨hb, hc, hd, he⟩
  obtain ⟨V, hV⟩ := (compact_group_place_orbits k M1 G KK af j hL hFx).2.1 O
  let S : Subgroup G :=
    { carrier := {g : G | MapsPlaceTo af g O O}
      one_mem' := fun w => by rw [ringAutAction_one_apply]
      mul_mem' := fun {a b} ha hb w => by rw [ringAutAction_mul_apply₂]; exact (hb w).trans (ha _)
      inv_mem' := fun {a} ha w => by
        have h := ha (af a⁻¹ w)
        rw [← ringAutAction_mul_apply₂, mul_inv_cancel, ringAutAction_one_apply] at h
        exact h.symm }
  obtain ⟨O', h1, h2⟩ := exists_valuationSubring_decomposition_image_iff hR O.1 S fun f => Iff.rfl
  have hcm : O'.comap (algebraMap M1 (AlgebraicClosure M1)) = V.1 := ValuationSubring.ext _ _ fun m => by
    show algebraMap M1 (AlgebraicClosure M1) m ∈ O' ↔ m ∈ V.1
    rw [← hV, ← ι.commutes m, ← h1]
    exact Iff.rfl
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  refine procyclic_of_cyclic_quotient_images hH fun W => ?_
  obtain ⟨ν, ζ, -, -, -, h4⟩ := CurveSurfaceGroup.stabiliser_cyclic_mod_open_subgroup hcm ht (W.toSubgroup.comap ρ) (W.isOpen.preimage hρc) one_pos (pow_one _)
  refine ⟨ρ ν, fun s hs => ?_⟩
  obtain ⟨δ, d1, rfl⟩ := (h2 s).2 (hO s hs)
  obtain ⟨i, hi, -⟩ := h4 δ d1
  refine ⟨i, ?_⟩
  simp only [zpow_natCast, ← map_pow, QuotientGroup.mk'_apply]
  exact (QuotientGroup.eq.2 (by simpa using hi)).symm

theorem place_stabiliser_procyclic_mod_kernel (hL : Lin k af) {U : Subgroup G} [hn : U.Normal] (hU : IsOpen (U : Set G))
    (hFx : ∀ z : KK, (∀ f ∈ U, af f z = z) ↔ ∃ m : M1, j m = z) (O : Place k KK) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hO : ∀ s ∈ H, MapsPlaceTo af s O O) : ∃ ν ∈ H, ∀ s ∈ H, ∃ c ∈ Cyc ν, af (s * c⁻¹) = 1 := by
  have hK : IsClosed (af.ker : Set G) := by
    have : (af.ker : Set G) = ⋂ z : KK, {f : G | af f z = z} := Set.ext fun f => by
      rw [Set.mem_iInter]; exact ⟨fun h z => by change af f z = z; rw [show af f = 1 from h]; rfl, fun h => RingEquiv.ext h⟩
    rw [this]
    refine isClosed_iInter fun z => ?_
    let S : Subgroup G := (MulAction.stabilizer (RingAut KK) z).comap af
    exact S.isClosed_of_isOpen (hL.2 z)
  have := PuncturedLineInertia.LineGaloisGroup.totallyDisconnected_quotient_of_isClosed af.ker hK
  let m := QuotientGroup.mk' af.ker
  have hm : Continuous m := QuotientGroup.continuous_mk
  have hs : Function.Surjective m := QuotientGroup.mk'_surjective _
  let a1 := QuotientGroup.kerLift af
  have hL1 : Lin k a1 := ⟨fun f c => by obtain ⟨f, rfl⟩ := hs f; exact hL.1 f c, fun z =>
    (QuotientGroup.isQuotientMap_mk af.ker).isOpen_preimage.1 (hL.2 z)⟩
  have hfa : ∀ d : G ⧸ af.ker, a1 d = 1 → d = 1 := fun d h => QuotientGroup.kerLift_injective af (h.trans (map_one _).symm)
  have hU1 : IsOpen (U.map m : Set (G ⧸ af.ker)) := QuotientGroup.isOpenMap_coe _ hU
  have : CompactSpace (U.map m) := isCompact_iff_compactSpace.1 ((U.map m).isClosed_of_isOpen hU1).isCompact
  have HF : FixedFieldActionHypotheses k (U.map m) (MonoidHom.id _) a1 (a1.comp (U.map m).subtype) j :=
    ⟨hL1.1, fun _ => rfl, fun u => ⟨u, rfl⟩, fun f => ⟨fun h => by rw [hfa f h]; exact one_mem _, by
      rintro ⟨u, hu, rfl⟩; rw [show u = 1 from hu]; exact map_one a1⟩, hn.map m hs,
      fun z => Iff.trans ⟨fun h f hf => h ⟨_, f, hf, rfl⟩, by rintro h ⟨_, f, hf, rfl⟩; exact h f hf⟩ (hFx z),
      fun z => (hL1.2 z).preimage continuous_subtype_val⟩
  have := (cm_M0_finrank HF hU1).2
  obtain ⟨_, _, _⟩ := cm_qr (cm_M0 HF)
  obtain ⟨_, ⟨ν, hν, rfl⟩, h⟩ := procyclic_of_fixes_place hL1 hfa (cm_fix HF) O (H := H.map m) (hH.isCompact.image hm).isClosed (by
    rintro _ ⟨s, hs, rfl⟩; exact hO s hs)
  refine ⟨ν, hν, fun s hs => ?_⟩
  obtain ⟨c, hc, e⟩ := (procyclic_map_of_continuous m hm ν).ge (h ⟨s, hs, rfl⟩)
  refine ⟨c, hc, ?_⟩
  change a1 (m _) = 1
  rw [map_mul, map_inv, e, mul_inv_cancel, map_one]

end
end AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
