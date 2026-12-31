import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition LayerProPTower)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {U : OpenSubgroup X.P} (s : LayerProPTower X U.toSubgroup)
def proPTowerAbsoluteValue (v : AbsoluteValue X.T.KK ℝ) : AbsoluteValue s.T.KK ℝ := v.comp (f := (s.ι : s.T.KK →+* X.T.KK)) s.ι.toRingHom.injective
theorem proPTowerAbsoluteValue_apply (v : AbsoluteValue X.T.KK ℝ) (a : s.T.KK) : proPTowerAbsoluteValue s v a = v (s.ι a) := rfl
theorem proPTowerAbsoluteValue_normalized {v : AbsoluteValue X.T.KK ℝ} (h : H.NormalizedValueCondition p v) : H.NormalizedValueCondition p (proPTowerAbsoluteValue s v) :=
  ⟨fun a b => by simpa only [proPTowerAbsoluteValue_apply, map_add] using h.1 (s.ι a) (s.ι b), fun c => by rw [proPTowerAbsoluteValue_apply, AlgHom.commutes, h.2]⟩
theorem xa_D : ∃ D' : Derivation (Qb p) s.T.KK s.T.KK, ∀ a, s.ι (D' a) = X.D (s.ι a) := by
  have h : ∀ a', ∃ b', s.ι b' = X.D (s.ι a') := fun a' => AlgHom.mem_fieldRange.1 (s.ok.2.2.2.1.ge ((tower_mem_fixedField_iff X.T _ _).2 fun d k => by
    rw [← H.derivation_action_comm₂]
    exact congrArg _ ((tower_mem_fixedField_iff X.T _ _).1 (s.ok.2.2.2.1.le ⟨a', rfl⟩) d k)))
  choose f hf using h
  have inj : Function.Injective s.ι := s.ι.toRingHom.injective
  exact ⟨Derivation.mk' { toFun := f, map_add' := fun a b => inj (by simp [hf]), map_smul' := fun c a => inj (by simp [hf]) } fun a b => inj (by simp [hf]), hf⟩
variable {s} {D' : Derivation (Qb p) s.T.KK s.T.KK} (hD : ∀ a, s.ι (D' a) = X.D (s.ι a))
include hD in
theorem exists_lift_proPTowerAbsoluteValue {O : Subgroup X.P} {O' : Subgroup s.Y.Q} (h : layersCorrespond s O O') {v : AbsoluteValue X.T.KK ℝ} {x : X.T.KK} (sm : IsSmoothWithCoordinate v X.D (fx (Qb p) X.T.af O) x) :
    ∃ x', s.ι x' = x ∧ IsSmoothWithCoordinate (proPTowerAbsoluteValue s v) D' (fx (Qb p) s.T.af O') x' := by
  classical
  obtain ⟨⟨m, l, r⟩, a2, a3, a4, a5⟩ := sm
  obtain ⟨x', m', rfl⟩ := h.rg m
  refine ⟨x', rfl, ⟨m', l, fun b hb => ?_⟩, fun A => ?_, fun a la ha => ?_, fun o => a4 (by rw [← hD, o, map_zero]), fun a ha => ?_⟩
  · have := r (s.ι b) (h.mf.1 hb)
    rwa [← map_pow, ← map_sub] at this
  · obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := a2 (A.image fun a : fx (Qb p) s.T.af O' => (⟨s.ι a.1, h.mf.1 a.2⟩ : fx (Qb p) X.T.af O))
    refine ⟨N.comap (s.ι : s.T.KK →+* X.T.KK), ϖ, fun a ha => h.mf.2 (n1 ha), fun a ha => n2 _ (Finset.mem_image_of_mem _ ha), show s.ι _ ∈ N from (s.ι.commutes ϖ).symm ▸ n3,
      fun a ha => ⟨fun a0 => (n4 _ ha).1 (by simpa using a0), fun la => ?_⟩⟩
    obtain ⟨b, hb⟩ := (n4 _ ha).2 la
    choose b' _ hb2 using fun i => h.rg (n1 (b i).2)
    refine ⟨fun i => ⟨b' i, show s.ι (b' i) ∈ N from (hb2 i).symm ▸ (b i).2⟩, ?_⟩
    show v (s.ι (a - ∑ i, x' ^ i.1 * b' i ^ p)) < 1
    simpa [hb2] using hb
  · obtain ⟨c, hc⟩ := a3 (s.ι a) la fun n => let ⟨b, hb, e⟩ := ha n; ⟨s.ι b, h.mf.1 hb, by rw [← map_pow, ← map_sub]; exact e⟩
    exact ⟨c, by rw [proPTowerAbsoluteValue_apply, map_sub, AlgHom.commutes]; exact hc⟩
  · have := a5 _ (h.mf.1 ha)
    exact ⟨h.mf.2 (by rw [hD]; exact this.1), by rw [proPTowerAbsoluteValue_apply, proPTowerAbsoluteValue_apply, proPTowerAbsoluteValue_apply, hD, hD]; exact this.2⟩
variable {N : Subgroup X.P} {N' : Subgroup s.Y.Q} (hN : layersCorrespond s N N')
include hN
theorem xa_in (nN : (N.subgroupOf U.toSubgroup).Normal) {v : AbsoluteValue X.T.KK ℝ} (on : SetSubgroupPairCondition (X.TowerInertiaSet v) N U.toSubgroup) (u' : s.Y.Q) : ∃ d ∈ A.P.DistinguishedElements s.T (proPTowerAbsoluteValue s v), d⁻¹ * u' ∈ N' := by
  obtain ⟨u, rfl⟩ := s.ok.2.1 u'
  obtain ⟨d, di, dn⟩ := on.2 u u.2
  have dU : d ∈ U.toSubgroup := by simpa using mul_mem (inv_mem (hN.1 dn)) u.2
  refine ⟨s.r ⟨d, dU⟩, fun a la => ?_, ?_⟩
  · rw [proPTowerAbsoluteValue_apply, map_sub, s.ok.2.2.2.2.1]
    exact di _ la
  · rw [← map_inv, ← map_mul]
    exact (hN.2 _).1 (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using nN.conj_mem (u * ⟨d, dU⟩⁻¹) (Subgroup.mem_subgroupOf.2 dn) ⟨d, dU⟩⁻¹)
theorem layer_condition_top_of_layer_condition (fk : EveryKillingClassIsNorm p N U.toSubgroup) : EveryKillingClassIsNorm p N' (⊤ : OpenSubgroup s.Y.Q).toSubgroup := by
  intro V' _ W' _ e' oV' oW' nW kl
  have hV := layersCorrespond_comap s V'
  have oV : IsOpen (((V'.comap s.r).map U.toSubgroup.subtype : Subgroup X.P) : Set X.P) := U.isOpen.isOpenMap_subtype_val _ (oV'.preimage s.ok.1)
  have fiW : (W'.comap hV.φ).FiniteIndex := ⟨by rw [Subgroup.index_comap_of_surjective _ hV.sur]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have nV : N ≤ (V'.comap s.r).map U.toSubgroup.subtype := fun n hn => (hV.2 ⟨n, hN.1 hn⟩).2 (kl.1 ((hN.2 ⟨n, hN.1 hn⟩).1 hn))
  obtain ⟨l, cl, kl', tr⟩ := fk _ hV.1 (W'.comap hV.φ) (e'.comp hV.φ) oV (oW'.preimage hV.con) (fun d m => nW (show (hV.φ d).1 ∈ N' from (hN.2 ⟨d.1, hV.1 d.2⟩).1 m))
    ⟨nV, kl.2.1.comp hV.con, fun d m => kl.2.2 _ ((hN.2 ⟨d.1, hV.1 d.2⟩).1 m)⟩
  have sW : Function.Surjective (hV.φ.subgroupComap W') := hV.φ.subgroupComap_surjective_of_surjective W' hV.sur
  have cW : Continuous (hV.φ.subgroupComap W') := (hV.con.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace ((V'.comap s.r).map U.toSubgroup.subtype : Subgroup X.P) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oV).isCompact
  have : CompactSpace (W'.comap hV.φ) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (oW'.preimage hV.con)).isCompact
  have q := (hV.φ.subgroupComap W').liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sW) ⟨l, fun d m => kl' d (hN.kn (hV.ker.1 (congrArg Subtype.val (show hV.φ.subgroupComap W' d = 1 from m))))⟩
  have cl' := (cW.isClosedMap.isQuotientMap cW sW).continuous_iff.2 (cl.congr fun u => (q u).symm)
  refine ⟨_, cl', fun d' m => ?_, MonoidHom.ext fun g' => ?_⟩
  · obtain ⟨d, rfl⟩ := sW d'
    exact (q d).trans (kl' d ((hN.2 ⟨d.1.1, hV.1 d.1.2⟩).2 m))
  · obtain ⟨g, rfl⟩ := hV.sur g'
    rw [← xa_tr hV.φ hV.con hV.sur W' oW' _ cl' g, show MonoidHom.comp _ (hV.φ.subgroupComap W') = l from MonoidHom.ext q, tr]
    rfl
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
