import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.FrattiniQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.OpenSubgroupCriterionFirstCase IntermediateField
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime]
theorem isVirtuallySolubleOnHomology_of_finiteIndex {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] {j : Q →* E} (hi : Function.Injective j) {κ : E →* MulAut Q} (h : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    {R : Subgroup E} (r : R.index ≠ 0) {O : Subgroup Q} (o : IsOpenCharacteristicSubgroup O) (v : IsVirtuallySolubleOn (R.map κ) {l : Q → ℂ_[p] | IsZeroExtendedHom O l}) : IsVirtuallySolubleOnHomology p j O := by
  obtain ⟨P, -, d, i, v⟩ := v
  refine ⟨P.comap κ, d, ?_, fun e m l c y z b => ?_⟩
  · rw [← Subgroup.relIndex_comap] at i
    rw [← Subgroup.relIndex_top_right] at r ⊢
    exact Subgroup.relIndex_ne_zero_trans i r
  obtain ⟨f, a, u⟩ := exists_extension_of_additive_on_open o.1 (fun x => zC p (l x).toAdd) (continuous_zC.comp (continuous_toAdd.comp c)) (by simp)
  have := congrFun (v _ ⟨_, map_derivedSeries_le_derivedSeries (κ.subgroupComap P) d ⟨e, m, rfl⟩, rfl⟩ f a) y
  change f (κ e y) = _ at this
  rw [hi ((h _ _).trans b.symm), u, u, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, HyperbolicCurves.norm_padicInt_cast_padicComplex, norm_eq_zero, sub_eq_zero] at this
  exact Multiplicative.toAdd.injective this
theorem mv_of (fn : FiniteOrbitOfAllLayers) (th : IrreducibleLayersOfNotSoluble) (ns : SolubleNormalSubgroupFinite) (h : IrreducibleLayersCriterion) (cf : CurvesHaveNoFiniteOrbit) : SubPadicCurveCriterion := by
  intro p _ K _ hp hK Ω Q E _ _ _ F _ A R₀ _ _ _ _ _ _ _ _ _ _ j π a1 a2 hj hi hπ ho hk hu g a b hs hpro hc i
  refine ⟨cf p K hp hK Ω Q E F A R₀ j π a1 a2 hj hi hπ ho hk hu g a b hs hpro hc i, fun ⟨f, O, o, s⟩ => ((h p K hp hK Ω Q E F A R₀ j π a1 a2 hj hi hπ ho hk hu g a b hs hpro hc).1 ?_).1⟩
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have jn : j.range.Normal := hk ▸ inferInstance
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi jn
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  let Z : Ac Y := { E := E, j := j, κ := κ, pr := 1, con := ⟨hj, hi, continuous_const⟩, inn := fun e q => ⟨hκ e q, rfl⟩ }
  have kj q : κ (j q) = MulAut.conj q := kappa_j_eq_conj Z q
  have ck := continuous_action_of_conj_embedding hj hi hκ
  have c1 e : Continuous (κ e) := ck.comp (.prodMk_right e)
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q := fun U o _ => hpro ⟨U, o⟩
  have n2 : ∀ k ∈ (MulAut.conj (G := Q)).range, Continuous k ∧ ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ a) (k ∘ b) l m = om p a b l m := by
    rintro _ ⟨q, rfl⟩
    exact ⟨kj q ▸ c1 _, fun l m _ _ => by simp [om]⟩
  have cP : ∀ k ∈ κ.range, Continuous k := by rintro _ ⟨e, rfl⟩; exact c1 e
  have nd x (n : HoldsForPowersOnAllLayers p κ.range x) : False := by
    obtain ⟨N, hN⟩ := fn p Q g a b _ hp pp hs le_rfl n2 κ.range (by rintro _ ⟨q, rfl⟩; exact ⟨_, kj q⟩) cP x n
    obtain ⟨W, hW, eW⟩ := (hj.isClosedEmbedding hi).isInducing.isOpen_iff.1 N.isOpen
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by
      have : (1 : Q) ∈ j ⁻¹' W := eW ▸ N.one_mem
      simpa using this)
    obtain ⟨e, m, u⟩ := f x n.1 V.toOpenSubgroup
    obtain ⟨q, w⟩ := hN _ ⟨e, rfl⟩ fun y => eW.le (hV (show _ ∈ V.toSubgroup by
      simpa [hκ, mul_assoc] using V.toSubgroup.mul_mem m (V.isNormal'.conj_mem' _ (V.toSubgroup.inv_mem m) (j y))))
    exact u q ⟨_, w, hκ e x⟩
  obtain ⟨U, hU⟩ := exists_open_trivial_on_frattini_mod_inner Z
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  have vn := V.isNormal'
  obtain ⟨R, hR⟩ : ∃ R : Subgroup E, R = j.range ⊔ V.toSubgroup := ⟨_, rfl⟩
  have rn : R.Normal := hR ▸ inferInstance
  have ro : IsOpen (R : Set E) := hR ▸ Subgroup.isOpen_mono le_sup_right V.toOpenSubgroup.isOpen
  have ri : R.index ≠ 0 := have := R.quotient_finite_of_isOpen ro; Subgroup.index_ne_zero_of_finite
  have jR : j.range ≤ R := hR ▸ le_sup_left
  have sm e (m : e ∈ R) : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (κ e) := by
    rw [hR, ← SetLike.mem_coe, Subgroup.mul_normal] at m
    obtain ⟨_, ⟨q, rfl⟩, u, w, rfl⟩ := m
    exact hU q u (hV w)
  have rg (S : Subgroup E) : (κ.comp S.subtype).range = S.map κ := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have n1 (S : Subgroup E) (l : j.range ≤ S) : MulAut.conj.range ≤ S.map κ := by rintro _ ⟨q, rfl⟩; exact ⟨_, l ⟨q, rfl⟩, kj q⟩
  have nm (S : Subgroup E) [S.Normal] : κ.range ≤ Subgroup.normalizer (S.map κ : Set _) := by
    rw [MonoidHom.range_eq_map, ← S.normalizer_eq_top]; exact Subgroup.le_normalizer_map κ
  have ag {T} (t : ForAllFrattiniTrivialCompactGroups T) (S : Subgroup E) (c : IsClosed (S : Set E)) (l : S ≤ R) : T p Q (S.map κ) :=
    have : CompactSpace S := isCompact_iff_compactSpace.1 c.isCompact
    rg S ▸ t p Q g a b _ hp pp hs le_rfl n2 S (κ.comp S.subtype) (ck.comp (continuous_subtype_val.prodMap continuous_id)) fun e => sm e (l e.2)
  have := Ge_normal₃ F
  unfold IrreducibleLayersOfNotSoluble ForAllNormalisersWithoutFiniteOrbit ForAllGroupsAndCharacteristicLayers at th
  have rc := R.isClosed_of_isOpen ro
  have jK : j.range ≤ R ⊓ (Ge F).comap π := le_inf jR (hk ▸ Subgroup.ker_le_comap _ _)
  by_cases v : ∀ O, IsOpenCharacteristicSubgroup O → IsVirtuallySolubleOn ((R ⊓ (Ge F).comap π).map κ) {l : Q → ℂ_[p] | IsZeroExtendedHom O l}
  · have := ag ns R rc le_rfl _ (Subgroup.map_mono inf_le_left) (n1 _ jK) ((R.map_le_range κ).trans (nm _))
      (ag th R rc le_rfl O (n1 _ jR) o _ (R.map_le_range κ) cP (nm _) nd fun w => s (isVirtuallySolubleOnHomology_of_finiteIndex hi hκ ri o w)) v
    rw [← Subgroup.relIndex_comap] at this
    refine absurd i (Subgroup.relIndex_ne_zero_trans (K := R ⊓ (Ge F).comap π) (fun z => this (Subgroup.relIndex_eq_zero_of_le_left ?_ z))
      (by rw [Subgroup.inf_relIndex_right]; exact fun z => ri (Subgroup.index_eq_zero_of_relIndex_eq_zero z)))
    rintro e ⟨q, w⟩
    rw [← mul_inv_cancel_left (j q) e]
    refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    have := hκ ((j q)⁻¹ * e) y
    rw [map_mul, map_inv, kj, w, inv_mul_cancel, MulAut.one_apply] at this
    exact eq_mul_inv_iff_mul_eq.1 this
  · push Not at v
    obtain ⟨O, o, v⟩ := v
    refine i1_mono ?_ (ag th _ (rc.inter ((isClosed_Ge F).preimage hπ)) inf_le_left O (n1 _ jK) o _ (Subgroup.map_le_range κ _) cP (nm _) nd v)
    rintro _ ⟨_, ⟨e, m, rfl⟩, rfl⟩
    exact ⟨e, m.2, hκ e⟩
end ProPGrothendieck.VirtuallySolubleAction
