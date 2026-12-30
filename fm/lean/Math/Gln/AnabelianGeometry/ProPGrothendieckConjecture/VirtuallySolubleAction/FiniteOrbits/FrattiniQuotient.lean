import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrbits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.DualBasis

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.OpenSubgroupCriterionFirstCase IntermediateField
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime]
theorem exists_integral_dual_basis_layer (Y : ClosedProPSurfaceGroup p) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) : ∃ (d : ℕ) (y : Fin d → Y.Q) (l : Fin d → Y.Q → ℂ_[p]), HyperbolicCurves.P2c O y l ∧
    ∀ i, ∃ m : O →* Multiplicative ℤ_[p], Continuous m ∧ ∀ u : O, l i u = zC p (m u).toAdd := by
  classical
  obtain ⟨n, x, hx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain ⟨-, -, -, a3⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 n x hx
  obtain ⟨-, z, e, s⟩ := hx
  choose l cl h1 h2 using fun i : Fin n ⊕ Fin n => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, (l i (z k)).toAdd = if i = k then 1 else 0 := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  choose t zt ht using fun i => exists_continuousTwistedCocycle_extension (ζ := 1) (c := fun u => zC p (l i u).toAdd) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (continuous_zC.comp (continuous_toAdd.comp (cl i))) (by simp)
  have σ := (Fintype.equivFin (Fin n ⊕ Fin n)).symm
  refine ⟨_, x ∘ σ, t ∘ σ, ⟨fun i => ⟨show x _ ∈ O from e _ ▸ (z _).2, zt _, fun u hu => ?_, fun j => ?_⟩, fun u hu => ?_⟩, fun i => ⟨_, cl (σ i), ht _⟩⟩
  · rw [Function.comp, ht _ ⟨u, hu⟩, HyperbolicCurves.norm_padicInt_cast_padicComplex]; exact PadicInt.norm_le_one _
  · simp [e, ht, hl, Matrix.one_apply, apply_ite]
  · obtain ⟨n, e⟩ := a3 u hu
    exact ⟨n ∘ σ, fun m z => (e m z).trans (σ.sum_comp fun i => zC p (n i) * m (x i)).symm⟩
theorem hom_comp_eq_self_of_fixes_padicHoms (Y : ClosedProPSurfaceGroup p) {O : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) {k : MulAut Y.Q} (a : Continuous k) (a' : Continuous (k⁻¹ : MulAut Y.Q))
    (h : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y z : O, z.1 = k y → l z = l y) {f : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom O f) : f ∘ k = f := funext fun u => by
  obtain ⟨d, y, l, H, e⟩ := exists_integral_dual_basis_layer Y c.1
  by_cases m : u ∈ O
  · have z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 f := ⟨continuousOn_const, o.1.continuousOn, rfl, fun a m b n => by simpa using o.2.2 a m b n⟩
    rw [Function.comp, HyperbolicCurves.p2_rep H z _ (c.2 k a u m), HyperbolicCurves.p2_rep H z _ m]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨g, g1, g2⟩ := e i
    rw [g2 ⟨_, c.2 k a u m⟩, g2 ⟨_, m⟩, h g g1 ⟨_, m⟩ _ rfl]
  · rw [Function.comp, o.2.1 u m, o.2.1 _ fun n => m (by simpa using c.2 _ a' _ n)]
theorem sv_range_of_vs (Y : ClosedProPSurfaceGroup p) {E R : Type} [Group E] [Group R] {j : Y.Q →* E} (ι : R →* E) (κ : R →* MulAut Y.Q) (c : ∀ e, Continuous (κ e)) (h : ∀ e q, j (κ e q) = ι e * j q * (ι e)⁻¹)
    {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) (v : IsVirtuallySolubleOnHomology p j O) : IsVirtuallySolubleOn κ.range {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l} := by
  obtain ⟨P, d, i, v⟩ := v
  refine ⟨(P.comap ι).map κ, Subgroup.map_le_range _ _, d, fun z => ?_, ?_⟩
  · rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap] at z
    have := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) z
    rw [Subgroup.relIndex_top_right, Subgroup.index_comap] at this
    exact i (Subgroup.index_eq_zero_of_relIndex_eq_zero this)
  · rintro _ ⟨k, m, rfl⟩ f w
    obtain ⟨e, n, rfl⟩ := derivedSeries_le_map_derivedSeries (κ.subgroupMap_surjective _) d m
    refine hom_comp_eq_self_of_fixes_padicHoms Y o (c e) (map_inv κ e.1 ▸ c _) (fun l a y z b => v _ (map_derivedSeries_le_derivedSeries (ι.subgroupComap P) d ⟨e, n, rfl⟩) l a y z ?_) w
    rw [b]; exact h _ _
theorem exists_open_trivial_on_frattini_mod_inner {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) : ∃ U : OpenSubgroup Z.E, ∀ q, ∀ u ∈ U, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ (Z.j q * u)) := by
  obtain ⟨d, y, l, H, -⟩ := exists_integral_dual_basis_layer Y (O := ⊤) isOpen_univ
  obtain ⟨N, hN⟩ := HyperbolicCurves.exists_openSubgroup_trivialOnFrattini H isOpen_univ fun _ _ _ => Iff.rfl
  obtain ⟨cj, ij, -⟩ := Z.con
  have i1 := fun e q => (Z.inn e q).1
  have c1 e : Continuous (Z.κ e) := (continuous_action_of_conj_embedding cj ij i1).comp (.prodMk_right e)
  obtain ⟨W, hW, eW⟩ := (cj.isClosedEmbedding ij).isInducing.isOpen_iff.1 N.isOpen
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by
    have : (1 : Y.Q) ∈ Z.j ⁻¹' W := eW ▸ N.one_mem
    simpa using this)
  refine ⟨V.toOpenSubgroup, fun q u m => ⟨c1 _, fun _ => Iff.rfl, fun x _ => ?_⟩⟩
  obtain ⟨v, -, k⟩ := (hN _ (c1 u) fun x => eW.le (hV (show _ ∈ V.toSubgroup by
    simpa [i1, mul_assoc] using V.toSubgroup.mul_mem (V.isNormal'.conj_mem' _ m (Z.j x)) (V.toSubgroup.inv_mem m)))).2.2 x trivial
  refine ⟨v, trivial, fun f z => ?_⟩
  have a := (z.2.2.2 (q * Z.κ u x * q⁻¹) trivial q trivial).2
  have b := (z.2.2.2 q trivial (Z.κ u x) trivial).2
  rw [inv_mul_cancel_right, b, k f z] at a
  rw [map_mul, kappa_j_eq_conj, MulAut.mul_apply, MulAut.conj_apply]
  simp only [Pi.one_apply] at a
  linear_combination -a
theorem exists_cr_not_vs (ns : SolubleNormalSubgroupFinite) {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (pr : Z.pr = 1) (hc : ∀ e, Z.H2 e) (gz : GeometricKernelIrreducibleLayers Z) {E : Type} [Group E] (ι : Z.E →* E) : ∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ IsVirtuallySolubleOnHomology p (ι.comp Z.j) O := by
  by_contra! v
  obtain ⟨U, hU⟩ := exists_open_trivial_on_frattini_mod_inner Z
  obtain ⟨X, φ, hφ, R, π, G, oR, -, a, -, b, c, g0, -, -, -, g4⟩ := exists_open_map_to_frame universalFrameExists_holds irreducibleLayersFiniteIndex_holds Z hc gz U
  have : CompactSpace R := isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen oR).isCompact
  have ck := continuous_action_of_conj_embedding Z.con.1 Z.con.2.1 fun e q => (Z.inn e q).1
  have c1 e : Continuous (Z.κ e) := ck.comp (.prodMk_right e)
  have n1 : MulAut.conj.range ≤ (Z.κ.comp R.subtype).range := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨e, -, k⟩ := c q
    exact ⟨e, (congrArg Z.κ k).trans (kappa_j_eq_conj Z q)⟩
  have n2 : ∀ k ∈ (Z.κ.comp R.subtype).range, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨e, rfl⟩
    exact ⟨c1 e, fun l l' u v => ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (hc e) l l' u v).trans (by simp [pr])⟩
  have gl : IrreducibleOnCofinalLayers p (cs (Z.κ.comp R.subtype).range) := i1_mono (by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨e, rfl, -⟩ := g0 x m
    exact ⟨_, ⟨e, rfl⟩, congrArg _ (b e).2.1.symm⟩) g4
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  refine inner_group_not_irreducible_on_layer foxVectorStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf n1 n2 (irreducibleLayersFiniteIndex_holds p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf n1 n2 _ n1 le_rfl ?_ gl)
  refine ns p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf n1 n2 R (Z.κ.comp R.subtype) (ck.comp (continuous_subtype_val.prodMap continuous_id)) (fun e => ?_) _ le_rfl n1 Subgroup.le_normalizer gl fun O o =>
    sv_range_of_vs Y (ι.comp R.subtype) _ (fun e => c1 e) (fun e q => by simp [(Z.inn _ _).1]) o (v O o)
  obtain ⟨q, u, m, k⟩ := a e e.2
  exact (congrArg Z.κ k).symm ▸ hU q u m
theorem curvesHaveNoFiniteOrbit_of_solubleNormalSubgroupFinite (ns : SolubleNormalSubgroupFinite) (h : IrreducibleLayersCriterion) : CurvesHaveNoFiniteOrbit := by
  intro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 hj hi hπ ho hk hu g a b hs hpro hc i c
  have gl := (h p K hp hK Ω Q E F A R j π a1 a2 hj hi hπ ho hk hu g a b hs hpro hc).2 ⟨c, i⟩
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  let Γ := (Ge F).comap π
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 ((isClosed_Ge F).preimage hπ).isCompact
  let Z : Ac Y :=
    { E := Γ
      j := j.codRestrict Γ fun q => Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩)
      κ := κ.comp Γ.subtype
      pr := 1
      con := ⟨hj.subtype_mk _, fun x y e => hi (congrArg Subtype.val e), continuous_const⟩
      inn := fun e q => ⟨Subtype.ext (hκ e q), rfl⟩ }
  have h2 e : Z.H2 e := (h2_action_iff_forall_om_comp_eq_mul a b (κ e.1) _).2 fun l m u v => by
    rw [hc e.1 _ (hκ e.1) l m u v, CurvesBelowTowersStatements.chi_eq p (algebraicClosure K Ω).val.toRingHom 1 (π e.1).toRingEquiv
      fun z => ((_root_.mem_fixingSubgroup_iff _).1 e.2 z (mem_algebraicClosure_iff.1 z.2)).symm, map_one]
    exact congrArg (fun x : ℤ_[p]ˣ => x.1 * _) (map_one AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar).symm
  have gz : GeometricKernelIrreducibleLayers Z := i1_mono (by exact fun c ⟨e, e1, e2⟩ => ⟨⟨e, e1⟩, rfl, funext fun q => hi ((hκ e q).trans (e2 q).symm)⟩) gl
  refine ⟨fun x n U => ?_, exists_cr_not_vs ns Z rfl h2 gz Γ.subtype⟩
  obtain ⟨e, m, -, u⟩ := exists_not_mem_closure_zpowers_conj universalFrameExists_holds irreducibleLayersFiniteIndex_holds (nf_of powerOrbitsOfUnboundedRank_holds) Z h2 gz x n (U.comap Γ.subtype continuous_subtype_val)
  refine ⟨e.1, m, fun q w => u q ?_⟩
  obtain ⟨y, k, l⟩ := w
  rw [show Z.κ e x = y from hi ((hκ _ _).trans l.symm)]
  exact k
end ProPGrothendieck.VirtuallySolubleAction
