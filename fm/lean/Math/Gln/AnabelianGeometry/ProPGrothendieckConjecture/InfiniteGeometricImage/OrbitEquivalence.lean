import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.VirtuallySoluble
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.FrattiniOpen
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter

noncomputable section
namespace ProPGrothendieck.SO
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.OpenSubgroupCriterionFirstCase IntermediateField
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem eq_a (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (th : VirtuallySolubleAction.IrreducibleLayersOfNotSoluble) (ns : VirtuallySolubleAction.SolubleNormalSubgroupFinite) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hp : p ≠ 2) : MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
    (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j → (∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ IsVirtuallySolubleOnHomology p j O) → IrreducibleOnCofinalLayers p {c | ∃ e, π e ∈ Ge F ∧ ∀ y, j (c y) = e * j y * e⁻¹} := by
  rintro Ω Q E _ _ _ F _ A R₀ _ _ _ _ _ _ _ _ _ _ j π - - hj hi hπ - hk - g a b hs hpro i f ⟨O, o, s⟩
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
  have ag {T} (t : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T) (S : Subgroup E) (c : IsClosed (S : Set E)) (l : S ≤ R) : T p Q (S.map κ) :=
    have : CompactSpace S := isCompact_iff_compactSpace.1 c.isCompact
    rg S ▸ t p Q g a b _ hp pp hs le_rfl n2 S (κ.comp S.subtype) (ck.comp (continuous_subtype_val.prodMap continuous_id)) fun e => sm e (l e.2)
  have := Ge_normal₃ F
  unfold VirtuallySolubleAction.IrreducibleLayersOfNotSoluble VirtuallySolubleAction.ForAllNormalisersWithoutFiniteOrbit VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at th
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
theorem eq_b (ns : SolubleNormalSubgroupFinite) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hp : p ≠ 2) : MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
    IrreducibleOnCofinalLayers p {c | ∃ e, π e ∈ Ge F ∧ ∀ y, j (c y) = e * j y * e⁻¹} → (∀ x ≠ 1, ∀ U : OpenSubgroup E, ∃ e ∈ U, π e ∈ Ge F ∧ ∀ q : Q, e * j x * e⁻¹ ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure.map j) ∧ ∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ IsVirtuallySolubleOnHomology p j O := by
  rintro Ω Q E _ _ _ F _ A R₀ _ _ _ _ _ _ _ _ _ _ j π - - hj hi hπ - hk - g a b hs hpro gl
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  let Z₀ : Ac Y := { E := E, j := j, κ := κ, pr := 1, con := ⟨hj, hi, continuous_const⟩, inn := fun e q => ⟨hκ e q, rfl⟩ }
  obtain ⟨χ, cχ, hχ⟩ := MarkedSurfaceGroups.hi_z Z₀
  let Γ := (Ge F).comap π ⊓ χ.ker
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (((isClosed_Ge F).preimage hπ).inter (isClosed_singleton.preimage cχ)).isCompact
  let Z : Ac Y :=
    { E := Γ
      j := j.codRestrict Γ fun q => ⟨Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩), (hχ _ 1).1 ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l m _ _ => by rw [show Z₀.κ (j q) = _ from kappa_j_eq_conj Z₀ q]; simp [om])⟩
      κ := κ.comp Γ.subtype
      pr := 1
      con := ⟨hj.subtype_mk _, fun x y e => hi (congrArg Subtype.val e), continuous_const⟩
      inn := fun e q => ⟨Subtype.ext (hκ e q), rfl⟩ }
  have h2 e : Z.H2 e := by simpa [Ac.H2, Z] using (hχ e.1 1).2 e.2.2
  have gz : GeometricKernelIrreducibleLayers Z := i1_mono (by rintro _ ⟨_, ⟨⟨e, m, rfl⟩, n⟩, rfl⟩; exact ⟨⟨e, m, (hχ e 1).1 n⟩, rfl, rfl⟩) (g0_holds p Y (κ '' (Ge F).comap π) (by rintro _ ⟨e, -, rfl⟩; exact (continuous_action_of_conj_embedding hj hi hκ).comp (.prodMk_right e))
    (i1_mono (by exact fun c ⟨e, e1, e2⟩ => ⟨_, ⟨e, e1, rfl⟩, funext fun q => hi ((hκ e q).trans (e2 q).symm)⟩) gl))
  refine ⟨fun x n U => ?_, exists_cr_not_vs ns Z rfl h2 gz Γ.subtype⟩
  obtain ⟨e, m, -, u⟩ := exists_not_mem_closure_zpowers_conj universalFrameExists_holds irreducibleLayersFiniteIndex_holds (nf_of powerOrbitsOfUnboundedRank_holds) Z h2 gz x n (U.comap Γ.subtype continuous_subtype_val)
  refine ⟨e.1, m, e.2.1, fun q w => u q ?_⟩
  obtain ⟨y, k, l⟩ := w
  rw [show Z.κ e x = y from hi ((hκ _ _).trans l.symm)]
  exact k
theorem eq_of (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (th : VirtuallySolubleAction.IrreducibleLayersOfNotSoluble) (ns : VirtuallySolubleAction.SolubleNormalSubgroupFinite) : IrreducibleLayersAnyField := by
  rintro p _ K _ o Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u _ rfl
  refine ⟨fun i f v => ?_, eq_b ns p K o Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u⟩
  have gl := eq_a fn th ns p K o Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b s u i f v
  obtain ⟨V, o, ph⟩ := exists_isOpen_frattini s
  obtain ⟨O, le, cr, ir⟩ := exists_irreducible_layer_le gl V o
  exact ⟨gl, O, cr, fun f c => le.trans (ph f c), ir⟩
end ProPGrothendieck.SO
