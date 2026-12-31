import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrbits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.NormalSubgroupScalar
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.SurjectiveRationalPart

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix MvPowerSeries Filter Topology ProPGrothendieck.IR ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.VirtuallySolubleAction.DualVector₂ (dr_acts_trivially_of_finite_index mem_subalgebra_of_pow_mem_near_one scalar_of_normal_abelian_mod_scalars dualVectorStatement_holds)
open ProPGrothendieck.PowerSeriesLayers (HasFiniteOrderOnHomology IsClosedOuterAutomorphismGroup LayerMatrixData ge LayerCoefficientField sp)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G K : Subgroup (MulAut Y.Q)} {O : Subgroup Y.Q}
theorem inf_triangular_le_inner_of_finite_order (le : PowerSeriesLayers.LayerMatrixDataExists) (i : PowerSeriesLayers.In Y.Q ≤ G) (h1 : ∀ O, IsOpenCharacteristicSubgroup O → PowerSeriesLayers.HomologyTrivialActsByScalars p G O) (h2 : ∀ O, IsOpenCharacteristicSubgroup O → ∀ k ∈ G, HasFiniteOrderOnHomology p O k) : G ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p ⊤ ≤ PowerSeriesLayers.In Y.Q := by
  intro c mc
  have cc := (mem_homologyTrivialAutomorphisms_iff.1 mc.2).1
  obtain ⟨L, l0, hL, bot⟩ := exists_chain_of_layers (characteristicOpen_top (Y := Y))
  have cj (q : Y.Q) : Continuous (MulAut.conj q) := show Continuous fun y => q * y * q⁻¹ by fun_prop
  have st (n : ℕ) : ∃ u, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom (L n) l → l ∘ ⇑(c * MulAut.conj u : MulAut Y.Q) = l := by
    induction n with
    | zero => exact ⟨1, by simpa only [map_one, mul_one, l0] using (mem_homologyTrivialAutomorphisms_iff.1 mc.2).2⟩
    | succ n ih =>
      obtain ⟨u, f⟩ := ih
      obtain ⟨K⟩ := le p Y _ (hL n).1
      have m : c * MulAut.conj u ∈ G ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p (L n) := ⟨mul_mem mc.1 (i ⟨u, rfl⟩), mem_homologyTrivialAutomorphisms_iff.2 ⟨cc.comp (cj u), f⟩⟩
      obtain ⟨s, s1, hs⟩ := (PowerSeriesLayers.layerMatrixScalarCriterion_holds p Y _ K (hL n).1 ⟨_, m.2⟩).2.2 (h1 _ (hL n).1 _ m)
      obtain ⟨v, -, k⟩ := sc_st (hL n).1 K.uv (c := c * MulAut.conj u) (cc.comp (cj u)) s1 hs (hL n).2.1 (hL _).1 (hL n).2.2 (h2 _ (hL _).1 _ m.1)
      exact ⟨u * v⁻¹, fun l o => funext fun y => by simpa [mul_assoc] using k l o (v⁻¹ * y * v)⟩
  have cl (n : ℕ) : IsClosed {u : Y.Q | ∀ q, c (u * q * u⁻¹) * q⁻¹ ∈ L n} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun q => ((L n).isClosed_of_isOpen (hL n).1.1).preimage ((cc.comp (by fun_prop)).mul continuous_const)
  refine (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {u : Y.Q | ∀ q, c (u * q * u⁻¹) * q⁻¹ ∈ L n})
    (fun n u m q => (hL n).2.1 (m q)) (fun n => (st n).imp fun u f q => ?_) (cl 0).isCompact cl).elim fun u hu => ?_
  swap
  · refine ⟨u⁻¹, MulEquiv.ext fun q => ?_⟩
    have := bot.le (Subgroup.mem_iInf.2 fun n => Set.mem_iInter.1 hu n (u⁻¹ * q * u))
    rw [Subgroup.mem_bot, mul_inv_eq_one] at this
    simpa [mul_assoc] using this.symm
  · have : (L n).Normal := ⟨fun y m q => (hL n).1.2 _ (cj q) y m⟩
    refine i2_mem Y (hL n).1.1 _ fun l cl y => ?_
    obtain ⟨t, ht, e⟩ := exists_extension_of_additive_on_open (hL n).1.1 (fun u => zC p (l u).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_toAdd.comp cl)) (by simp)
    refine ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Function.Injective (zC p)) ((e _).symm.trans (.trans ?_ (e y)))
    have e1 := congrFun (f _ (z1_ho ht (cj q) fun y => ⟨fun m => by simpa [mul_assoc] using this.conj_mem _ m q⁻¹, fun m => this.conj_mem _ m q⟩)) ((c * MulAut.conj u)⁻¹ (q⁻¹ * y * q))
    have e2 := congrFun (f _ ht) (MulAut.conj q ((c * MulAut.conj u)⁻¹ (q⁻¹ * y * q)))
    generalize hd : c * MulAut.conj u = d at e1 e2
    rw [show c (u * q * u⁻¹) = d q from DFunLike.congr_fun hd q]
    simpa [mul_assoc] using e2.trans e1.symm
theorem span_layer_image_eq_top_of_irreducible (g : IsClosedOuterAutomorphismGroup G) (c : IsOpenCharacteristicSubgroup O) (L : LayerMatrixData p O) (i : ActsIrreduciblyOnLayer p (cs G) O) : sp (L.im G) = ⊤ := by
  obtain ⟨k, t, k1, k2, n⟩ := (layer_property_of_as (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds) _ (le_inf (inner_le_and_le_continuousMulAut g).1 inner_le_homologyTrivialAutomorphisms_top) inf_le_right O _ _ _ c L.uv).1 (ir_inf_tg_top c (inner_le_and_le_continuousMulAut g).2 i)
  choose k k3 e using fun i => exists_homologyTrivial_eq_restrict c L.uv (inf_le_left.trans (inner_le_and_le_continuousMulAut g).2) (k1 i)
  have := (span_top_iff_trace_gram_det_ne_zero (S := toLinAlgEquiv'.toLinearMap '' (Units.val '' (L.im G : Set (GL (Fin (2 * L.h - 2)) (LayerCoefficientField p L.h))))) (Module.finrank_fin_fun _)).2
    ⟨fun i => toLin' (L.ρ (k i)⁻¹).1, fun i => ⟨_, ⟨_, ⟨(k i)⁻¹, inv_mem (s := G) (k3 i).1, rfl⟩, rfl⟩, rfl⟩, fun z => n (gi (by
      rw [map_zero, ← z, RingHom.map_det]
      refine congrArg det (Matrix.ext fun i l => ?_)
      obtain ⟨J, δ, w⟩ := k2 i l
      rw [e, e] at w
      rw [of_apply, Module.End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev]
      exact (tr c L (k i * k l) w).symm))⟩
  rw [← Submodule.map_span] at this
  exact Submodule.map_injective_of_injective toLinAlgEquiv'.injective (this.trans ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 toLinAlgEquiv'.surjective)).symm)
theorem exists_derived_trivial_at_generic_point (li : ∀ k ∈ K, ∀ y, Tendsto (fun n : ℕ => (k ^ p ^ n) y) atTop (𝓝 y)) (sv : ∀ O, IsOpenCharacteristicSubgroup O → IsVirtuallySolubleOn K {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l}) (c : IsOpenCharacteristicSubgroup O) (L : LayerMatrixData p O) :
    ∃ d, ∀ k : PowerSeriesLayers.HomologyTrivialAutomorphisms p O, k.1 ∈ dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) d → (L.ρ k⁻¹).1 = 1 := by
  classical
  obtain ⟨d, hd⟩ := dr_acts_trivially_of_finite_index (Fintype.card (Fin L.h ⊕ Fin L.h))
  refine ⟨d, fun k mk => matrix_eq_of_mulVec_pc_eq c L.uv L.Φ (.refl _) fun z m => (act c L k m).trans ?_⟩
  let o : Fin L.h ⊕ Fin L.h := .inl ⟨0, zero_lt_two.trans_le L.uv.2.1.1⟩
  have D : ∀ z ∈ ContinuousTwistedCocycles L.χ, ∀ a b, z (L.x a * L.x b * (L.x a)⁻¹ * (L.x b)⁻¹) = X a * z (L.x b) - X b * z (L.x a) := fun z m a b => by simp only [(cocycle_commutator₂ m _ _).2, L.uv.2.2.2, add_sub_cancel_left]
  rw [one_mulVec]
  refine mulVec_eq_of_minors_eq L o fun b => ?_
  have : z (rt c k (L.x o * L.x b * (L.x o)⁻¹ * (L.x b)⁻¹)) = z (L.x o * L.x b * (L.x o)⁻¹ * (L.x b)⁻¹) := sub_eq_zero.1 (eq_zero_of_finiteOrderPoint_vanishing fun e ⟨ce, n, t⟩ => by
    obtain ⟨U, l, cu, hU⟩ := exists_characteristicOpen_ker_levelCharacters L.uv c n
    obtain ⟨ε, e1, e2⟩ : ∃ ε : (O → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p], (∀ w (y : O), y.1 ∈ U → ε w y = w y) ∧ ∀ w, ∀ y ∉ U, ε w y = 0 :=
      ⟨.pi fun y => if h : y ∈ U then .proj ⟨y, l h⟩ else 0, fun w y h => by simp [h], fun w y h => by simp [h]⟩
    have ho : ∀ φ ∈ (ContinuousTwistedCocycles (e.toMonoidHom.comp L.χ)).map ε, IsZeroExtendedHom U φ := by
      rintro _ ⟨w, a, rfl⟩
      obtain ⟨f, f1, f2⟩ := exists_extension_of_continuous_additive₂ cu.1 (f := fun y => w (Subgroup.inclusion l y)) ((mem_Zc_iff_continuous_cocycle.1 a).1.comp (continuous_inclusion l)) fun y z => by
        rw [map_mul, (mem_Zc_iff_continuous_cocycle.1 a).2, (hU _).1 y.2 _ (xn_ev L.uv ⟨ce, t⟩), one_mul]
      rwa [show ε w = f from funext fun y => if h : y ∈ U then (e1 w ⟨y, l h⟩ h).trans (f2 ⟨y, h⟩).symm else (e2 w y h).trans (f1.2.1 y h).symm]
    choose α a1 _ using (PowerSeriesLayers.CharacteristicOpenLayers.fx c L.uv).1
    have j : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] L.x ∘ₗ (ContinuousTwistedCocycles (e.toMonoidHom.comp L.χ)).subtype) := fun u v w => Subtype.ext (funext fun y => by
      have : ∀ i, u.1 (L.x i) = v.1 (L.x i) := congrFun w
      simp only [a1 y _ e ce _ u.2, a1 y _ e ce _ v.2, this])
    have := Module.Finite.of_injective _ j
    obtain ⟨K', -, s, ix, hK⟩ := sv U cu
    have w := (hU _).2 fun φ _ => (cocycle_commutator₂ (zero_mem (ContinuousTwistedCocycles φ)) (L.x o) (L.x b)).1
    have := congrFun (hd p _ (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) K' ((ContinuousTwistedCocycles (e.toMonoidHom.comp L.χ)).map ε) s
      ((Submodule.finrank_map_le _ _).trans ((LinearMap.finrank_le_finrank_of_injective j).trans_eq (Module.finrank_fintype_fun_eq_card _))) (fun k m => li k m.1)
      (fun φ a => ⟨(ho φ a).1, fun u v => by
        obtain ⟨w, a, rfl⟩ := a
        refine ⟨_, comp_rt_mem_zc c L.uv ⟨u, v.2⟩ a, funext fun y => ?_⟩
        by_cases h : y ∈ U
        · exact (e1 _ ⟨y, l h⟩ h).trans (e1 w (rt c ⟨u, v.2⟩ ⟨y, l h⟩) (cu.2 u (mem_homologyTrivialAutomorphisms_iff.1 v.2).1 y h)).symm
        · exact (e2 _ y h).trans (e2 w _ (mt (continuousMulAut_apply_mem_iff cu ⟨u, (mem_homologyTrivialAutomorphisms_iff.1 v.2).1⟩ y).1 h)).symm⟩)
      (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) ix) (fun k m φ a => hK k m φ (ho φ a)) k mk _ ⟨_, comp_mem_cocycles_eval L ce m, rfl⟩) (L.x o * L.x b * (L.x o)⁻¹ * (L.x b)⁻¹ : O)
    rw [map_sub, sub_eq_zero]
    exact (e1 _ (rt c k _) (cu.2 k (mem_homologyTrivialAutomorphisms_iff.1 k.2).1 _ w)).symm.trans (this.trans (e1 _ _ w)))
  rw [D z m, show z (rt c k _) = _ from D _ (comp_rt_mem_zc c L.uv k (ev := .id _) m) o b] at this
  simpa only [map_mul, map_sub, Function.comp_apply] using congrArg (ge p _) this
theorem sg_of_irreducible_layer (le : PowerSeriesLayers.LayerMatrixDataExists) (g : IsClosedOuterAutomorphismGroup G) (nm : ∀ a ∈ G, ∀ k ∈ K, a * k * a⁻¹ ∈ K) (li : ∀ k ∈ K, ∀ y, Tendsto (fun n : ℕ => (k ^ p ^ n) y) atTop (𝓝 y)) (sv : ∀ O, IsOpenCharacteristicSubgroup O → IsVirtuallySolubleOn K {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l})
    (c : IsOpenCharacteristicSubgroup O) (i : ActsIrreduciblyOnLayer p (cs G) O) : PowerSeriesLayers.HomologyTrivialActsByScalars p K O := by
  obtain ⟨L⟩ := le p Y O c
  obtain ⟨d, hd⟩ := exists_derived_trivial_at_generic_point li sv c L
  have d0 : dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) 0 = K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O := by rw [dr, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have d1 : ∀ j, dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) (j + 1) = ⁅dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) j, dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) j⁆ := fun j => Subgroup.map_commutator _ _ _
  have n : ∀ a ∈ G, ∀ j, (dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) j).map (MulAut.conj a).toMonoidHom ≤ dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) j := fun a m j => by
    induction j with
    | zero =>
      rw [d0]
      rintro _ ⟨k, u, rfl⟩
      exact ⟨nm a m k u.1, conj_mem_homologyTrivialAutomorphisms c ((inner_le_and_le_continuousMulAut g).2 m) u.2⟩
    | succ j e => rw [d1, Subgroup.map_commutator]; exact Subgroup.commutator_mono e e
  have : ∀ k ∈ (dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) 0).subgroupOf (PowerSeriesLayers.HomologyTrivialAutomorphisms p O), PowerSeriesLayers.SquareMatrixCondition (L.ρ k).1 := Nat.decreasingInduction (motive := fun j _ => ∀ k ∈ (dr (K ⊓ PowerSeriesLayers.HomologyTrivialAutomorphisms p O) j).subgroupOf (PowerSeriesLayers.HomologyTrivialAutomorphisms p O), PowerSeriesLayers.SquareMatrixCondition (L.ρ k).1)
    (fun j _ e => scalar_of_normal_abelian_mod_scalars L.Φ.int.2.2 L.ρ (G.subgroupOf _) _ (small_layer_rep_sub_one c L) (span_layer_image_eq_top_of_irreducible g c L i) (fun a u k v => n a.1 u j ⟨k.1, v, rfl⟩) fun a u b v => e _ ((d1 j).ge (Subgroup.commutator_mem_commutator u v)))
    (fun k m => ⟨1, by rw [one_smul, ← inv_inv k]; exact hd _ (inv_mem (s := dr _ d) m)⟩) d.zero_le
  exact fun k m => (PowerSeriesLayers.layerMatrixScalarCriterion_holds p Y O L c ⟨k, m.2⟩).2.1.1 (this _ (d0.ge m))
theorem ns_of_le_ft (le : PowerSeriesLayers.LayerMatrixDataExists) (ft : PowerSeriesLayers.FT) : SolubleNormalSubgroupFinite := by
  intro p _ Q _ _ _ _ _ _ g a b _ hp pp sf _ _ E _ _ _ _ κ ck sm K lk inn nm gl sv
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf }
  have cp : IsClosedOuterAutomorphismGroup κ.range := compact_range_of_continuousActionWithInner (Y := Y) ⟨ck, inn.trans lk⟩
  replace nm : ∀ a ∈ κ.range, ∀ k ∈ K, a * k * a⁻¹ ∈ K := fun a m k u => (nm m k).1 u
  have s : ∀ O, IsOpenCharacteristicSubgroup O → ActsIrreduciblyOnLayer p (cs κ.range) O → PowerSeriesLayers.HomologyTrivialActsByScalars p K O := fun O => sg_of_irreducible_layer (Y := Y) le cp nm (fun k m => by obtain ⟨e, rfl⟩ := lk m; exact tendsto_aut_pow_apply pp sf (sm e)) sv
  have ct : ∀ k ∈ K, Continuous k := fun k m => (inner_le_and_le_continuousMulAut (Y := Y) cp).2 (lk m)
  obtain ⟨h, x, χ, u⟩ := layer_property_of_as universalStatement_holds _ le_rfl inner_le_homologyTrivialAutomorphisms_top ⊤ (characteristicOpen_top (Y := Y)).1
  obtain ⟨F, -, cf, hF⟩ := exists_characteristicOpen_ker_levelCharacters u characteristicOpen_top 1
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have ph : LiesInFrattiniSubgroup p F := fun f k y m => by
    let j := (AddChar.zmodChar p z.pow_eq_one).toMonoidHom
    exact ((AddChar.zmodChar_primitive_of_primitive_root p z).zmod_char_eq_one_iff p _).1 ((hF ⟨y, trivial⟩).1 m ((j.comp f).comp (Subgroup.subtype _))
      ⟨(continuous_of_discreteTopology (f := j)).comp (k.comp continuous_subtype_val), fun y => by
        show j _ ^ p ^ 1 = 1
        rw [← map_pow, pow_one, show ∀ t : Multiplicative (ZMod p), t ^ p = 1 from fun t => by simpa using pow_card_eq_one (x := t), map_one]⟩)
  have fi : ∀ O : Subgroup Q, IsOpenCharacteristicSubgroup O → ∃ U ≤ O, IsOpenCharacteristicSubgroup U ∧ PowerSeriesLayers.HomologyTrivialActsByScalars p K U ∧ ∀ k ∈ K, HasFiniteOrderOnHomology p U k := fun O c => by
    obtain ⟨U, l, w, i⟩ := gl ⟨_, (characteristicOpen_inf (Y := Y) c cf).1⟩
    have cu : IsOpenCharacteristicSubgroup U.toSubgroup := ⟨U.isOpen, w⟩
    exact ⟨_, fun y m => (l m).1, cu, s _ cu i, fun k m => ft p Y _ cp _ k cu (fun f w y m => ph f w (l m).2) i (ct k m) fun a w =>
      s _ cu i _ ⟨show _ ∈ K by simpa only [mul_assoc] using mul_mem m (nm a w.1 _ (inv_mem m)), (PowerSeriesLayers.HomologyTrivialAutomorphisms p _).mul_mem (conj_mem_homologyTrivialAutomorphisms (Y := Y) cu (ct k m) w.2) ((PowerSeriesLayers.HomologyTrivialAutomorphisms p _).inv_mem w.2)⟩⟩
  have f2 : ∀ O : Subgroup Q, IsOpenCharacteristicSubgroup O → ∀ k ∈ K, HasFiniteOrderOnHomology p O k := fun O c k m => let ⟨_, l, cu, _, f⟩ := fi O c; (f k m).imp fun _ w => ⟨w.1, homologyTrivialAutomorphisms_mono (Y := Y) c l cu w.2⟩
  have le := inf_triangular_le_inner_of_finite_order (Y := Y) le inn (fun O c k m => by
    obtain ⟨U, l, cu, t, f⟩ := fi O c
    obtain ⟨n, n0, w⟩ := f k m.1
    obtain ⟨L⟩ := le p Y O c
    have r := PowerSeriesLayers.layerMatrixScalarCriterion_holds p Y O L c
    obtain ⟨s, e⟩ := (r (⟨k, m.2⟩ ^ n)).2.1.2 (sc_up c L.uv cu l _ (t _ ⟨pow_mem m.1 n, w⟩))
    rw [map_pow, Units.val_pow_eq_pow_val] at e
    obtain ⟨s, e⟩ := Algebra.mem_bot.1 (mem_subalgebra_of_pow_mem_near_one L.Φ.int.2.2 (r ⟨k, m.2⟩).1 n0 ⊥ (e ▸ Subalgebra.smul_mem _ (one_mem _) s))
    exact (r ⟨k, m.2⟩).2.1.1 ⟨s, e.symm.trans (Algebra.algebraMap_eq_smul_one s)⟩) f2
  obtain ⟨N, l, hN⟩ := exists_uniform_norm_bound_homs Y (characteristicOpen_top (Y := Y)).1 (half_pos (norm_pos_iff.2 (Nat.cast_ne_zero (R := ℂ_[p]).2 (Fact.out : p.Prime).ne_zero)))
  have o := isOpen_comap_congruenceAutSubgroup (Y := Y) ck N.isOpen
  have := Subgroup.quotient_finite_of_isOpen _ o
  refine fun e => ((CongruenceAutSubgroup (Y := Y) N.toSubgroup).comap κ).index_ne_zero_of_finite ?_
  rw [Subgroup.index_comap]
  refine Subgroup.relIndex_eq_zero_of_le_right lk ?_
  rw [← Subgroup.inf_relIndex_right]
  refine Subgroup.relIndex_eq_zero_of_le_left (fun k m => ?_) e
  obtain ⟨n, n0, w⟩ := f2 ⊤ (characteristicOpen_top (Y := Y)) k m.2
  exact le ⟨m.2, (mem_homologyTrivialAutomorphisms_iff (Y := Y)).2 ⟨ct k m.2, torsionFree_on_homology_near_one l hN n n0 k (ct k m.2) m.1 ((mem_homologyTrivialAutomorphisms_iff (Y := Y)).1 w).2⟩⟩
theorem solubleNormalSubgroupFinite_holds : SolubleNormalSubgroupFinite := ns_of_le_ft (PowerSeriesLayers.le_of dualVectorStatement_holds) (PowerSeriesLayers.layer_statement_of_proSigmaHomLevels (PowerSeriesLayers.le_of dualVectorStatement_holds) (kl_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds) (t2_of completeDVRSeries_holds (r1_of normalSubgroupsSpanEqually_holds b1_holds rk_holds)) t3_holds)
end ProPGrothendieck.VirtuallySolubleAction
