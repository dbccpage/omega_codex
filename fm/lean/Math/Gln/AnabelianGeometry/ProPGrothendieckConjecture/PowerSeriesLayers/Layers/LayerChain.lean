import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Substitutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FiniteOrderValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.TorsionFreeOnHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FourierInversion

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.IR
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem sc_st {O U : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (cr : IsOpenCharacteristicSubgroup O) (u : IsUniversalSurfaceCharacter x χ) {c : MulAut Y.Q} (cc' : Continuous c) {s : SurfacePowerSeriesRing p h} (s1 : constantCoeff s = 1)
    (hs : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∀ y y' : O, y' = c y → ev (χ y) = 1 → z y' = ev s * z y) (le : U ≤ O) (cu : IsOpenCharacteristicSubgroup U) (cm : ⁅O, O⁆ ≤ U) (fi : HasFiniteOrderOnHomology p U c) :
    ∃ a ∈ O, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y, l (c y) = l (a * y * a⁻¹) := by
  classical
  obtain ⟨-, f2, f3, -⟩ := fx cr u
  obtain ⟨n, n0, fo⟩ := fi
  replace fo := (mem_homologyTrivialAutomorphisms_iff.1 fo).2
  obtain ⟨n, m, pm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p (Fact.out : p.Prime).ne_one
  have nU : U.Normal := ⟨fun y m q => cu.2 _ (mem_homologyTrivialAutomorphisms_iff.1 (conj_mem_tg (O := ⊤) (q := q) trivial)).1 y m⟩
  have o : IsOpen (U.subgroupOf O : Set O) := cu.1.preimage continuous_subtype_val
  obtain ⟨e, ix⟩ := proP_of_isOpen_subgroup₅ (pro Y) cr.1 _ o inferInstance
  have i0 : (U.subgroupOf O).index ≠ 0 := ix ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have cm' : ∀ y z : O, y * z * y⁻¹ * z⁻¹ ∈ U.subgroupOf O := fun y z => cm (Subgroup.commutator_mem_commutator y.2 z.2)
  let : CommGroup (O ⧸ U.subgroupOf O) := ⟨QuotientGroup.mk_surjective.forall₂.2 fun y z => commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff _).2 (cm' y z))⟩
  have := Nat.finite_of_card_ne_zero i0
  have := Fintype.ofFinite (O ⧸ U.subgroupOf O)
  have := QuotientGroup.discreteTopology o
  let ψ (j : O ⧸ U.subgroupOf O →* ℂ_[p]ˣ) : O →* ℂ_[p] := ((Units.coeHom _).comp j).comp (QuotientGroup.mk' _)
  have kψ : ∀ j, U.subgroupOf O ≤ (ψ j).ker := fun j y m => by simp [ψ, (QuotientGroup.eq_one_iff y).2 m]
  choose ev cv ee using fun j => f3 (ψ j) ((continuous_of_discreteTopology (f := (Units.coeHom _).comp j)).comp QuotientGroup.continuous_mk)
  have ex : ∀ j i, ev j (1 + X i) = ψ j (x i) := fun j i => u.2.2.2 i ▸ DFunLike.congr_fun (ee j) (x i)
  replace hs : ∀ j, ∀ z ∈ ContinuousTwistedCocycles (ψ j), ∀ y y' : O, y' = c y → y.1 ∈ U → z y' = ev j s * z y := fun j z m y y' e o =>
    hs _ (cv j) z (ee j ▸ m) y y' e ((DFunLike.congr_fun (ee j) y).trans (kψ j o))
  have cc := SurfaceActionWeightCriterion.continuous_zC.comp (WithPiTopology.continuous_constantCoeff (σ := Fin h ⊕ Fin h) ℤ_[p])
  obtain ⟨f, hf⟩ := t2_dec (fun i => (x i : O ⧸ U.subgroupOf O)) s
  replace hf : ∀ j, ∑ ω, j ω * zC p (constantCoeff (f ω)) = ev j s := fun j => (hf _ ((zC p).comp constantCoeff) _ ((Units.coeHom _).comp j) cc (cv j) fun i => by rw [ex]; simp [ψ]).symm
  obtain ⟨q, hq⟩ := exists_elem_of_character_values_finite_order hg_holds Y.odd (IsPGroup.of_card ix) (fun ω => constantCoeff (f ω)) n fun j => by
    rw [hf, ← map_pow]
    refine map_eq_one_of_pow_eq_one_of_not_dvd _ (by simp [s1]) pm ?_
    rw [map_pow, ← pow_mul]
    by_cases z : ∀ i, ev j (X i) = 0
    · simp [continuous_eval_mvPowerSeries_ext (e' := (zC p).comp constantCoeff) (cv j) cc fun i => by simp [z], s1]
    obtain ⟨i, z⟩ := not_forall.1 z
    obtain ⟨w, i', w1, w2⟩ := exists_orthogonal_minor_eq_sq u.2.1.1 (ev j ∘ X) i
    obtain ⟨d, k, rfl⟩ := (f2 _ _ (cv j) w).1 w1
    rw [ee] at k
    obtain ⟨l, l1, l2⟩ := exists_extension_of_continuous_additive₂ cu.1 (f := fun y => d (Subgroup.inclusion le y)) ((mem_continuousTwistedCocycles_iff₂.1 k).1.comp (continuous_inclusion le)) fun y z => by
      rw [map_mul, (mem_continuousTwistedCocycles_iff₂.1 k).2, kψ j y.2, one_mul]
    have it : ∀ t, ∀ y ∈ U, l ((c ^ t) y) = ev j s ^ t * l y := fun t => by
      induction t with
      | zero => simp
      | succ t ih => exact fun y o => by rw [pow_succ, MulAut.mul_apply, ih _ (cu.2 _ cc' _ o), l2 ⟨_, cu.2 _ cc' _ o⟩, l2 ⟨_, o⟩, hs j d k ⟨y, le o⟩ _ rfl o, pow_succ, mul_assoc]; rfl
    refine (left_eq_mul₀ ?_).1 (((congrFun (fo l l1) _).symm.trans (it _ _ (cm' (x i) (x i')))).trans (mul_comm _ _))
    have t := (mem_continuousTwistedCocycles_iff₂.1 k).2 (x i * x i' * (x i)⁻¹ * (x i')⁻¹) (x i')
    rw [inv_mul_cancel_right, twistedCocycle_conj₂ k, kψ j (cm' _ _), ← ex, ← ex, map_add, map_add, map_one] at t
    refine (l2 ⟨_, cm' _ _⟩).trans_ne fun o => pow_ne_zero 2 z ?_
    rw [show d (_ * _) = 0 from o] at t
    simp only [Function.comp] at w2
    linear_combination t - w2
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨q, q.2, fun l ho y => ?_⟩
  by_cases yU : y ∈ U
  swap
  · rw [ho.2.1 _ fun o => yU (by simpa using cu.2 c⁻¹ (cc'.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv)) _ o), ho.2.1 _ fun o => yU (by simpa [mul_assoc] using nU.conj_mem _ o q⁻¹)]
  obtain ⟨_, or⟩ := sum_characters_orthogonality (p := p) (A := O ⧸ U.subgroupOf O)
  obtain ⟨d, k, t, w⟩ := sh_holds O ℂ_[p] (U.subgroupOf O) _ 1 ψ (.mk0 _ (Nat.cast_ne_zero.2 i0)) o continuous_const rfl i0 kψ
    (fun y => ⟨fun m => (or y).1 ((QuotientGroup.eq_one_iff y).2 m), fun m => (or y).2 (mt (QuotientGroup.eq_one_iff y).1 m)⟩) (fun y => l y)
    (mem_continuousTwistedCocycles_iff₂.2 ⟨ho.1.comp (continuous_subtype_val.comp continuous_subtype_val), fun y z => by simpa using ho.2.2 _ y.2 _ z.2⟩)
  simp only [one_mul] at k
  refine (w ⟨⟨_, le (cu.2 _ cc' _ yU)⟩, cu.2 _ cc' _ yU⟩).trans (.trans (congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)) (w ⟨q * ⟨y, le yU⟩ * q⁻¹, nU.conj_mem _ yU q⟩).symm)
  rw [hs j _ (k j) ⟨y, le yU⟩ _ rfl yU, twistedCocycle_conj₂ (k j), kψ j (x := ⟨y, le yU⟩) yU, ← hf, hq, sub_self, mul_zero, add_zero]
  rfl
theorem exists_chain_of_layers {U : Subgroup Y.Q} (cu : IsOpenCharacteristicSubgroup U) : ∃ L : ℕ → Subgroup Y.Q, L 0 = U ∧ (∀ n, IsOpenCharacteristicSubgroup (L n) ∧ L (n + 1) ≤ L n ∧ ⁅L n, L n⁆ ≤ L (n + 1)) ∧ ⨅ n, L n = ⊥ := by
  choose f f1 f2 f3 using fun n (O : {O : Subgroup Y.Q // IsOpenCharacteristicSubgroup O}) => let ⟨_, _, _, u⟩ := layer_property_of_as universalStatement_holds _ le_rfl inner_le_homologyTrivialAutomorphisms_top O.1 O.2.1; exists_characteristicOpen_ker_levelCharacters u O.2 n
  let L : ℕ → {O : Subgroup Y.Q // IsOpenCharacteristicSubgroup O} := fun n => Nat.rec ⟨U, cu⟩ (fun n O => ⟨f n O, f2 n O⟩) n
  refine ⟨fun n => (L n).1, rfl, fun n => ⟨(L n).2, f1 n _, Subgroup.commutator_le.2 fun a u b v => (f3 n _ (⟨a, u⟩ * ⟨b, v⟩ * (⟨a, u⟩ : (L n).1)⁻¹ * (⟨b, v⟩ : (L n).1)⁻¹)).2 fun φ _ => (cocycle_commutator₂ (zero_mem _) _ _).1⟩,
    eq_bot_iff.2 fun y m => by_contra fun n => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y)) (Ne.symm n)
  obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
  have pg : IsPGroup p (Y.Q ⧸ N.toSubgroup) := IsPGroup.of_card he
  have := QuotientGroup.discreteTopology N.isOpen
  let π := QuotientGroup.mk' N.toSubgroup
  obtain ⟨_, ⟨k, l, rfl⟩, mn⟩ := wellFounded_lt.has_min {H | ∃ k ≥ e, H = (L k).1.map π} ⟨_, e, le_rfl, rfl⟩
  have eq := eq_of_le_of_not_lt (Subgroup.map_mono (f1 k (L k))) (mn _ ⟨k + 1, by omega, rfl⟩)
  have := (pg.to_subgroup ((L k).1.map π)).isNilpotent
  have : Nontrivial ((L k).1.map π) := ⟨⟨_, y, Subgroup.mem_iInf.1 m k, rfl⟩, 1, fun z => hN ((QuotientGroup.eq_one_iff y).1 (congrArg Subtype.val z)) rfl⟩
  obtain ⟨⟨a, ma⟩, -, na⟩ := SetLike.exists_of_lt (IsSolvable.commutator_lt_top_of_nontrivial ((L k).1.map π))
  have : NeZero (Monoid.exponent (Abelianization ((L k).1.map π)) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨j, hj⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ_[p] (a := Abelianization.of (G := (L k).1.map π) ⟨a, ma⟩) (mt (QuotientGroup.eq_one_iff _).1 na)
  obtain ⟨z, mz, rfl⟩ := eq.ge ma
  let φ := ((Units.coeHom _).comp j).comp Abelianization.of
  refine hj (Units.ext ((f3 k _ ⟨z, f1 k _ mz⟩).1 mz (φ.comp (π.subgroupMap _)) ⟨(continuous_of_discreteTopology (f := φ)).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _), fun w => ?_⟩))
  rw [MonoidHom.comp_apply, ← map_pow, show π.subgroupMap _ w ^ p ^ k = 1 from Subtype.ext ?_, map_one]
  exact orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans ((show Nat.card _ = _ from he).dvd.trans (pow_dvd_pow p l)))
theorem _root_.ProPGrothendieck.PowerSeriesLayers.sc_of (le : LayerMatrixDataExists) (rp : LayerMatrixScalarCriterion) : FiniteOrderScalarsAreInner := by
  intro p _ Y G ⟨E, _, _, _, _, κ, ac, eG⟩ U cu H c mc
  have cc := (mem_homologyTrivialAutomorphisms_iff.1 mc.2).1
  obtain ⟨L, l0, hL, bot⟩ := exists_chain_of_layers cu
  have lu : ∀ n, L n ≤ U := fun n => l0 ▸ antitone_nat_of_succ_le (fun n => (hL n).2.1) n.zero_le
  have cj (q : Y.Q) : Continuous (MulAut.conj q) := show Continuous fun y => q * y * q⁻¹ by fun_prop
  have st (n : ℕ) : ∃ u, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom (L n) l → l ∘ ⇑(c * MulAut.conj u : MulAut Y.Q) = l := by
    induction n with
    | zero => exact ⟨1, by simpa only [map_one, mul_one, l0] using (mem_homologyTrivialAutomorphisms_iff.1 mc.2).2⟩
    | succ n ih =>
      obtain ⟨u, f⟩ := ih
      obtain ⟨K⟩ := le p Y _ (hL n).1
      have m : c * MulAut.conj u ∈ G ⊓ HomologyTrivialAutomorphisms p (L n) := ⟨mul_mem mc.1 (eG.ge (ac.2 ⟨u, rfl⟩)), mem_homologyTrivialAutomorphisms_iff.2 ⟨cc.comp (cj u), f⟩⟩
      obtain ⟨h1, h2⟩ := H _ (lu n) (hL n).1
      obtain ⟨s, s1, hs⟩ := (rp p Y _ K (hL n).1 ⟨_, m.2⟩).2.2 (h1 _ m)
      obtain ⟨v, -, k⟩ := sc_st (hL n).1 K.uv (c := c * MulAut.conj u) (cc.comp (cj u)) s1 hs (hL n).2.1 (hL _).1 (hL n).2.2 (h2 _ m _ (hL n).2.1 (hL _).1 (hL n).2.2)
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
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
