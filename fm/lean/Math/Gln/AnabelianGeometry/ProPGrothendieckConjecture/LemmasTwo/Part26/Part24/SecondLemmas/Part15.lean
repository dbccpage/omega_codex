import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (IsResidueFieldOf Fn ValuationLiesOverPlace u2_lt uniformizer_iff_isUnif_residue u2_div u2_z u2_dn u2_sub)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
section
variable {p : ℕ} [Fact p.Prime] {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra (Qb p) F] {Y : Fn k} {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k Y.F Y.F} {r : F → Y.F} {K : Dv k Y.F} {W : ValuationSubring F} {V : Place k Y.F} {x s a : F} (hv : IsNonarchimedean v) (h : IsResidueFieldOf v D L ρ d r)
include hv h
variable (sm : IsSmoothWithCoordinate v D L x) (dx : D x = 1) (hK : CurvesPositiveChar.IsDivisorOfDualForm d K) (o : ValuationLiesOverPlace v L r W V) (u : IsParameterAt L W s)
include sm dx hK o u
theorem deriv_parameter_unit_and_ord_eq : D s ∈ L ∧ v (D s) = 1 ∧ r (D s) ≠ 0 ∧ ord V (r (D s)) = -K V := by
  obtain ⟨-, e, i⟩ := (uniformizer_iff_isUnif_residue hv h o (exists_isUnif_thm V)).1 u
  obtain ⟨m, l⟩ := sm.2.2.2.2 s u.1
  rw [dx, map_one, mul_one, e] at l
  have := hK V _ i
  rw [(h.1 s u.1 s u.1 e.le e.le).2.2.2] at this
  exact ⟨m, l.eq_of_not_lt fun z => this.1 ((u2_z h m l).2 z), this.1, by omega⟩
theorem ordinaryEigenform_key (m : a ∈ L) (l : v a ≤ 1) (n : ℕ) : (a / D s ^ n ∈ W ↔ CurvesPositiveChar.OrderAtPlaceBound V (-(n • K) V) (r a)) ∧ (W.valuation (a / D s ^ n) = 1 ↔ r a ≠ 0 ∧ ord V (r a) = -(n • K) V) := by
  obtain ⟨d1, d2, d3, d4⟩ := deriv_parameter_unit_and_ord_eq hv h sm dx hK o u
  have n1 : v (D s ^ n) = 1 := by rw [map_pow, d2, one_pow]
  have e : r (D s ^ n) = r (D s) ^ n := map_pow (CurvesPositiveChar.absValueResidueHom hv h) ⟨_, d1, d2.le⟩ n
  have m' := div_mem m (pow_mem d1 n)
  have l' : v (a / D s ^ n) ≤ 1 := by rwa [map_div₀, n1, div_one]
  rw [eq_iff_le_not_lt, W.valuation_le_one_iff, u2_lt hv h o m' l', o.2 _ m' l', (u2_div h m l (pow_mem d1 n) n1).2, e, val_lt_one_iff, mem_iff_ord, CurvesPositiveChar.OrderAtPlaceBound]
  by_cases z : r a = 0
  · simp [z, ord_zero]
  · rw [ord_div _ z (pow_ne_zero n d3), ord_pow, d4, or_iff_right z, or_iff_right (div_ne_zero z (pow_ne_zero n d3)), and_iff_right z, Finsupp.smul_apply, nsmul_eq_mul, mul_neg]
    omega
end
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
theorem Pt_valuation_eq_of_sub_lt_one {W : ValuationSubring F} (w : IsSpecialFibrePoint₂ p v W) {a b : F} (e : v b = 1) (l : v (a - b) < 1) : W.valuation a = W.valuation b := by
  have b0 : b ≠ 0 := fun z => by simp [z] at e
  refine W.valuation.map_eq_of_sub_lt ?_
  rw [← div_lt_one₀ (by simpa [pos_iff_ne_zero] using b0), ← map_div₀]
  exact valuation_lt_one_of_abv_lt_one w (by rwa [map_div₀, e, div_one])
theorem exists_eigenvector_near_of_pow_nearly_fixed (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {Γ : Type} [Group Γ] (af : Γ →* RingAut F) (lin : ∀ d c, af d (algebraMap (Qb p) F c) = algebraMap (Qb p) F c)
    {H : Subgroup Γ} (hH : ¬ p ∣ H.index) {L : IntermediateField (Qb p) F} (iv : ∀ d, ∀ a ∈ L, af d a ∈ L ∧ v (af d a) = v a) {z : F} (m : z ∈ L) (z1 : v z = 1) (fx : ∀ d ∈ H, af d z = z)
    {N : ℕ} (hN : ¬ p ∣ N) (nr : ∀ d, v (af d z ^ N - z ^ N) < 1) : ∃ χ : Γ →* Qb p, H ≤ χ.ker ∧ ∃ y, (∀ d, af d y = χ d • y) ∧ v (y - z) < 1 := by
  have n0 : N ≠ 0 := fun e => hN (e ▸ dvd_zero p)
  have : NeZero N := ⟨n0⟩
  have : NeZero (N : Qb p) := ⟨Nat.cast_ne_zero.2 n0⟩
  have : H.FiniteIndex := ⟨fun e => hH (e ▸ dvd_zero p)⟩
  have : Fintype (Γ ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have sm : ∀ d (c : Qb p) z, af d (c • z) = c • af d z := fun d c z => by rw [Algebra.smul_def, map_mul, lin, ← Algebra.smul_def]
  have vs : ∀ (c : Qb p) z, v (c • z) = ‖c‖ * v z := fun c z => by rw [Algebra.smul_def, map_mul, hc]
  have ad : ∀ a b, v a < 1 → v b < 1 → v (a + b) < 1 := fun a b i j => (hv a b).trans_lt (max_lt i j)
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) N
  have hω' := hω.map_of_injective (algebraMap (Qb p) F).injective
  have ex : ∀ d, ∃ c : Qb p, c ^ N = 1 ∧ v (af d z - c • z) < 1 := fun d => by
    have := nr d
    rw [hω'.pow_sub_pow_eq_prod_sub_mul _ _ (Nat.pos_of_ne_zero n0), map_prod] at this
    by_contra! o
    refine this.not_ge (Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b => one_le_mul_of_one_le_of_one_le) le_rfl fun u i => ?_)
    obtain ⟨j, -, rfl⟩ := hω'.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero n0) _).1 i)
    rw [← map_pow, ← Algebra.smul_def]
    exact o _ (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
  choose c c1 c2 using ex
  have c3 : ∀ d, ‖c d‖ = 1 := fun d => (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, c1, norm_one])
  have un : ∀ d (b : Qb p), b ^ N = 1 → v (af d z - b • z) < 1 → c d = b := fun d b i j => congrArg Units.val (rootsOfUnity_eq_of_norm_sub_lt_one (.ofPowEqOne _ N (c1 d) n0) (.ofPowEqOne _ N i n0) N hN
    (Units.pow_ofPowEqOne ..) (Units.pow_ofPowEqOne ..) (by
      have := ad _ _ (v.map_sub _ _ ▸ c2 d) j
      rwa [sub_add_sub_cancel, ← sub_smul, vs, z1, mul_one] at this))
  have h1 : ∀ d ∈ H, c d = 1 := fun d o => un d 1 (one_pow _) (by simp [fx d o])
  let χ : Γ →* Qb p := ⟨⟨c, h1 1 H.one_mem⟩, fun d e => un _ _ (by rw [mul_pow, c1, c1, one_mul]) (by
    have := ad (af d (af e z - c e • z)) (c e • (af d z - c d • z)) ((iv d _ (sub_mem (iv e z m).1 (L.smul_mem m))).2 ▸ c2 e) (by rw [vs, c3, one_mul]; exact c2 d)
    rwa [map_sub, sm, smul_sub, sub_add_sub_cancel, smul_smul, mul_comm, ← RingAut.mul_apply, ← map_mul] at this)⟩
  have c0 : ∀ d, χ d ≠ 0 := fun d e => by simpa [show c d = 0 from e] using c3 d
  let φ : Γ ⧸ H → F := Quotient.lift (fun d => (χ d)⁻¹ • af d z) fun d e o => by
    have o := QuotientGroup.leftRel_apply.1 o
    rw [← mul_inv_cancel_left d e, map_mul χ d, show χ _ = 1 from h1 _ o, mul_one, map_mul af d, RingAut.mul_apply, fx _ o]
  have i0 : (H.index : Qb p) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  refine ⟨χ, h1, (H.index : Qb p)⁻¹ • ∑ q, φ q, fun d => ?_, ?_⟩
  · rw [sm, smul_comm, map_sum, ← Equiv.sum_comp (MulAction.toPerm d) φ, Finset.smul_sum (r := χ d)]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => q.inductionOn fun e => ?_)
    show af d ((χ e)⁻¹ • af e z) = χ d • (χ (d * e))⁻¹ • af (d * e) z
    rw [sm, smul_smul, map_mul, mul_inv, mul_inv_cancel_left₀ (c0 d), map_mul, RingAut.mul_apply]
  · have : ∑ q, φ q - (H.index : Qb p) • z = ∑ q, (φ q - z) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, Subgroup.index, Nat.card_eq_fintype_card]
    rw [← inv_smul_smul₀ i0 z, ← smul_sub, this, vs, norm_inv, ← hc, map_natCast, s0_nat hc, Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 hH), inv_one, one_mul]
    refine Finset.sum_induction _ (v · < 1) ad (by simp) fun q _ => q.inductionOn fun e => ?_
    show v ((χ e)⁻¹ • af e z - z) < 1
    have := c2 e
    rwa [← one_mul (v _), ← inv_one, ← c3 e, ← norm_inv, ← vs, smul_sub, inv_smul_smul₀ (show c e ≠ 0 from c0 e), norm_inv, c3, inv_one] at this
end
theorem OE_of_TL_LY_TX_F8 (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (ly : LayerLevelsStatement) (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (hs : CurvesPositiveChar.HS) (rk : CurvesPositiveChar.RiemannRochWithForms) (_ : CurvesPositiveChar.ReductionPointsAndForms) (rd : CurvesPositiveChar.ReductionDivisorsAndGenus) (rg : CurvesPositiveChar.DeckGroupsReduce) (tx : LevelReducesToLevel) (_ : CurvesPositiveChar.LevelCoveringStatement) (f8 : CurvesPositiveChar.F8) : SectionZerosOverOnePoint := by
  rintro p hp X ζ U hζ hU W s _ rfl pt -
  obtain ⟨⟨k, _, ρ, c⟩, q⟩ := rc p
  obtain ⟨_, _, hk⟩ := q k ρ c
  obtain ⟨hv, hc, dx, -⟩ := X.gd
  obtain ⟨Y, d, r, K, D⟩ := exists_levelReductionData_of_not_dvd_index km tl rf hs c hζ U hU
  obtain ⟨-, -, -, gal, -, mL, -⟩ := km p X U.toOpenSubgroup _ rfl
  have R := D.1
  obtain ⟨P, o⟩ := u2_dn hv R c pt
  obtain ⟨N, a, f, N0, f0, hf, -⟩ := f8 p k Y d _ D.2.2.1 hk (Finsupp.single P ((U.toSubgroup.index * (2 * X.g - 2) : ℕ) : ℤ) - K) (by
    rw [deg_sub, deg_single, CurvesPositiveChar.u2_K hs rk p D.2.2.1 D.2.1 (reduction_property_of_levelReductionData rd km tl c hζ U hU D).1, show 2 * X.g - 2 = 2 * (X.g - 1) by omega]
    push_cast
    ring)
  have hN : ¬ p ∣ N := fun e => N0 ((CharP.cast_eq_zero_iff k p N).2 e)
  have n0 : N ≠ 0 := fun e => hN (e ▸ dvd_zero p)
  obtain ⟨V, e, hV, -⟩ := exists_tame_abelian_step_derivedSeries_le ly X U hU n0 hN
  have le : V.toSubgroup ≤ U.toSubgroup := e ▸ Lw_le_self
  obtain ⟨T, d', r', K', R', k', -⟩ := exists_levelReductionData_of_not_dvd_index km tl rf hs c hζ V hV
  obtain ⟨-, -, gn, -⟩ := km p X V.toOpenSubgroup _ rfl
  obtain ⟨gd, fe⟩ := (tl p X ζ V hζ hV).2 _ le
  obtain ⟨ψ, -, cp, -⟩ := reduction_property_of_levelReductionData rg km tl c hζ U hU D _ T d' r' K' _ gn ((tl p X ζ V hζ hV).2 _ le_rfl).1 fe R' k'
  obtain ⟨z, hz⟩ := (tx p X ζ U hζ hU k ρ c N hN Y d r K R D.2.1 T d' r' K' (e ▸ R') k' ψ cp).1 f fun Q => by rw [hf, mul_assoc]; exact dvd_mul_right _ _
  obtain ⟨z, z1, z2, rfl⟩ := R'.2.2 z
  obtain ⟨f, f1, f2, rfl⟩ := R.2.2 f
  have f3 := f2.eq_of_not_lt fun l => f0 ((u2_z R f1 f2).2 l)
  have z3 := z2.eq_of_not_lt fun l => (map_ne_zero ψ).2 f0 (by rw [← hz, (u2_z R' z1 z2).2 l, zero_pow n0])
  rw [cp f f1 f2, ← residueMap_pow R' z1 z2, u2_sub hv R' (pow_mem z1 N) (by simp [z3]) (fe.1 f1) f2] at hz
  have iv : ∀ g : U.toSubgroup, ∀ b ∈ fx (Qb p) X.T.af V.toSubgroup, X.T.af g b ∈ fx (Qb p) X.T.af V.toSubgroup ∧ X.v (X.T.af g b) = X.v b := fun g =>
    (fe.2 (AlgEquiv.ofRingEquiv (f := X.T.af g) fun m => (mL m.1).1 m.2 g g.2)).1
  have iH : ¬ p ∣ (V.toSubgroup.subgroupOf U.toSubgroup).index := fun i => hV (i.trans (Subgroup.relIndex_dvd_index_of_le le))
  obtain ⟨χ, kχ, y, hy, yz⟩ := exists_eigenvector_near_of_pow_nearly_fixed hv hc (X.T.af.comp U.toSubgroup.subtype) (fun g => X.T.lin.1 g) iH iv z1 z3 (fun g m => (tower_mem_fixedField_iff X.T _ _).1 z1 g m) hN fun g => by
    have := (iv g _ (sub_mem (pow_mem z1 N) (fe.1 f1))).2.trans_lt hz
    rw [map_sub, map_pow, (mL f).1 f1 g g.2] at this
    rw [← sub_add_sub_cancel _ f]
    exact (hv _ _).trans_lt (max_lt this (X.v.map_sub _ _ ▸ hz))
  refine ⟨χ, a, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun i => iH (i.trans (Subgroup.index_dvd_of_le kχ)), y, hy, fun W' s' pt' u => ?_⟩
  · filter_upwards [((V.isOpen.preimage continuous_subtype_val).preimage (continuous_const_mul g⁻¹)).mem_nhds (show (g⁻¹ * g).1 ∈ V.toSubgroup by simp)] with x m
    rw [← mul_inv_cancel_left g x, map_mul, show χ (g⁻¹ * x) = 1 from kχ m, mul_one]
  obtain ⟨Q, o'⟩ := u2_dn hv R c pt'
  obtain ⟨s1, s2, s3⟩ := (uniformizer_iff_isUnif_residue hv R o' (exists_isUnif_thm _)).1 u
  have key : ∀ n : ℕ, Finsupp.single P ((U.toSubgroup.index * (2 * X.g - 2) : ℕ) : ℤ) Q = n → W'.valuation (y / X.D s' ^ p ^ a) = W'.valuation s' ^ (p ^ a * n) := fun n i => by
    have s4 : X.v (s' ^ (p ^ a * n * N)) = 1 := by simp [s2]
    have := (ordinaryEigenform_key hv R gd.1 dx D.2.1 o' u (div_mem f1 (pow_mem s1 _)) (by rw [map_div₀, s4, div_one]; exact f2) (p ^ a * N)).2.2 (by
      rw [(u2_div R f1 f2 (pow_mem s1 _) s4).2, residueMap_pow R s1 s2.le, ord_div _ f0 (pow_ne_zero _ s3.1), ord_pow, ord_unif _ s3, hf, Finsupp.sub_apply, i, Finsupp.smul_apply, nsmul_eq_mul]
      exact ⟨div_ne_zero f0 (pow_ne_zero _ s3.1), by push_cast; ring⟩)
    rw [div_right_comm, map_div₀, map_div₀, ← Pt_valuation_eq_of_sub_lt_one pt' f3 hz, map_pow, ← Pt_valuation_eq_of_sub_lt_one pt' z3 yz] at this
    refine (pow_left_inj₀ zero_le zero_le n0).1 ?_
    rw [map_div₀, div_pow, ← pow_mul, ← map_pow _ (_ ^ _) N, ← pow_mul, ← map_pow W'.valuation s']
    exact eq_of_div_eq_one this
  refine ⟨fun i => key _ ?_, fun i => (key 0 (Finsupp.single_eq_of_ne' ?_)).trans (pow_zero _)⟩
  · obtain rfl : Q = P := Subtype.ext (ValuationSubring.ext _ _ fun b => by
      obtain ⟨b, m, l, rfl⟩ := R.2.2 b
      rw [← o.2 b m l, ← o'.2 b m l, i b m])
    exact Finsupp.single_eq_same
  · rintro rfl
    exact i fun b m => ⟨fun j => (o.2 b m (pt'.1 b j)).2 ((o'.2 b m (pt'.1 b j)).1 j), fun j => (o'.2 b m (pt.1 b j)).2 ((o.2 b m (pt.1 b j)).1 j)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
