import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.PullbackDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.Residue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.T.K (KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (IsResidueFieldOf ValuationLiesOverPlace IsConstantResidueMap Fn uniformizer_iff_isUnif_residue u2_div u2_lt u2_z u2_dn u2_up)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra (Qb p) F] {Y : Fn k} {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k Y.F Y.F} {r : F → Y.F} {K : Dv k Y.F} {W : ValuationSubring F} {V : Place k Y.F} {x s a b c : F} (hv : IsNonarchimedean v) (h : IsResidueFieldOf v D L ρ d r)
include hv h
omit [IsAlgClosed k] in
theorem sc_r (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {u : Qb p} (u1 : ‖u‖ ≤ 1) (a1 : a ∈ L ∧ v a ≤ 1) (b1 : b ∈ L ∧ v b ≤ 1) (c1 : c ∈ L ∧ v c ≤ 1) (i j l : ℕ) {y} (e : y = u • (a ^ i * b ^ j * c ^ l)) :
    (y ∈ L ∧ v y ≤ 1) ∧ r y = ρ u • (r a ^ i * r b ^ j * r c ^ l) := by
  let z : CurvesPositiveChar.absValueIntegerSubring v hv L := ⟨_, L.algebraMap_mem u, (vc u).trans_le u1⟩ * (⟨a, a1⟩ ^ i * ⟨b, b1⟩ ^ j * ⟨c, c1⟩ ^ l)
  obtain rfl : y = z.1 := by rw [e, Algebra.smul_def]; rfl
  refine ⟨z.2, (CurvesPositiveChar.absValueResidueHom_apply hv h z).symm.trans ?_⟩
  simp only [z, map_mul, map_pow, CurvesPositiveChar.absValueResidueHom_apply, h.2.1 u u1, Algebra.smul_def]
theorem sc_ex (o : ValuationLiesOverPlace v L r W V) : ∃ s, IsParameterAt L W s := by
  obtain ⟨t, i⟩ := exists_isUnif_thm V
  obtain ⟨s, m, l, rfl⟩ := h.2.2 t
  exact ⟨s, (uniformizer_iff_isUnif_residue hv h o ⟨_, i⟩).2 ⟨m, l.eq_of_not_lt fun n => i.1 ((u2_z h m l).2 n), i⟩⟩
variable (sm : IsSmoothWithCoordinate v D L x) (dx : D x = 1) (hK : CurvesPositiveChar.IsDivisorOfDualForm d K) (o : ValuationLiesOverPlace v L r W V) (u : IsParameterAt L W s)
include sm dx hK o u
theorem sc_d : D s ∈ L ∧ v (D s) = 1 ∧ r (D s) ≠ 0 ∧ ord V (r (D s)) = -K V := by
  obtain ⟨-, e, i⟩ := (uniformizer_iff_isUnif_residue hv h o (exists_isUnif_thm V)).1 u
  obtain ⟨m, l⟩ := sm.2.2.2.2 s u.1
  rw [dx, map_one, mul_one, e] at l
  have := hK V _ i
  rw [(h.1 s u.1 s u.1 e.le e.le).2.2.2] at this
  exact ⟨m, l.eq_of_not_lt fun z => this.1 ((u2_z h m l).2 z), this.1, by omega⟩
theorem sc_key (m : a ∈ L) (l : v a ≤ 1) (n : ℕ) : (a / D s ^ n ∈ W ↔ CurvesPositiveChar.OrderAtPlaceBound V (-(n • K) V) (r a)) ∧ (W.valuation (a / D s ^ n) = 1 ↔ r a ≠ 0 ∧ ord V (r a) = -(n • K) V) := by
  obtain ⟨d1, d2, d3, d4⟩ := sc_d hv h sm dx hK o u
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
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p}
theorem scaledRootIsLeadingTerm_pow_prime_pow {ζ : ℕ → Qb p} {J : Type} {s : J → X.P} {N U : Subgroup X.P} {κ : Qb p} {a : ℕ} {h : X.T.KK} (c : ScaledRootIsLeadingTerm X ζ s N U κ a h) (z : ℕ) : ScaledRootIsLeadingTerm X ζ s N U κ (a + z) (h ^ p ^ z) := c.imp fun μ b => ⟨b.1, fun j => by
  obtain ⟨_, _, -, -, -, e⟩ := b.1
  have := (nonarch_le_and_pow_sub_pow_lt ((exists_element_for_conjugate_value (s j)).elim fun _ y => y.1.1) (y := μ ^ p ^ a) (by rw [map_pow]; exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (e j).1 _) ((AbsoluteValue.map_sub _ _ _).trans_lt (b.2 j)) (p ^ z)).2
  rwa [AbsoluteValue.map_sub, smul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at this⟩
theorem exists_reduction_genus_of_good_layer (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (rp : CurvesPositiveChar.ReductionPointsAndForms) (hs : CurvesPositiveChar.HS) (d0 : CurvesPositiveChar.D0) (km : Z.TowerLayersStatement) {k : Type} [Field k] [IsAlgClosed k] [CharP k p] {ρ : Qb p → k} (c : IsConstantResidueMap ρ) (O : OpenSubgroup X.P) (gd : Gd X.v X.D (fx _ X.T.af O) X.x) :
    ∃ (Y : Fn k) (d : _) (r : _ → Y.F) (K : _), IsResidueFieldOf X.v X.D (fx (Qb p) X.T.af O) ρ d r ∧ CurvesPositiveChar.IsDivisorOfDualForm d K ∧ d (r X.x) = 1 ∧ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus k Y.F (O.toSubgroup.index * (X.g - 1) + 1 : ℕ) := by
  obtain ⟨-, -, a1, a2, -⟩ := km p X O _ rfl
  obtain ⟨Y, d, r, h⟩ := rf p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x a1 X.gd.2.2.1 gd.1 k ρ c
  have e : d (r X.x) = 1 := by rw [(h.1 _ gd.1.1.1 _ gd.1.1.1 gd.1.1.2.1 gd.1.1.2.1).2.2.2, X.gd.2.2.1]; exact map_one (CurvesPositiveChar.absValueResidueHom X.gd.1 h)
  obtain ⟨K, hK⟩ := (hs p k Y d _ e).2.1
  exact ⟨Y, d, r, K, h, hK, e, (CurvesPositiveChar.reductionDivisorsAndGenus_of rc hs CurvesPositiveChar.rk_holds d0 rp p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x a1 a2 X.gd.2.2.1 gd k ρ Y d r K c h hK).1⟩
theorem sc_tr (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (rp : CurvesPositiveChar.ReductionPointsAndForms) (hs : CurvesPositiveChar.HS) (d0 : CurvesPositiveChar.D0) (km : Z.TowerLayersStatement) (tl : GoodReductionTowerFrames.LayersOverTameLayer) (rg : CurvesPositiveChar.DeckGroupsReduce) {V : OpenNormalSubgroup X.P} (n : ¬ p ∣ V.toSubgroup.index) {W} (pt : IsSpecialFibrePoint₂ p X.v W) :
    (∃ s, IsParameterAt (fx (Qb p) X.T.af ⊤) W s) ∧ ∀ s, IsParameterAt (fx (Qb p) X.T.af ⊤) W s → IsParameterAt (fx (Qb p) X.T.af V.toSubgroup) W s ∧ ∀ s', IsParameterAt (fx (Qb p) X.T.af V.toSubgroup) W s' → W.valuation (X.D s) = W.valuation (X.D s') := by
  obtain ⟨⟨k, _, ρ, c⟩, q⟩ := rc p
  obtain ⟨_, _, -⟩ := q k ρ c
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have t := (tl p X ζ V z n).2
  have gd := (t _ le_rfl).1
  obtain ⟨Y, d, r, K, h, hK, e, G⟩ := exists_reduction_genus_of_good_layer rc rf rp hs d0 km c ⊤ X.gd.2.2.2
  obtain ⟨T, d', r', K', h', hK', e', G'⟩ := exists_reduction_genus_of_good_layer rc rf rp hs d0 km c V.toOpenSubgroup gd
  obtain ⟨-, -, a1, a2, -⟩ := km p X ⊤ _ rfl
  obtain ⟨-, -, b1, b2, -⟩ := km p X V.toOpenSubgroup _ rfl
  obtain ⟨ψ, γ, g1, g2, g3, g4, g5⟩ := rg p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x a1 a2 X.gd.2.2.1 X.gd.2.2.2 k ρ Y d r K c h hK _ T d' r' K' _ b1 gd (t ⊤ le_top).2 h' hK'
  obtain ⟨m, rfl⟩ := (CurvesPositiveChar.curvePullbackStatement_holds k Y T).1 ψ
  have l : V.toSubgroup.index ≤ m.dg := by
    have := Nat.finite_of_card_ne_zero (g3.trans_ne (CurvesPositiveChar.deg_poleDivisor_map_eq_degree_mul CurvesPositiveChar.curvePullbackStatement_holds m).1)
    let σ := fun g : X.P => AlgEquiv.ofRingEquiv (R := fx (Qb p) X.T.af ⊤) (f := X.T.af g) fun m => (tower_mem_fixedField_top_iff X.T _).1 m.2 g
    refine (Nat.card_le_card_of_injective (fun y : X.P ⧸ V.toSubgroup => ⟨γ (σ y.out), (g4 _).1 ⟨_, rfl⟩⟩) fun y y' o => ?_).trans g3.le
    have f := (g5 ((σ y.out)⁻¹ * σ y'.out)).2.1.1 (by rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val o)
    rw [← y.out_eq', ← y'.out_eq']
    refine QuotientGroup.eq.2 (GoodReductionTowerFrames.mem_of_inertial_on_fixedField n le_rfl fun a i _ => ?_)
    rw [map_mul, map_inv, show ((X.T.af y.out)⁻¹ * X.T.af y'.out) a = a from f a i]
    simp
  have ur := (CurvesPositiveChar.riemannHurwitz_inequality_and_unramified_of_le CurvesPositiveChar.curvePullbackStatement_holds m g2.1 hK hK').2 (by
    rw [CurvesPositiveChar.u2_K hs CurvesPositiveChar.rk_holds p e hK G, CurvesPositiveChar.u2_K hs CurvesPositiveChar.rk_holds p e' hK' G']
    have : (V.toSubgroup.index : ℤ) ≤ m.dg := by exact_mod_cast l
    simp only [OpenSubgroup.toSubgroup_top, Subgroup.index_top, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    nlinarith [Int.natCast_nonneg (X.g - 1)])
  obtain ⟨τ, o'⟩ := u2_dn X.gd.1 h' c pt
  have o : ValuationLiesOverPlace X.v (fx (Qb p) X.T.af ⊤) r W (m.π τ) := ⟨pt, fun a i j => by rw [← m.ov, g1 a i j, o'.2 a (tower_fixedField_top_le X.T _ i) j]⟩
  refine ⟨sc_ex X.gd.1 h o, fun s u => ?_⟩
  obtain ⟨u1, u2, u3⟩ := (uniformizer_iff_isUnif_residue X.gd.1 h o (exists_isUnif_thm _)).1 u
  have u' := (uniformizer_iff_isUnif_residue X.gd.1 h' o' (exists_isUnif_thm _)).2 ⟨tower_fixedField_top_le X.T _ u1, u2, g1 s u1 u2.le ▸ ur τ _ u3⟩
  refine ⟨u', fun s' w => ?_⟩
  obtain ⟨d1, d2, d3⟩ := sc_d X.gd.1 h' gd.1 X.gd.2.2.1 hK' o' u'
  have := (sc_key X.gd.1 h' gd.1 X.gd.2.2.1 hK' o' w d1 d2.le 1).2.2 (by rwa [one_smul])
  rw [pow_one, map_div₀] at this
  exact eq_of_div_eq_one this
theorem sc_of (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (rp : CurvesPositiveChar.ReductionPointsAndForms) (hs : CurvesPositiveChar.HS) (d0 : CurvesPositiveChar.D0) (km : Z.TowerLayersStatement) (tl : GoodReductionTowerFrames.LayersOverTameLayer) (rg : CurvesPositiveChar.DeckGroupsReduce) (u1 : U1) (s1 : S1) : SectionsWithoutCommonZero := by
  intro p _ X ζ z A _ N₀ τ m h g φ O l γ a₀ x V γ1 n cw H
  obtain ⟨⟨k, _, ρ, c⟩, q⟩ := rc p
  obtain ⟨_, _, -⟩ := q k ρ c
  obtain ⟨Y, d, r, K, R, hK, e, G⟩ := exists_reduction_genus_of_good_layer rc rf rp hs d0 km c ⊤ X.gd.2.2.2
  obtain ⟨-, -, -, _, -⟩ := km p X ⊤ _ rfl
  have hv := X.gd.1
  have sm := X.gd.2.2.2.1
  have ky := fun {W V s} o u {a} => sc_key (W := W) (V := V) (s := s) (a := a) hv R sm X.gd.2.2.1 hK o u
  have sc : ∀ n a, X.v a ≤ 1 → GoodReductionTowerFrames.IsSectionOfDegree X ⊤ n a → r a ∈ LL (n • K) := fun n a i j => CurvesPositiveChar.mem_riemannRochSpace_iff_forall_ord_ge.2 fun V =>
    let ⟨W, o⟩ := u2_up hv R X.gd.2.1 V; let ⟨s, u⟩ := sc_ex hv R o; (ky o u j.1 i n).1.1 (j.2 W s o.1 u)
  obtain ⟨t₀, t0⟩ := (hs p k Y d _ e).1
  have one : ∀ i, ∃ (J : ℕ) (Q : ℕ → _ → _ → Prop), (∀ W s, IsSpecialFibrePoint₂ p X.v W → IsParameterAt (fx (Qb p) X.T.af ⊤) W s → W.valuation (m i / X.D s) = 1 → W.valuation (X.D (g i 0) / X.D s) = 1 → ∃ j ≤ J, Q j W s) ∧
      ∀ j, ∀ᶠ B : ℕ in atTop, ∀ᶠ a in atTop, ∀ κ : Qb p, ‖κ‖ ^ p ^ a = (p : ℝ) ^ (-(x + p * B / (p - 1)) : ℝ) → ∃ y, GoodReductionTowerFrames.IsSectionOfDegree X ⊤ (p ^ a) y ∧ (∀ W s, Q j W s → W.valuation (y / X.D s ^ p ^ a) = 1) ∧
        ∀ (J : Type) [Finite J] (s : J → X.P) N (U : OpenSubgroup X.P), FrameAtConjugatePlaces X s N U.toSubgroup → TowerElementBound X ζ s N U.toSubgroup γ (m i) → (∀ j ≤ a, ∀ d ∈ X.TowerInertiaSet X.v, TowerElementBound X ζ s N U.toSubgroup γ (m i * X.T.af d (g i j)) ∧
          (a₀ ≤ j → d ∈ O i → TowerElementBound X ζ s N U.toSubgroup γ (m i * X.T.af d (φ i j)))) → ScaledRootIsLeadingTerm X ζ s N U.toSubgroup κ a y := fun i => by
    obtain ⟨⟨lt, rt, g1, g2, g3, -⟩, nh, hw, f, y, lf⟩ := H i
    obtain ⟨-, m1, m2, -⟩ := id lt
    have gL : g i 0 ∈ fx (Qb p) X.T.af ⊤ := by
      rw [← mul_div_cancel_left₀ (g i 0) (show m i ≠ 0 by rintro o; simp [o] at m1)]; exact div_mem g3.1 m2.1
    have dL := (sm.2.2.2.2 _ gL).1
    have e1 := R.1 _ gL _ m2.1 g1 m1.le
    obtain ⟨r0, r1⟩ := u2_div R dL g2.le m2.1 m1
    have dg : d (r (g i 0)) ≠ 0 := e1.2.2.2 ▸ (u2_div R dL g2.le dL g2).1
    obtain ⟨t, ty⟩ := (hs p k Y ((d (r (g i 0)))⁻¹ • d) (r (g i 0)) (inv_mul_cancel₀ dg)).1
    obtain ⟨J, S⟩ := s1 p k Y d _ e _ t₀ K G t0 hK (r (m i)) (r (g i 0)) (r (h i)) t r0 (u2_div R dL g2.le nh.1 nh.2.1).1 (one_smul ℕ K ▸ sc 1 _ m1.le m2)
      (by rw [← e1.2.1, mul_comm, ← one_smul ℕ K]; exact sc 1 _ (by rwa [map_mul, m1, one_mul]) g3) ty fun V o => by
        obtain ⟨W, w⟩ := u2_up hv R X.gd.2.1 V
        obtain ⟨s, u⟩ := sc_ex hv R w
        exact (w.2 _ nh.1 nh.2.1.le).1 (hw W s w.1 u (pow_one (X.D s) ▸ (ky w u m2.1 m1.le 1).2.2 ⟨r0, by rwa [one_smul]⟩))
    obtain ⟨S1, S2⟩ := S f _ fun _ _ _ => rfl
    refine ⟨J, fun j W s => IsParameterAt (fx (Qb p) X.T.af ⊤) W s ∧ ∃ V, ValuationLiesOverPlace X.v (fx (Qb p) X.T.af ⊤) r W V ∧ ∀ A a : ℕ,
      r (m i) ^ p ^ a * (d (r (g i 0)) / r (m i)) ^ A * PowerSeries.coeff j (t (r (h i))) ^ f ∉ LL (p ^ a • K - Finsupp.single V 1), fun W s pt u a b => ?_, fun j => ?_⟩
    · obtain ⟨V, o⟩ := u2_dn hv R c pt
      rw [← pow_one (X.D s), (ky o u m2.1 m1.le 1).2, one_smul] at a
      rw [← pow_one (X.D s), (ky o u dL g2.le 1).2, one_smul] at b
      exact (S2 V a.2 (e1.2.2.2 ▸ b.2)).imp fun j i => ⟨i.1, u, V, o, i.2⟩
    obtain ⟨w, w1, w2, w3⟩ := R.2.2 (PowerSeries.coeff j (t (r (h i))))
    obtain ⟨b, U⟩ := u1 p X ζ z k ρ c Y d r K R hK _ _ _ γ a₀ _ _ _ _ t j f w w1 lt γ1 rt g1 nh ty w2 w3
    obtain ⟨A₀, U⟩ := eventually_atTop.1 (U.and (S1 j))
    refine eventually_atTop.2 ⟨(A₀ + y + b).toNat, fun B i => ?_⟩
    obtain ⟨A, a1, a2⟩ : ∃ A ≥ A₀, (B : ℤ) = y + A + b := ⟨(B - y - b).toNat, by omega, by omega⟩
    refine ((U A a1).1.and (U A a1).2).mono fun a o κ nκ => ?_
    obtain ⟨u, n1, xm⟩ := o.1 κ (by
      rw [nκ, lf, norm_primitiveRoot_sub_one_pow_eq_rpow (k := 0) (z 1).1, ← Real.rpow_add (one_pos.trans one_lt_prime_cast_real₆), show (B : ℝ) = y + A + b by exact_mod_cast a2]
      congr 1
      push_cast
      ring)
    obtain ⟨⟨y1, y2⟩, y3⟩ := sc_r hv R X.gd.2.1 n1.le ⟨m2.1, m1.le⟩ ⟨div_mem dL m2.1, by simp [g2, m1]⟩ ⟨w1, w2⟩ (p ^ a) A f rfl
    have ρ0 : ρ u ≠ 0 := (c.1 u u n1.le n1.le).2.2.not.2 n1.not_lt
    rw [r1, ← e1.2.2.2, w3] at y3
    have ll := CurvesPositiveChar.mem_riemannRochSpace_iff_forall_ord_ge.1 o.2
    refine ⟨_, ⟨y1, fun W s pt v => ?_⟩, fun W s ⟨v, V, o, nl⟩ => (ky o v y1 y2 _).2.2 ?_, xm⟩
    · obtain ⟨V, o⟩ := u2_dn hv R c pt
      rw [(ky o v y1 y2 _).1, y3, CurvesPositiveChar.OrderAtPlaceBound, ord_smul _ ρ0, smul_eq_zero_iff_right ρ0]
      exact ll V
    · rw [y3, ord_smul _ ρ0, ne_eq, smul_eq_zero_iff_right ρ0]
      by_contra! cn
      refine nl A a (CurvesPositiveChar.mem_riemannRochSpace_iff_forall_ord_ge.2 fun V' => or_iff_not_imp_left.2 fun o => ?_)
      have := (ll V').resolve_left o
      by_cases i : V = V'
      · subst i
        have := cn o
        rw [Finsupp.sub_apply, Finsupp.single_eq_same]
        omega
      · rwa [Finsupp.sub_apply, Finsupp.single_eq_of_ne' i, sub_zero]
  choose J Q q1 q2 using one
  refine (eventually_all.2 fun i : Σ i, Fin (J i + 1) => q2 i.1 i.2).mono fun B b => (eventually_all.2 b).mono fun a b κ nκ => ?_
  choose y y1 y2 y3 using fun i => b i κ nκ
  have tr := fun W => sc_tr (W := W) rc rf rp hs d0 km tl rg n
  refine ⟨(Set.finite_range y).toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.forall_mem_range, Set.exists_range_iff]
  refine ⟨fun i => ⟨tower_fixedField_top_le X.T _ (y1 i).1, fun W s pt u => ?_⟩, fun W s pt u => ?_, fun J _ s N U fv xb i => scaledRootIsLeadingTerm_pow_prime_pow (y3 i J s N U fv (xb _).1 (xb _).2)⟩ <;> obtain ⟨⟨s', u'⟩, t⟩ := tr W pt
  · rw [← W.valuation_le_one_iff, map_div₀, map_pow, ← (t s' u').2 s u, ← map_pow, ← map_div₀, W.valuation_le_one_iff]
    exact (y1 i).2 W s' pt u'
  · obtain ⟨i, a, b⟩ := cw W s' pt u'
    obtain ⟨j, a, b⟩ := q1 i W s' pt u' a b
    exact ⟨⟨i, j, Nat.lt_succ_of_le a⟩, by rw [map_div₀, map_pow, ← (t s' u').2 s u, ← map_pow, ← map_div₀]; exact y2 _ W s' b⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
