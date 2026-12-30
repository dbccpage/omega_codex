import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL IsRiemannGenus)
theorem div_mem_place_iff_ord_reduction {p : ℕ} [Fact p.Prime] {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra (Qb p) F] {Y : CurvesPositiveChar.Fn k} {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k}
    {d : Derivation k Y.F Y.F} {r : F → Y.F} (h : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) {W : ValuationSubring F} {V : Place k Y.F} (o : CurvesPositiveChar.ValuationLiesOverPlace v L r W V) {a b : F} (m : a ∈ L) (l : v a ≤ 1) (n : b ∈ L) (e : v b = 1) :
    (a / b ∈ W ↔ CurvesPositiveChar.OrderAtPlaceBound V (ord V (r b)) (r a)) ∧ (W.valuation (a / b) = 1 ↔ r a ≠ 0 ∧ ord V (r a) = ord V (r b)) := by
  obtain ⟨c1, c0, c2⟩ := CurvesPositiveChar.abs_div_le_one_and_residue_div h m l n e
  rw [eq_iff_le_not_lt, W.valuation_le_one_iff, CurvesPositiveChar.valuation_lt_one_iff_valuation_residue_lt_one h o (div_mem m n) c1, o.2 _ (div_mem m n) c1, c2, C.mem_iff_ord, C.val_lt_one_iff, CurvesPositiveChar.OrderAtPlaceBound]
  by_cases z : r a = 0
  · simp [z, C.ord_zero]
  rw [C.ord_div V z c0]
  simp only [z, c0, div_eq_zero_iff, or_self, false_or, ne_eq, not_false_eq_true, true_and]
  omega
theorem points_parameters_and_sections_of_reduction : CurvesPositiveChar.ForallCurveWithReductionData fun p _ _ _ k _ _ _ _ v D L _ _ Y _ r K => (∀ W, IsSpecialFibrePoint₂ p v W → ∃ V : Place k Y.F, CurvesPositiveChar.ValuationLiesOverPlace v L r W V) ∧ (∀ V : Place k Y.F, ∃ W s, CurvesPositiveChar.ValuationLiesOverPlace v L r W V ∧ IsParameterAt L W s) ∧
    (∀ W (V : Place k Y.F) s, CurvesPositiveChar.ValuationLiesOverPlace v L r W V → IsParameterAt L W s → v s = 1 ∧ IsUnif V (r s) ∧ ∀ n : ℕ, D s ^ n ∈ L ∧ v (D s ^ n) = 1 ∧ ord V (r (D s ^ n)) = -(n • K) V) ∧
    ∀ (n : ℕ) h, h ∈ L → ((∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → h / D s ^ n ∈ W) ↔ v h ≤ 1 ∧ r h ∈ LL (n • K)) := by
  intro p _ F _ _ v D L p2 hv hc g x gn ga dx gd k _ _ ρ Y d r K c h hK
  obtain ⟨dn, up, -⟩ := CurvesPositiveChar.reductionPointsAndForms_holds p F v D L p2 hv hc g x gn ga dx gd k ρ Y d r K c h hK
  obtain ⟨-, ch⟩ := CurvesPositiveChar.d0_chart p F v D L p2 hv hc g x gn ga dx gd
  have H : ∀ W, IsSpecialFibrePoint₂ p v W → (∃ s, IsParameterAt L W s) ∧ ∀ s, IsParameterAt L W s → v s = 1 := fun W pt => by
    obtain ⟨y, e, hy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W := (W.mem_or_inv_mem x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
    exact ⟨((ch y e).2 W pt hy).par.imp fun _ o => o.2, fun s => ((ch y e).2 W pt hy).un1⟩
  have up' : ∀ V : Place k Y.F, ∃ W s, CurvesPositiveChar.ValuationLiesOverPlace v L r W V ∧ IsParameterAt L W s := fun V => let ⟨W, o⟩ := up V; let ⟨s, u⟩ := (H W o.1).1; ⟨W, s, o, u⟩
  have key : ∀ W (V : Place k Y.F) s, CurvesPositiveChar.ValuationLiesOverPlace v L r W V → IsParameterAt L W s → v s = 1 ∧ IsUnif V (r s) ∧ ∀ n : ℕ, D s ^ n ∈ L ∧ v (D s ^ n) = 1 ∧ ord V (r (D s ^ n)) = -(n • K) V := fun W V s o u => by
    have e := (H W o.1).2 s u
    have i := CurvesPositiveChar.isUnif_residue_of_uniformizer h o u e
    obtain ⟨m, l⟩ := gd.1.2.2.2.2 s u.1
    rw [dx, map_one, mul_one, e] at l
    have t := (h.1 s u.1 s u.1 e.le e.le).2.2.2
    have e' := l.eq_of_not_lt fun z => (hK V _ i).1 (t.trans ((CurvesPositiveChar.residue_map_eq_zero_iff_lt_one h m l).2 z))
    exact ⟨e, i, fun n => ⟨pow_mem m n, by rw [map_pow, e', one_pow], by rw [residueMap_pow h m l, C.ord_pow, ← t, Finsupp.smul_apply, (hK V _ i).2]; simp⟩⟩
  refine ⟨dn, up', key, fun n ξ m => ⟨fun o => ?_, fun o W s pt u => ?_⟩⟩
  · have t : ∀ V : Place k Y.F, v ξ ≤ 1 ∧ CurvesPositiveChar.OrderAtPlaceBound V (-(n • K) V) (r ξ) := fun V => by
      obtain ⟨W, s, w, u⟩ := up' V
      obtain ⟨e0, e, f⟩ := (key W V s w u).2.2 n
      have a := w.1.1 _ (o W s w.1 u)
      rw [map_div₀, e, div_one] at a
      exact ⟨a, f ▸ (div_mem_place_iff_ord_reduction h w m a e0 e).1.1 (o W s w.1 u)⟩
    exact ⟨C.exists_place.elim fun V => (t V).1, CurvesPositiveChar.mem_riemannRochSpace_iff_forall_ord_ge.2 fun V => (t V).2⟩
  · obtain ⟨V, w⟩ := dn W pt
    obtain ⟨e0, e, f⟩ := (key W V s w u).2.2 n
    exact (div_mem_place_iff_ord_reduction h w m o.1 e0 e).1.2 (f ▸ CurvesPositiveChar.mem_riemannRochSpace_iff_forall_ord_ge.1 o.2 V)
theorem deg_form_eq_two_mul_genus_sub_two (rk : CurvesPositiveChar.RiemannRochWithForms) : CurvesPositiveChar.A1 fun _ g _ _ _ _ _ _ K => deg K = 2 * g - 2 := fun p _ k _ _ _ Y d x dx g t K a b c => by
  have e0 := rk p k Y d x dx g t K a b c 0
  have e1 := rk p k Y d x dx g t K a b c K
  rw [sub_zero, C.deg_zero] at e0
  rw [sub_self] at e1
  omega
theorem logForm_mem_fixedField_of_primitiveRoot {p : ℕ} [Fact p.Prime] {X : Fr p} {ζ : Qb p} {H : Subgroup X.P} {E : H → ℤ_[p]} {ξ : X.T.KK} (sm : IsSmoothWithCoordinate X.v X.D (fx (Qb p) X.T.af H) X.x) (z : IsPrimitiveRoot ζ p) (l : IsFormOfClassModP X ζ H E ξ) :
    ξ ∈ fx (Qb p) X.T.af H ∧ X.v ξ ≤ 1 := by
  obtain ⟨y, y0, y1, a, rfl⟩ := exists_unit_root_eq_prime_mul_logDeriv l
  have m := pow_prime_mem_fixedField_of_eigenvector z a
  have k1 : X.v (y ^ p) = 1 := by rw [map_pow, y1, one_pow]
  exact ⟨prime_mul_logDeriv_eq_logDeriv_pow y0 ▸ div_mem (sm.2.2.2.2 _ m).1 m, by rw [prime_mul_logDeriv_eq_logDeriv_pow y0, map_div₀, k1, div_one, ← k1]; exact valuation_derivation_le_of_mem_fixedField sm m⟩
theorem EF_of_KM_TL_RC_RK_VB (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (_ : LayerLevelsStatement) (rC : CurvesPositiveChar.ReductionBasicStatement) (_ : CurvesPositiveChar.ReductionExists) (_ : CurvesPositiveChar.HS) (rk : CurvesPositiveChar.RiemannRochWithForms) (_ : CurvesPositiveChar.ReductionPointsAndForms) (_ : CurvesPositiveChar.ReductionDivisorsAndGenus) (_ : CurvesPositiveChar.DeckGroupsReduce) (vb : CurvesPositiveChar.RatiosAndCoordinates) : PointFormsAndSystems := by
  rintro p hp X ζ V z n k _ ρ rc pg Λ _ _ vl rfl rfl
  obtain ⟨_, _, -⟩ := (rC p).2 k ρ rc
  obtain ⟨Y, d, r, t, K, R, dx, ht, hK, gY, -⟩ := v3_red km tl z n rc (le_refl V.toSubgroup)
  obtain ⟨-, -, gn, ga, -⟩ := km p X V.toOpenSubgroup _ rfl
  have gd := ((tl p X ζ V z n).2 _ le_rfl).1
  obtain ⟨dn, up, key, sc⟩ := points_parameters_and_sections_of_reduction p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn ga X.gd.2.2.1 gd k ρ Y d r K rc R hK
  have dg := deg_form_eq_two_mul_genus_sub_two rk p k Y d _ dx _ t K gY ht hK
  obtain ⟨M, hM, va⟩ := vl Y d r K R hK
  have le : ∀ m ∈ LatticeFormSet X ζ V.toSubgroup Λ, m ∈ fx (Qb p) X.T.af V.toSubgroup ∧ X.v m ≤ 1 := fun m ⟨_, _, l⟩ => logForm_mem_fixedField_of_primitiveRoot gd.1 z l
  have ll : ∀ m ∈ LatticeFormSet X ζ V.toSubgroup Λ, r m ∈ LL K := fun m a => (va.1 (hM.ge ⟨m, a, rfl⟩)).1
  have vb' : ∀ P Q, ∃ m ∈ LatticeFormSet X ζ V.toSubgroup Λ, ∃ m' ∈ LatticeFormSet X ζ V.toSubgroup Λ, ∃ c, r m ≠ 0 ∧ ord P (r m) = -K P ∧ ord Q (r m) = -K Q ∧ IsUnif P (r m' / r m - algebraMap k _ c) := fun P Q => by
    obtain ⟨_, a', _, b', c, e1, e2, e3⟩ := (vb p k Y d _ dx _ t K gY ht hK M va).2.2 P Q
    obtain ⟨m, a, rfl⟩ := hM.le a'
    obtain ⟨m', b, rfl⟩ := hM.le b'
    refine ⟨m, a, m', b, c, fun e => ?_, e1, e2, e3⟩
    have := C.ord_unif P e3
    rw [e, div_zero, zero_sub, C.ord_neg, C.ord_const] at this
    omega
  refine ⟨fun m a => ⟨(le m a).1, (sc 1 m (le m a).1).2 ⟨(le m a).2, (one_smul ℕ K).symm ▸ ll m a⟩⟩, ?_⟩
  obtain ⟨P₀⟩ : Nonempty (Place k Y.F) := C.exists_place
  obtain ⟨m, a, -, -, -, m0, -⟩ := vb' P₀ P₀
  obtain ⟨Q, hQ⟩ : ∃ Q, ¬ (p : ℤ) ∣ (C.dv k (r m) + K) Q := not_forall.1 fun e => by
    have : (p : ℤ) ∣ deg (C.dv k (r m) + K) := Finset.dvd_sum fun Q _ => e Q
    rw [C.deg_add, C.deg_principal_divisor_eq_zero₃, dg, show (0 : ℤ) + (2 * (V.toSubgroup.index * (X.g - 1) + 1 : ℕ) - 2) = (2 * (V.toSubgroup.index * (X.g - 1)) : ℕ) by omega, Int.natCast_dvd_natCast, hp.out.dvd_mul, hp.out.dvd_mul] at this
    exact this.elim (fun b => X.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 b)) fun b => b.elim n pg
  rw [Finsupp.add_apply, C.principalDivisor_apply₂] at hQ
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ord Q (r m) + K Q by have := (ll m a).resolve_left m0 Q; omega)
  obtain ⟨W, s, o, u⟩ := up Q
  obtain ⟨s1, s2, s3⟩ := key W Q s o u
  obtain ⟨s3, s4, s5⟩ := s3 1
  rw [pow_one] at s3 s4 s5
  rw [one_smul] at s5
  have s6 : X.v (s ^ N) = 1 := by rw [map_pow, s1, one_pow]
  refine ⟨W, s, N, o.1, u, fun b => hQ (hN ▸ Int.natCast_dvd_natCast.2 b), ⟨m, a, ?_⟩, fun W' s' pt u' => ?_⟩
  · have := (div_mem_place_iff_ord_reduction R o (le m a).1 (le m a).2 (mul_mem s3 (pow_mem u.1 N)) (by rw [map_mul, s4, s6, mul_one])).2.2 ⟨m0, by
      rw [residueMap_mul R s3 (pow_mem u.1 N) s4.le s6.le, residueMap_pow R u.1 s1.le, C.ord_mul Q (mt (residueMap_eq_zero_iff R s3 s4.le).1 s4.not_lt) (pow_ne_zero _ s2.1), s5, C.ord_pow, C.ord_unif Q s2]
      omega⟩
    rw [← div_div, map_div₀, map_pow] at this
    exact eq_of_div_eq_one this
  · obtain ⟨P, o'⟩ := dn W' pt
    obtain ⟨t3, t4, t5⟩ := (key W' P s' o' u').2.2 1
    rw [pow_one] at t3 t4 t5
    rw [one_smul] at t5
    obtain ⟨m, a, m', b, c, e0, e1, e2, e3⟩ := vb' P Q
    have m1 := (le m a).2.eq_of_not_lt (mt (residueMap_eq_zero_iff R (le m a).1 (le m a).2).2 e0)
    obtain ⟨c1, -, c2⟩ := CurvesPositiveChar.abs_div_le_one_and_residue_div R (le m' b).1 (le m' b).2 (le m a).1 m1
    have q := div_mem (le m' b).1 (le m a).1
    have e4 := hK P _ e3
    rw [map_sub, d.map_algebraMap, sub_zero, ← c2, (R.1 _ q _ q c1 c1).2.2.2] at e4
    exact ⟨m, a, m', b, (div_mem_place_iff_ord_reduction R o (le m a).1 (le m a).2 s3 s4).2.2 ⟨e0, e2.trans s5.symm⟩, (div_mem_place_iff_ord_reduction R o' (le m a).1 (le m a).2 t3 t4).2.2 ⟨e0, e1.trans t5.symm⟩,
      (div_mem_place_iff_ord_reduction R o' (gd.1.2.2.2.2 _ q).1 ((valuation_derivation_le_of_mem_fixedField gd.1 q).trans c1) t3 t4).2.2 ⟨e4.1, by rw [t5, e4.2, neg_neg]⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
