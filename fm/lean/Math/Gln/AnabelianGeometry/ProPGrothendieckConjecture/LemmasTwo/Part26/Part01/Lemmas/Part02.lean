import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL IsRiemannGenus)
theorem effectiveDegree_of' (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (rC : CurvesPositiveChar.ReductionBasicStatement) (vb : CurvesPositiveChar.RatiosAndCoordinates) (zp : CurvesPositiveChar.ZeroOfOrderPrimeToP) : EF' := by
  rintro p hp X ζ V z n k _ ρ rc Λ _ _ vl rfl rfl
  obtain ⟨_, _, -⟩ := (rC p).2 k ρ rc
  obtain ⟨Y, d, r, t, K, R, dx, ht, hK, gY, -⟩ := v3_red km tl z n rc (le_refl V.toSubgroup)
  obtain ⟨-, -, gn, ga, -⟩ := km p X V.toOpenSubgroup _ rfl
  have gd := ((tl p X ζ V z n).2 _ le_rfl).1
  obtain ⟨dn, up, key, sc⟩ := points_parameters_and_sections_of_reduction p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn ga X.gd.2.2.1 gd k ρ Y d r K rc R hK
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
  obtain ⟨_, a', m0, Q, hQ⟩ := zp p k Y d _ dx _ t K gY ht hK (hp.out.two_le.lt_of_ne' X.odd) (let ⟨_, _, o⟩ := X.sq.2 V.toOpenSubgroup p hp.out; o.1) M va
  obtain ⟨m, a, rfl⟩ := hM.le a'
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
