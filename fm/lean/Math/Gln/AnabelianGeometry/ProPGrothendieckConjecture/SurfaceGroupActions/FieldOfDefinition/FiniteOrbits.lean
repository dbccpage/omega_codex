import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFalseCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
section
variable {L : Type} [Field L] (τ : RingAut L)
theorem pow_mul_apply_eq_of_pow_apply_eq {n : ℕ} {z : L} (h : (τ ^ n) z = z) (m : ℕ) : (τ ^ (n * m)) z = z := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, RingAut.mul_apply, h, ih]
def finiteOrbitSubfield₂ : Subfield L where
  carrier := {z | ∃ n ≠ 0, (τ ^ n) z = z}
  mul_mem' := fun ⟨n, a, b⟩ ⟨m, c, d⟩ => ⟨n * m, mul_ne_zero a c, by rw [map_mul, pow_mul_apply_eq_of_pow_apply_eq τ b, mul_comm n, pow_mul_apply_eq_of_pow_apply_eq τ d]⟩
  add_mem' := fun ⟨n, a, b⟩ ⟨m, c, d⟩ => ⟨n * m, mul_ne_zero a c, by rw [map_add, pow_mul_apply_eq_of_pow_apply_eq τ b, mul_comm n, pow_mul_apply_eq_of_pow_apply_eq τ d]⟩
  one_mem' := ⟨1, one_ne_zero, map_one _⟩
  zero_mem' := ⟨1, one_ne_zero, map_zero _⟩
  neg_mem' := fun ⟨n, a, b⟩ => ⟨n, a, by rw [map_neg, b]⟩
  inv_mem' := fun _ ⟨n, a, b⟩ => ⟨n, a, by rw [map_inv₀, b]⟩
theorem mem_finiteOrbitSubfield_of_isAlgebraic {F : Type} [Field F] [Algebra F L] (h : ∀ a, algebraMap F L a ∈ finiteOrbitSubfield₂ τ) {z : L} (hz : IsAlgebraic F z) : z ∈ finiteOrbitSubfield₂ τ := by
  obtain ⟨q, q0, hq⟩ := hz
  choose n n0 hn using h
  let N := ∏ i ∈ q.support, n (q.coeff i)
  obtain ⟨a, b, l, e⟩ := (q.rootSet_finite L).exists_lt_map_eq_of_forall_mem (f := fun m : ℕ => (τ ^ (N * m)) z) fun m => (Polynomial.mem_rootSet_of_ne q0).2 (by
    have := congrArg (τ ^ (N * m)) hq
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at this
    rw [← this, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨c, hc⟩ : n (q.coeff i) ∣ N * m := (Finset.dvd_prod_of_mem _ hi).mul_right m
    rw [map_mul, map_pow]
    congr 1
    rw [hc, pow_mul_apply_eq_of_pow_apply_eq τ (hn _)])
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l.le
  refine ⟨N * c, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n0 _) (by omega), (τ ^ (N * a)).injective ?_⟩
  rw [← RingAut.mul_apply, ← pow_add, ← mul_add]
  exact e.symm
theorem mem_finiteOrbitSubfield_of_mem_adjoin {F : Type} [Field F] [Algebra F L] (h : ∀ a, algebraMap F L a ∈ finiteOrbitSubfield₂ τ) {S : Set L} (hS : S ⊆ finiteOrbitSubfield₂ τ) {z : L} (hz : z ∈ adjoin F S) : z ∈ finiteOrbitSubfield₂ τ :=
  (adjoin_le_iff (T := (finiteOrbitSubfield₂ τ).toIntermediateField h)).2 hS hz
end
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω} {x : RationalPoints₂ k t} {O : ValuationSubring Ω} {π : Ω → k} (rs : NodalCurveReduction.IsResidueMap₂ O π) (ry : ∀ y : CoordinateIntegralClosure k t, y.1 ∈ O ∧ π y = x y)
include ry
theorem algebraMap_mem_and_pi_algebraMap_eq (a : k) : algebraMap k Ω a ∈ O ∧ π (algebraMap k Ω a) = a := ⟨(ry (algebraMap k (CoordinateIntegralClosure k t) a)).1, (ry (algebraMap k (CoordinateIntegralClosure k t) a)).2.trans (x.commutes a)⟩
include rs
theorem fieldOfDefinition_mv {s : RingAut Ω} {σ : k → k} (h : ∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) (o : ∀ z, s z ∈ O ↔ z ∈ O) : MovesPointTo₃ s σ x x := fun a b e => by
  have := (residue_eq_iff_valuation_sub_lt_one₃ rs (ry a).1 (algebraMap_mem_and_pi_algebraMap_eq ry (x a)).1).1 ((ry a).2.trans (algebraMap_mem_and_pi_algebraMap_eq ry _).2.symm)
  rw [valuation_lt_one_iff_zero_or_inv_not_mem, ← o, ← map_eq_zero_iff s s.injective, map_inv₀, ← valuation_lt_one_iff_zero_or_inv_not_mem, map_sub, ← e, h, ← residue_eq_iff_valuation_sub_lt_one₃ rs (ry b).1 (algebraMap_mem_and_pi_algebraMap_eq ry _).1, (ry b).2, (algebraMap_mem_and_pi_algebraMap_eq ry _).2] at this
  exact this
variable [CharZero k] [IsAlgClosed k] [CharZero Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem hasLocallyActedCurve_of_reduction (rc : ∀ C : Finset Ω, ∃ c : Finset k, ∀ σ : k ≃+* k, (∀ a ∈ c, σ a = a) →
      ∃ s : RingAut Ω, (∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) ∧ (∀ i, s (t i) = t i) ∧ (∀ z ∈ C, s z = z) ∧ ∀ z, s z ∈ O ↔ z ∈ O)
    {ρ : RingAut k → MulAut Y.Q → Prop} {T : BranchedGaloisCover Ω Y.Q} {B : Finset T.KK} {C : Finset Ω} (gB : adjoin Ω B = fx Ω T.af ⊤) (H : ∀ s κ, Up x ρ s κ → (∀ z ∈ C, s z = z) → ∃ τ, T.LiesOverWithActionFixing s τ κ B)
    {y : T.KK} (hy : y ∈ fx Ω T.af ⊤) {R : ValuationSubring T.KK} (gs : LiesOverGaussPoint O y R) (uq : ∀ R', LiesOverGaussPoint O y R' → ((∀ d, PreservesValuationSubring₃ (T.af d) R') ↔ R' = R)) (U : BranchedGaloisCover k Y.Q) (r : T.KK → U.KK) (rr : NodalCurveReduction.IsResidueMap₂ R r)
    (rk : ∀ a ∈ O, r (algebraMap Ω _ a) = algebraMap k _ (π a)) (f0 : U.IsFreeOnPlacesWithGenus Y.g) (ra : ∀ d, ∀ z ∈ R, r (T.af d z) = U.af d (r z)) : HasLocallyActedCurve Y k ρ := by
  classical
  have : CharZero U.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
  have kd := (uq R gs).2 rfl
  obtain ⟨B0, g0, -⟩ := liftsDifferByInner_holds p k Y.Q (tp Y.a) (tp Y.b) U
  have lf : ∀ b : B0, ∃ w ∈ R, r w = b ∧ w ∈ adjoin Ω (B : Set T.KK) := fun b => by
    obtain ⟨z, z1, z2⟩ := rr.sur b
    obtain ⟨w, w1, w2, w3⟩ := exists_fixed_lift_of_fixed_residue T.lin.2 rr ⊤ z fun d _ => ⟨(kd d z).2 z1, by rw [ra d z z1, z2, (tower_mem_fixedField_top_iff U _).1 (g0 ▸ subset_adjoin _ _ b.2) d]⟩
    exact ⟨w, w1, w2.trans z2, gB.ge ((tower_mem_fixedField_top_iff T w).2 fun d => w3 d trivial)⟩
  choose l l1 l2 l3 using lf
  choose f hf using fun b => exists_finset_fixing_of_mem_adjoin _ (l3 b)
  obtain ⟨g, hg⟩ := exists_finset_fixing_of_mem_adjoin _ (gB.ge hy)
  obtain ⟨c, hc⟩ := rc (C ∪ (g ∪ Finset.univ.biUnion f))
  refine ⟨U, B0, c, f0, g0, fun σ κ h2 h1 => ?_⟩
  obtain ⟨s, s1, s0, s2, s3⟩ := hc σ h1
  obtain ⟨τ, o⟩ := H s κ ⟨σ, h2, s1, s0, fieldOfDefinition_mv rs ry s1 s3⟩ fun z m => s2 z (Finset.mem_union_left _ m)
  have fx : ∀ a ∈ g ∪ Finset.univ.biUnion f, τ (algebraMap Ω _ a) = algebraMap Ω _ a := fun a m => (o.1 a).trans (congrArg _ (s2 a (Finset.mem_union_right _ m)))
  have k2 : PreservesValuationSubring₃ τ R := fun z => SetLike.ext_iff.1 ((uq _ (CurveFamilyReduction.gs_comap_of_fixed τ s o.1 s3 (hg τ.toRingHom (fun a m => fx a (Finset.mem_union_left _ m)) o.2.2) gs)).1 fun d z => by
    change τ (T.af d z) ∈ R ↔ τ z ∈ R
    rw [o.2.1, kd]) z
  have pc := algebraMap_mem_and_pi_algebraMap_eq ry
  obtain ⟨τ0, t0⟩ := exists_residue_ringAut_of_preserves rr τ k2
  refine ⟨τ0, fun a => ?_, fun d w => ?_, fun b m => ?_⟩
  · have := t0 _ ((gs.1 _).2 (pc a).1)
    rwa [o.1, s1, rk _ (pc _).1, rk _ (pc _).1, (pc _).2, (pc _).2] at this
  · obtain ⟨z, m, rfl⟩ := rr.sur w
    rw [← ra d z m, t0 _ ((kd d z).2 m), t0 _ m, o.2.1, ra _ _ ((k2 z).2 m)]
  · have := t0 _ (l1 ⟨b, m⟩)
    rwa [show τ (l ⟨b, m⟩) = _ from hf _ τ.toRingHom (fun a h => fx a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, h⟩))) o.2.2, l2] at this
end
theorem goodReductionAtPoint_zero : GoodReductionAtPoint 0 := by
  classical
  rintro k Ω _ _ _ _ _ _ _ t tb p _ Y y ρ h1 ⟨T, B, C, fl, gB, H⟩
  obtain ⟨x, D, x1, -, -, -, x2⟩ := smallDegreeCoordinate_holds Ω _ Y.g ∅ fl.1 Set.finite_empty
  have E := openImage_eo_holds p Y Ω T fl x (insert 0 D) ⟨x1, fun P u n l z m => (x2 P u (fun i => n (Finset.mem_insert_of_mem i)) l).2.2 z m⟩
  obtain ⟨O, π, rs, ry, rc⟩ := oneFibre_LX_holds k Ω _ t (CoordinateIntegralClosure k t).toSubring y.toRingHom tb.1 tb.isAlgebraic_field (fun _ => Iff.rfl) fun z a e => (congrArg y (Subtype.ext e)).trans (y.commutes a)
  replace ry : ∀ a : CoordinateIntegralClosure k t, a.1 ∈ O ∧ π a = y a := ry
  have : Algebra.IsAlgebraic k Ω := tb.isEmpty_iff_isAlgebraic.1 inferInstance
  have su := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Ω)).2
  obtain ⟨R, U, r, uq, rr, rk, f0, ra⟩ := openImage_gt_holds p Y Ω T fl k O π x rs x.2 _ E (su.forall.2 fun a _ => (algebraMap_mem_and_pi_algebraMap_eq ry a).1) fun a _ b _ e => by
    obtain ⟨a, rfl⟩ := su a
    obtain ⟨b, rfl⟩ := su b
    rw [(algebraMap_mem_and_pi_algebraMap_eq ry a).2, (algebraMap_mem_and_pi_algebraMap_eq ry b).2] at e
    rw [e]
  exact hasLocallyActedCurve_of_reduction rs ry rc gB H x.2 ((uq R).2 rfl) (fun R' g => ⟨fun _ => (uq R').1 g, fun e d => e ▸ kp_of_unique_gs (T.af d) id (T.lin.1 d) (fun _ => Iff.rfl) ((tower_mem_fixedField_top_iff T _).1 x.2 d) uq⟩) U r rr rk f0 ra
theorem goodReductionAtPoint_one (dk : DK) : GoodReductionAtPoint 1 := by
  classical
  rintro k Ω _ _ _ _ _ _ _ t tb p _ Y y ρ h1 ⟨T, B, C, fl, gB, H⟩
  obtain ⟨x, D, x1, -, -, -, x2⟩ := smallDegreeCoordinate_holds Ω _ Y.g ∅ fl.1 Set.finite_empty
  have E := openImage_eo_holds p Y Ω T fl x (insert 0 D) ⟨x1, fun P u n l z m => (x2 P u (fun i => n (Finset.mem_insert_of_mem i)) l).2.2 z m⟩
  obtain ⟨O, π, rs, ry, rc⟩ := oneFibre_LX_holds k Ω _ t (CoordinateIntegralClosure k t).toSubring y.toRingHom tb.1 tb.isAlgebraic_field (fun _ => Iff.rfl) fun z a e => (congrArg y (Subtype.ext e)).trans (y.commutes a)
  replace ry : ∀ a : CoordinateIntegralClosure k t, a.1 ∈ O ∧ π a = y a := ry
  obtain ⟨𝒯, tk⟩ := NodalCurveReduction.discTreeStatement_holds Ω k O _ rs (insert 0 D) (Finset.insert_nonempty _ _)
  obtain ⟨s, ν, k1, k2, k3⟩ := dk k Ω t tb O π (insert (t 0) C) rs (algebraMap_mem_and_pi_algebraMap_eq ry)
  have st : ∀ i, s (t i) = t i := fun i => Subsingleton.elim 0 i ▸ k3 _ (Finset.mem_insert_self _ _)
  obtain ⟨τ, o⟩ := H s 1 ⟨1, h1, k2, st, fieldOfDefinition_mv rs ry k2 fun z => by rw [← O.valuation_le_one_iff, k1.ine.2, O.valuation_le_one_iff]⟩ fun z m => k3 z (Finset.mem_insert_of_mem m)
  have c1 : ∀ a, algebraMap Ω T.KK a ∈ finiteOrbitSubfield₂ τ := fun a => by
    obtain ⟨n, n0, e⟩ := mem_finiteOrbitSubfield_of_isAlgebraic s (fun b => mem_finiteOrbitSubfield_of_mem_adjoin s (fun c => ⟨1, one_ne_zero, k2 c⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨1, one_ne_zero, st i⟩) b.2) (tb.isAlgebraic_field.isAlgebraic a)
    have : ∀ n : ℕ, (τ ^ n) (algebraMap Ω T.KK a) = algebraMap Ω _ ((s ^ n) a) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih, o.1]
    exact ⟨n, n0, by rw [this, e]⟩
  obtain ⟨w, w1, -, w2⟩ := (finiteOrbitsTranscendenceOne_holds Ω Y.Q T.KK T.af T.lin).2.2 _ fl.1
  have lf : CurveFamilyReduction.HasFiniteOrbits₂ τ := fun z => mem_finiteOrbitSubfield_of_isAlgebraic τ (fun b => mem_finiteOrbitSubfield_of_mem_adjoin τ c1 (Set.singleton_subset_iff.2 (mem_finiteOrbitSubfield_of_mem_adjoin τ c1 (fun u m => ⟨1, one_ne_zero, o.2.2 u m⟩) (gB.ge w1))) b.2) (w2.isAlgebraic z)
  obtain ⟨j, R, g, u, U, r, rr, rk, f0, ra, -⟩ := CurveFamilyReduction.specialisation_holds p Y Ω T fl k O _ x rs x.2 𝒯 _ tk E (CurveFamilyReduction.commutingBaseInertia_holds p Y Ω T fl k O _ x rs x.2 𝒯 _ tk E s ν τ k1 ⟨o.1, o.2.1, by simp⟩ lf)
  exact hasLocallyActedCurve_of_reduction rs ry rc gB H (div_mem (sub_mem x.2 (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)) g u U r rr rk f0 ra
theorem fl_of_py_of_fl_one (py : PointFactorisation) (f1 : GoodReductionAtPoint 1) (d : ℕ) : GoodReductionAtPoint d := by
  induction d with
  | zero => exact goodReductionAtPoint_zero
  | succ d ih =>
    rintro k Ω _ _ _ _ _ _ _ t tb p _ Y x ρ h1 ⟨T, B, C, fl, gB, H⟩
    obtain ⟨L, u, y, z, _, e, b1, b2, c⟩ := py d k Ω t tb x
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    refine ih k L u b1 p Y z ρ h1 (f1 L Ω _ b2 p Y y _ ⟨1, h1, fun _ => rfl, fun _ => rfl, fun a b e => congrArg z (Subtype.ext e)⟩ ⟨T, B, C, fl, gB, ?_⟩)
    rintro s κ ⟨σ, ⟨σ₀, r, a1, a2, a3⟩, a4, a5, a6⟩
    refine H s κ ⟨σ₀, r, fun a => (a4 (algebraMap k L a)).trans (congrArg _ (a1 a)), Fin.cases (a5 0) fun i => ?_, fun a a' h => ?_⟩
    swap
    · rw [← e]; exact (a4 (u i)).trans (congrArg _ (a2 i))
    · obtain ⟨b, c1, e1, e2, e3⟩ := c a
      obtain ⟨b', c2, g1, g2, g3⟩ := c a'
      rw [e3, g3]
      exact a3 c1 c2 (by rw [g2, e2]; exact a6 b b' (by rw [g1, e1, h]))
end ProPGrothendieck.OpenSubgroupCriterionFalseCase
