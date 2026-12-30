import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Finset
open AbsoluteGrothendieck.L0 (Qb)
theorem sh_bd {k K F : Type} [CommRing k] [Field K] [Field F] [Algebra k F] [Algebra K F] [IsGalois K F] (E : IntermediateField K F) [FiniteDimensional K E]
    {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (hσ : ∀ (σ : F ≃ₐ[K] F) a, v (σ a) = v a) (D : Derivation k F F)
    (hD : ∀ t : K, v (D (algebraMap _ _ t)) ≤ v (algebraMap _ _ t)) : ∃ C, ∀ a ∈ E, v (D a) ≤ C * v a := by
  classical
  have tr : ∀ a : E, v (algebraMap K F (Algebra.trace K E a)) ≤ v a := fun a => by
    have e : minpoly K a = minpoly K a.1 := IntermediateField.minpoly_eq a
    rw [trace_eq_sum_roots (F := F) (e ▸ Normal.splits inferInstance a.1), e]
    refine (na.nsmul_le (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (refine Measurable.aemeasurable ?_; first | exact measurable_mul_const _ | exact measurable_const_mul _ | apply MeasurableEquiv.measurable | apply Homeomorph.measurable | (apply Continuous.measurable; solve_by_elim)))).trans (Multiset.sum_induction (fun y => v y ≤ v a.1) _ (fun _ _ x y => (na _ _).trans (max_le x y)) (by simp) fun y m => ?_)
    obtain ⟨σ, o⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic a.1) (Polynomial.mem_aroots.1 m).2
    rw [← o, hσ]
  let b := Module.finBasis K E
  refine ⟨∑ i, v (b i) * (v (D (b.traceDual i)) + v (b.traceDual i)), fun a m => ?_⟩
  have e : a = ∑ i, algebraMap K F (Algebra.trace K E (⟨a, m⟩ * b i)) * b.traceDual i := by
    have := congrArg Subtype.val (b.traceDual.sum_repr ⟨a, m⟩)
    simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at this
    exact this.symm
  conv_lhs => rw [e, map_sum]
  rw [sum_mul]
  refine (v.sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have t := tr (⟨a, m⟩ * b i)
  have t' := (hD _).trans t
  rw [MulMemClass.coe_mul, v.map_mul] at t t'
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine (v.add_le _ _).trans ?_
  rw [v.map_mul, v.map_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right t (v.nonneg _)) (mul_le_mul_of_nonneg_left t' (v.nonneg _))).trans_eq ?_
  ring
theorem sh_ext {R S K : Type} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] (f : R →+* K) :
    ∃ g : S →+* K, ∀ r, g (algebraMap R S r) = f r := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, _, _⟩ := Ideal.nonempty_primesOver (S := S) (RingHom.ker f)
  let _ : Algebra (R ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) K := Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Algebra.IsAlgebraic (R ⧸ RingHom.ker f) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) (S ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let g : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker f] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => g.commutes (Ideal.Quotient.mk _ r)⟩
theorem sh_fac {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p : ℝ) ^ n)⁻¹ ≤ ‖(n.factorial : ℂ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast,
    zpow_neg, zpow_natCast]
  have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this (padicValNat_factorial_le p n))
theorem sh_term {K : Type} [NormedField K] {t c : K} {ρ w : ℝ} {n : ℕ} (r : 0 < ρ) (h : ‖t‖ * ρ ^ n ≤ w) : ‖t * c ^ n‖ ≤ w * (‖c‖ / ρ) ^ n := by
  rw [norm_mul, norm_pow, show ‖t‖ * ‖c‖ ^ n = ‖t‖ * ρ ^ n * (‖c‖ / ρ) ^ n by rw [div_pow]; field_simp]
  exact mul_le_mul_of_nonneg_right h (by positivity)
theorem sh_tay {B K : Type} [CommRing B] [NormedField K] [CompleteSpace K] [CharZero K] (d : B →+ B) (le : ∀ a b, d (a * b) = a * d b + d a * b) (z : B →+* K) (w : B → ℝ)
    {ρ : ℝ} (h : ∀ a n, ‖z (d^[n] a) / n.factorial‖ * ρ ^ n ≤ w a) {c : K} (hc : ‖c‖ < ρ) :
    ∃ f : B →+* K, ∀ a, HasSum (fun n => z (d^[n] a) / n.factorial * c ^ n) (f a) ∧ (d (d a) = 0 → f a = z a + z (d a) * c) := by
  have r := (norm_nonneg c).trans_lt hc
  have su : ∀ a, Summable fun n => ‖z (d^[n] a) / n.factorial * c ^ n‖ := fun a => .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => sh_term r (h a n))
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one r).2 hc)).mul_left _)
  have two : ∀ a, d (d a) = 0 → ∑' n, z (d^[n] a) / n.factorial * c ^ n = z a + z (d a) * c := fun a e => by
    rw [tsum_eq_sum (s := range 2) fun n o => ?_]
    · simp [sum_range_succ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt mem_range.2 o))
    simp [Function.iterate_succ_apply, e, iterate_map_zero]
  have d1 : d 1 = 0 := by simpa using le 1 1
  have it : ∀ n a b, d^[n] (a * b) = ∑ i ∈ antidiagonal n, n.choose i.1 • (d^[i.1] a * d^[i.2] b) := fun n a b => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_antidiagonal_choose_succ_nsmul (fun i j => d^[i] a * d^[j] b) n]
      simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, le, smul_add, sum_add_distrib, add_right_inj]
      exact sum_congr rfl fun i m => by rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 m).symm]
  refine ⟨{ toFun := fun a => ∑' n, z (d^[n] a) / n.factorial * c ^ n
            map_one' := by rw [two 1 (by simp [d1])]; simp [d1]
            map_zero' := by rw [two 0 (by simp)]; simp
            map_add' := fun a b => by
              rw [← (su a).of_norm.tsum_add (su b).of_norm]
              exact tsum_congr fun n => by rw [iterate_map_add, map_add]; ring
            map_mul' := fun a b => by
              rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (su a) (su b)]
              refine tsum_congr fun n => ?_
              rw [it, map_sum, sum_div, sum_mul]
              refine sum_congr rfl fun ⟨i, j⟩ m => ?_
              obtain rfl : i + j = n := mem_antidiagonal.1 m
              have := fun n : ℕ => (Nat.cast_ne_zero (R := K)).2 n.factorial_ne_zero
              have a1 := this i
              have a2 := this j
              have a3 := this (i + j)
              rw [map_nsmul, map_mul, nsmul_eq_mul, Nat.cast_add_choose]
              field_simp
              ring }, fun a => ⟨(su a).of_norm.hasSum, two a⟩⟩
theorem sh_of (ds : ResidueDiscLemma) (pt : DiscPointsLemma) : SheetsOfOneRadius₂ := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx d1 ζ O gd iv hζ W s co
  classical
  obtain ⟨p1, p2, p3, p4⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx d1 ζ O gd iv hζ W s co
  have lr : ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, a ∈ DiscRegularFunctions₂ T x W := fun a m => ⟨1, one_ne_zero, by
    rw [one_smul]; exact isIntegral_algebraMap (A := T.KK) (x := (⟨a, Subring.subset_closure m⟩ : Subring.closure _))⟩
  have cs : ∀ c : Qb p, algebraMap _ T.KK c ∈ DiscRegularFunctions₂ T x W := fun c => by
    rcases eq_or_ne c 0 with rfl | o
    · exact ⟨1, one_ne_zero, by rw [map_zero, smul_zero]; exact isIntegral_zero⟩
    · exact ⟨c⁻¹, inv_ne_zero o, by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ o, map_one]; exact isIntegral_one⟩
  have s0 : D s ≠ 0 := fun e => by
    obtain ⟨A, t, φ, hA, -, -, q, -⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx d1 ⊤ gd).2 W co.1
    replace hA : ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, a ∈ A := fun a m => hA.ge m
    have x0 : x ≠ 0 := by rintro rfl; simp at d1
    have t0 : D t ≠ 0 := fun o => by
      obtain ⟨y, m, u, -⟩ := co.2.1
      obtain ⟨-, -, -, a, k, -⟩ := q ⟨y, hA y (a0_lr m u ⟨by rcases u with rfl | rfl; exacts [mx, inv_mem mx],
        isIntegral_algebraMap (A := T.KK) (x := (⟨y, Subring.subset_closure (.inl rfl)⟩ : Subring.closure _))⟩)⟩
      rw [o, mul_zero] at k
      rcases u with rfl | rfl <;> simp [Derivation.leibniz_inv, d1, x0] at k
    obtain ⟨-, g, -, a, k, l⟩ := q ⟨s, hA s co.2.1⟩
    obtain rfl : a = 0 := Subtype.ext ((mul_eq_zero.1 (k.trans e)).resolve_right t0)
    obtain ⟨c, hc⟩ : ∃ c, φ ⟨s, hA s co.2.1⟩ = PowerSeries.C c := ⟨_, PowerSeries.derivative.ext (by rw [← l]; simp) (PowerSeries.constantCoeff_C _).symm⟩
    have c1 : ‖c‖ ≤ 1 := le_trans (g.2 ⟨0, by simp [hc]⟩) (co.1.1 _ (a0_W co.1 co.2.1))
    obtain ⟨n, u⟩ := (q (⟨s, hA s co.2.1⟩ - ⟨_, hA _ (a0_c c1)⟩)).2.1.1
    rw [map_sub, hc, (q _).1 c rfl, sub_self] at u
    have sc : s = algebraMap _ _ c := sub_eq_zero.1 (v.eq_zero.1 (u.symm.trans (by simp)))
    obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
    obtain ⟨z, z1, z2⟩ := p2 r r1
    obtain ⟨z', z3, z4⟩ := p2 0 (by simp)
    rw [sc, z1.1] at z2
    rw [sc, z3.1, z2] at z4
    simp [z4] at r0
  obtain ⟨C, hC⟩ : ∃ C, ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ C * v a := by
    have := tower_isGalois_fixedField_top T
    have := (tower_finrank_level_eq_index T O O.isOpen).1
    refine sh_bd (extendScalars (tower_fixedField_top_le T O)) na (fun σ a => ?_) D fun t => by simpa [d1] using (gd.1.2.2.2.2 t t.2).2
    obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 σ.toRingEquiv fun z hz => σ.commutes ⟨z, hz⟩
    rw [← iv c a, ← e]; rfl
  let R : Subring T.KK :=
    { carrier := DiscRegularFunctions₂ T x W
      mul_mem' := fun a b => (p3 _).2 fun V o => mul_mem ((p3 _).1 a V o) ((p3 _).1 b V o)
      add_mem' := fun a b => (p3 _).2 fun V o => add_mem ((p3 _).1 a V o) ((p3 _).1 b V o)
      neg_mem' := fun a => (p3 _).2 fun V o => neg_mem ((p3 _).1 a V o)
      one_mem' := (p3 _).2 fun V _ => one_mem V
      zero_mem' := (p3 _).2 fun V _ => zero_mem V }
  let B : Subring T.KK := R ⊓ (fx (Qb p) T.af O).toSubring
  have lb : ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, a ∈ B := fun a m => ⟨lr a m, tower_fixedField_top_le T O (a0_L m)⟩
  have cb : ∀ c : Qb p, algebraMap _ T.KK c ∈ B := fun c => ⟨cs c, (fx (Qb p) T.af O).algebraMap_mem c⟩
  have dO : ∀ a ∈ fx (Qb p) T.af O, D a ∈ fx (Qb p) T.af O := fun a m => (tower_mem_fixedField_iff T _ _).2 fun q o => by
    rw [← derivation_act_comm T D (fun a ha => (gd.1.2.2.2.2 a ha).1), (tower_mem_fixedField_iff T _ _).1 m q o]
  let d : B →+ B := AddMonoidHom.mk' (fun a => ⟨D a / D s, p1 a a.2.1, (fx (Qb p) T.af O).div_mem (dO a a.2.2) (dO s (lb s co.2.1).2)⟩) fun a b => Subtype.ext (by simp [add_div])
  have dv : ∀ a, (d a).1 = D a / D s := fun _ => rfl
  have it : ∀ n a, (d^[n] a).1 = (fun b => D b / D s)^[n] a := fun n => Function.Semiconj.iterate_right (f := Subtype.val) (ga := d) (gb := fun b => D b / D s) dv n
  have M0 : 0 < max (C / v (D s)) 1 := one_pos.trans_le (le_max_right _ _)
  have vb : ∀ n (a : B), v (d^[n] a).1 ≤ max (C / v (D s)) 1 ^ n * v a := fun n a => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', dv, map_div₀, pow_succ', mul_assoc]
      refine (div_le_div_of_nonneg_right (hC _ (d^[n] a).2.2) (v.nonneg _)).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul (le_max_left _ _) ih (v.nonneg _) M0.le
  generalize max (C / v (D s)) 1 = M at M0 vb
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r : 0 < ((p : ℝ) * M)⁻¹ := by positivity
  refine ⟨_, r, fun z hz => ?_⟩
  let z0 : B →+* ℂ_[p] :=
    { toFun := fun a => z a
      map_one' := by simpa [PadicComplex.coe_eq] using hz.1 1
      map_zero' := by simpa using hz.1 0
      map_add' := fun a b => (hz.2.1 a a.2.1 b b.2.1).1
      map_mul' := fun a b => (hz.2.1 a a.2.1 b b.2.1).2 }
  have ty0 : ∀ (a : B) n, ty T D s z a n = z0 (d^[n] a) / n.factorial := fun a n => by rw [ty, ← it]; rfl
  have bd : ∀ (a : B) n, ‖z0 (d^[n] a) / n.factorial‖ * ((p : ℝ) * M)⁻¹ ^ n ≤ v a := fun a n => by
    rw [norm_div]
    refine (mul_le_mul_of_nonneg_right (div_le_div₀ (mul_nonneg (by positivity) (v.nonneg _)) (((p4 z hz).1 _ (d^[n] a).2.1).trans (vb n a)) (by positivity) (sh_fac n))
      (by positivity)).trans_eq ?_
    rw [inv_pow, mul_pow]
    field_simp
  refine ⟨fun a m m' n => (ty0 ⟨a, m, m'⟩ n).symm ▸ bd ⟨a, m, m'⟩ n, fun c hc => ?_⟩
  obtain ⟨f, hf⟩ := sh_tay d (fun a b => Subtype.ext (by simp only [dv, Subring.coe_add, Subring.coe_mul, Derivation.leibniz, smul_eq_mul]; ring)) z0 _ bd hc
  let _ : Algebra B R := (Subring.inclusion inf_le_left).toAlgebra
  have : IsScalarTower B R T.KK := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul B R := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _)
  have : Algebra.IsIntegral B R := ⟨fun ⟨a, e, e0, m⟩ => (CompatibilityTheory.isIntegral_algebraMap_iff (B := T.KK) Subtype.val_injective).1 (by
    have := (isIntegral_algebraMap (A := T.KK) (x := (⟨_, cb e⁻¹⟩ : B))).mul
      (m.map_of_comp_eq (Subring.inclusion (Subring.closure_le.2 lb)) (RingHom.id _) rfl)
    change IsIntegral B (algebraMap _ _ e⁻¹ * e • a) at this
    rwa [← Algebra.smul_def, inv_smul_smul₀ e0] at this)⟩
  obtain ⟨g, hg⟩ := sh_ext (S := R) f
  obtain ⟨z', zr⟩ : ∃ z' : T.KK → ℂ_[p], ∀ a : R, z' a = g a := ⟨fun a => if h : a ∈ R then g ⟨a, h⟩ else 0, fun a => dif_pos a.2⟩
  have zb : ∀ a : B, z' a = f a := fun a => (zr (algebraMap B R a)).trans (hg a)
  have ds1 : d ⟨s, lb s co.2.1⟩ = 1 := Subtype.ext (div_self s0)
  have es : z' s = z s + c := by
    rw [zb ⟨s, lb s co.2.1⟩, (hf _).2 (by rw [ds1]; exact Subtype.ext (by simp [dv])), ds1, map_one, one_mul]; rfl
  refine ⟨z', ⟨hz, ⟨fun e => ?_, fun a m b m' => ?_, fun a m l => ?_⟩, fun a m m' => ?_⟩, es⟩
  · have : d ⟨_, cb e⟩ = 0 := Subtype.ext (by simp [dv])
    rw [zb ⟨_, cb e⟩, (hf _).2 (by rw [this, map_zero]), this, map_zero, zero_mul, add_zero]
    exact hz.1 e
  · rw [zr ⟨a, m⟩, zr ⟨b, m'⟩, ← map_add, ← map_mul]
    exact ⟨zr (⟨a, m⟩ + ⟨b, m'⟩), zr (⟨a, m⟩ * ⟨b, m'⟩)⟩
  · have q := (div_lt_one r).2 hc
    rw [zb ⟨a, lb a m⟩, ← (hf _).1.tsum_eq]
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_).trans_lt (max_lt (hz.2.2 a m l) q)
    cases n with
    | zero => exact le_max_of_le_left (by simp [z0])
    | succ n =>
      exact le_max_of_le_right ((sh_term r (bd _ _)).trans ((mul_le_of_le_one_left (by positivity) (co.1.1 _ (a0_W co.1 m))).trans
        (pow_le_of_le_one (by positivity) q.le n.succ_ne_zero)))
  · rw [es, add_sub_cancel_left, zb ⟨a, m, m'⟩]
    simp only [ty0 ⟨a, m, m'⟩]
    exact (hf _).1
end ProPGrothendieck.CurveTowers.O
