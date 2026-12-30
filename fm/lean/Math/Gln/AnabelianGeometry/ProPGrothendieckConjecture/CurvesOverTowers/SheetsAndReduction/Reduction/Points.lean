import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Reduction.PrincipalDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.ActionOnPlaces

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Finsupp
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {W : X.ValuationRings} {g : X.Au} {π : curvePoints₂ U → QuadraticArtinSchreierPoint p →₀ ℤ}
theorem s3_re (h : IsResidueReductionMap p r) {a b} (l : ‖a - b‖ < 1) (m : ‖b‖ ≤ 1) : r a = r b := by
  have := h.2.1 _ b l.le m
  rw [← sub_add_cancel a b, this.1, this.2.2.2 l, zero_add]
theorem reduction_pow_of_norm_le_one (h : IsResidueReductionMap p r) {a} (m : ‖a‖ ≤ 1) (n : ℕ) : r (a ^ n) = r a ^ n := by
  induction n with
  | zero => simpa using h.1
  | succ n i => rw [pow_succ, (h.2.1 _ a (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) m) m).2.1, i, pow_succ]
theorem s3_xi {ξ : AddChar RatModInt₂ (Qb p)} (i : Function.Injective ξ) {m : ℕ} (m0 : m ≠ 0) (a) (h : a ^ m = 1) : ∃ x, ξ x = a := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  have : NeZero m := ⟨m0⟩
  have k : ∀ l, ξ ((1 / m : ℚ) : RatModInt₂) ^ l = 1 ↔ m ∣ l := fun l => by
    rw [← ξ.map_nsmul_eq_pow, ← ξ.map_zero_eq_one, i.eq_iff, ← addOrderOf_dvd_iff_nsmul_eq_zero, AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero m0)]
  obtain ⟨j, -, rfl⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq_one ⟨(k m).2 dvd_rfl, fun l => (k l).1⟩ h
  exact ⟨_, ξ.map_nsmul_eq_pow j _⟩
variable (v) in
def reductionMarkedFunctions : Set X.Ω := {v.t, v.b, v.y, X.c v.ρ, X.c (X.ev v.V v.t)}
variable (U v r π) in
def s3R : Prop := (∀ W ∈ v.P, ∃ x : QuadraticArtinSchreierPoint p, x.1 = (r (v.S W), r (X.ev W v.y)) ∧ π (curvePointOfPlace U W) = single x 1) ∧ ∀ W ∉ v.P, π (curvePointOfPlace U W) = 0
section
variable (vx : IsArtinSchreierVertex A v χ)
include vx
theorem s3_le (w : W ∈ v.P) : ‖v.S W‖ ≤ 1 ∧ ‖X.ev W v.y‖ ≤ 1 := by
  have a : ‖v.S W‖ ≤ 1 := by rw [SheetVertexData.S, norm_div]; exact div_le_one_of_le₀ (mem_closedBall_iff_norm.1 w.1.2.2) (norm_nonneg _)
  refine ⟨a, le_of_not_gt fun o => (lt_self_pow₀ o hp.out.one_lt).not_ge ?_⟩
  rw [← norm_pow, ← sub_add_cancel (_ ^ p) (X.ev W v.y), ← sub_add_cancel (_ - _) (v.S W ^ 2)]
  exact norm_add_le_of_norm_le₂ (norm_add_le_of_norm_le₂ ((vx.2.2.2.1 W w).2.2.trans o).le (by rw [norm_pow]; exact (pow_le_one₀ (norm_nonneg _) a).trans o.le)) le_rfl
theorem s3_P (m : g ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions v)) (w : W ∈ v.P) : g • W ∈ v.P ∧ v.S (g • W) = X.res g (v.S W) ∧ X.ev (g • W) v.y = X.res g (X.ev W v.y) := by
  simp only [mem_Fx_iff_forall_apply_eq, reductionMarkedFunctions, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, ← c_res_eq_apply_c, X.c.injective.eq_iff] at m
  obtain ⟨m1, m2, m3, m4, m5⟩ := m
  have e : X.ev (g • W) v.t - X.ev v.V v.t = X.res g (X.ev W v.t - X.ev v.V v.t) := by rw [ev_smul_eq_res_ev m1 w.1.1 w.1.2.1, map_sub, m5]
  refine ⟨⟨⟨Pl_smul_valuationSubring w.1.1 g, (mem_smul_iff_of_fixed m1).2 w.1.2.1, mem_closedBall_iff_norm.2 (by rw [e, norm_padicAbsGaloisGroup_apply]; exact mem_closedBall_iff_norm.1 w.1.2.2)⟩, ?_⟩, by rw [SheetVertexData.S, e, SheetVertexData.S, map_div₀, m4],
    ev_smul_eq_res_ev m3 w.1.1 (vx.2.2.2.1 W w).2.1⟩
  rw [ev_smul_eq_res_ev m2 w.1.1 ((vx.2.2.1.2.2.2.1 _ w.1.2.2).2.2 W ⟨w.1.1, w.1.2.1, rfl⟩).1, ← map_one (X.res g), ← map_sub, norm_padicAbsGaloisGroup_apply]
  exact w.2
theorem s3_Pi (m : g ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions v)) : g • W ∈ v.P ↔ W ∈ v.P := ⟨fun w => by simpa using (s3_P vx (inv_mem m) w).1, fun w => (s3_P vx m w).1⟩
theorem s3_fr (h : IsResidueReductionMap p r) (R : s3R U v r π) (m : g ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions v)) {n : ℕ} (f : ∀ a : Qb p, ‖a‖ ≤ 1 → ‖X.res g a - a ^ p ^ n‖ < 1) {F} (M : InducesDivisorClassMap (p := p) (fun x => (x.1 ^ p ^ n, x.2 ^ p ^ n)) F) :
    (π (curvePointOfPlace U (g • W)) : DivisorClassGroup₂ p) = F (π (curvePointOfPlace U W)) := by
  by_cases w : W ∈ v.P
  · obtain ⟨a, b, c⟩ := s3_P vx m w
    obtain ⟨x, x1, x2⟩ := R.1 W w
    obtain ⟨y, y1, y2⟩ := R.1 _ a
    have k : ∀ a : Qb p, ‖a‖ ≤ 1 → r (X.res g a) = r a ^ p ^ n := fun a l => by rw [s3_re h (f a l) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l), reduction_pow_of_norm_le_one h l]
    rw [x2, y2, M x y (by rw [y1, x1, b, c, k _ (s3_le vx w).1, k _ (s3_le vx w).2])]
  · rw [R.2 W w, R.2 _ (mt (s3_Pi vx m).1 w), QuotientAddGroup.mk_zero, map_zero]
variable (u : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0)
include u
theorem mem_fixing_reductionMarkedFunctions (m : g ∈ U.J) : g ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions v) := by
  obtain ⟨a, b⟩ := (u g).1 m
  have c : p • χ g = 0 := by rw [b, smul_zero]
  simp only [mem_Fx_iff_forall_apply_eq, reductionMarkedFunctions, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  exact ⟨mem_Fx_singleton_iff.1 (vx.2.1 a), vx.2.2.1.2.2.1 g ⟨a, c⟩, (vx.2.2.2.2.2 g a c).1 b, s3_cs m _, s3_cs m _⟩
theorem s3_pi (h : IsResidueReductionMap p r) : ∃ π, s3R U v r π := by
  classical
  have ex : ∀ W ∈ v.P, ∃ x : QuadraticArtinSchreierPoint p, x.1 = (r (v.S W), r (X.ev W v.y)) := fun W w => ⟨⟨_, by
    obtain ⟨a, b⟩ := s3_le vx w
    have c : ‖v.S W ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a
    rw [← reduction_pow_of_norm_le_one h b, ← reduction_pow_of_norm_le_one h a, s3_re h (by simpa only [sub_sub] using (vx.2.2.2.1 W w).2.2) (norm_add_le_of_norm_le₂ b c), (h.2.1 _ _ b c).1, add_sub_cancel_left]⟩, rfl⟩
  choose x hx using ex
  refine ⟨fun o => if h : o.out ∈ v.P then single (x _ h) 1 else 0, fun W w => ?_, fun W w => ?_⟩ <;> obtain ⟨s, j, e⟩ := s3_k.1 (curvePointOfPlace U W).out_eq.symm
  · obtain ⟨a, b, c⟩ := s3_P vx (mem_fixing_reductionMarkedFunctions vx u j) w
    rw [res_eq_one_iff_fixes_Cs.2 (mem_Fx_Cs_iff.2 (s3_cs j)), e] at b c
    exact ⟨x _ (e ▸ a), by rw [hx, b, c]; rfl, dif_pos _⟩
  · exact dif_neg (e ▸ mt (s3_Pi vx (mem_fixing_reductionMarkedFunctions vx u j)).1 w)
theorem isDivisorReduction_linearCombination (o : p ≠ 2) (le : A.IsCoveringWithSameCusps U) (R : s3R U v r π) {w D} (d : IsDivisorOffCusps U w D) : IsDivisorReduction₃ U v r w (linearCombination ℤ π D) := by
  classical
  have k : ∀ W ∈ v.P, W.valuation w = W.valuation (v.t - X.c (X.ev W v.t)) ^ D (curvePointOfPlace U W) := fun W m => by
    have l : U.J ≤ X.PointwiseFixingSubgroup (insert v.t X.ConstantField₃) := fun s j => mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_singleton_iff.1 (vx.2.1 (le.1.1 j)), s3_cs j⟩
    have c := (vx.2.2.2.1 W m).1
    exact d.2 W m.1.1 (le.2 ▸ c) _ ⟨fun s j => by rw [map_sub, (mem_Fx_insert_Cs_iff.1 (l j)).1, s3_cs j], valuation_sub_placeValue_lt_one m.1.1 m.1.2.1, fun y => valuation_le_valuation_sub_ev o vx.1 l (s3_g U) m.1 fun s j e =>
      le.1.2.2 W m.1.1 c s (vx.2.2.1.2.2.2.2 s j W m (e.symm ▸ m)).1 e⟩
  let I := D.support.filter fun o => o.out ∈ v.P
  let e := I.equivFin.symm
  have m : ∀ i, (e i).1.out ∈ v.P := fun i => (Finset.mem_filter.1 (e i).2).2
  choose x x1 x2 using fun i => R.1 _ (m i)
  simp only [Quotient.out_eq] at x2
  refine ⟨_, fun i => (e i).1.out, fun i => D (e i), x, ?_, fun i => ⟨m i, x1 i, by simpa only [Quotient.out_eq] using k _ (m i), fun j s a b => e.injective (Subtype.ext ?_)⟩, fun W a => ?_⟩
  · rw [linearCombination_apply, Finsupp.sum, ← Finset.sum_filter_of_ne (p := fun o => o.out ∈ v.P) fun o _ n => by_contra fun z => n (by rw [← o.out_eq, R.2 _ z, smul_zero]), ← Finset.sum_coe_sort, ← e.sum_comp]
    simp [x2]
  · simpa only [Quotient.out_eq] using s3_k.2 ⟨s, a, b⟩
  by_cases z : D (curvePointOfPlace U W) = 0
  · exact .inl (by rw [k W a, z, zpow_zero])
  obtain ⟨s, j, b⟩ := s3_k.1 (curvePointOfPlace U W).out_eq
  exact .inr ⟨e.symm ⟨curvePointOfPlace U W, Finset.mem_filter.2 ⟨mem_support_iff.2 z, (s3_Pi vx (mem_fixing_reductionMarkedFunctions vx u j)).1 (b.symm ▸ a)⟩⟩, s, j, by simpa using b⟩
end
omit hp in
theorem s3_of : LevelsRanksParameters → EulerRankExistsUnique → SheetFunctionsSeriesZerosUnits → SheetWeierstrassFactorization → WildInertiaAndTameGroup → A0 → S2 → F1 → A1 → S3 := by
  classical
  intro lv eu _ _ wi a0 s2 f1 a1 p hp X o2 A U q n χ o k v ne pq nq hm le u oJ o1 vx r ξ c e rd xi ce
  replace s2 := fun i => s2 p X o2 A U q n χ o k v ne pq nq hm le u oJ o1 vx r i rd
  have c0 : χ 1 = 0 := by simpa using hm.1 1 (one_mem _) 1 (one_mem _)
  have ci : ∀ s ∈ A.J, ∀ x ∈ A.J, χ (s * x⁻¹) = χ s - χ x := fun s a x b => eq_sub_of_add_eq (by rw [← hm.1 _ (mul_mem a (inv_mem b)) x b, inv_mul_cancel_right])
  have cp : ∀ a : ℕ, χ (o ^ a) = a := fun a => by
    induction a with
    | zero => simpa using c0
    | succ a i => rw [pow_succ, hm.1 _ (pow_mem oJ a) o oJ, i, o1, Nat.cast_succ]
  have nm : ∀ a : ℕ, U.NormalisesGroupAndCusps (o ^ a) := fun a => ⟨fun s => by
    rw [u, u, (level_normalizes_of_mem_group (pow_mem oJ a)).1]
    exact and_congr_right fun j => by rw [ci _ (mul_mem (pow_mem oJ a) j) _ (pow_mem oJ a), hm.1 _ (pow_mem oJ a) s j, add_sub_cancel_left], le.2 ▸ (level_normalizes_of_mem_group (pow_mem oJ a)).2⟩
  have np : Fact (1 < n * p) := ⟨hp.out.one_lt.trans_le (Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero fun z => nq (by simp [z])))⟩
  obtain ⟨ρ, hρ, -⟩ := (eu p X o2 A ne).1 fun z => one_ne_zero (o1.symm.trans ((u o).1 (sInf_le (s := {H | A.IsCoveringGroup H}) le.1 (z.ge oJ))).2)
  have dq : IsDivisibleWithFiniteTorsion q (_ ⧸ s3N U o2) := ⟨s3_div o2 eu (le.2 ▸ ne) pq, by
    simpa only [pow_one] using s3_tor (U := U) o2 (pow_ne_zero 1 pq.ne_zero) (Set.finite_of_ncard_ne_zero ((hρ q pq 1 U le).trans_ne (pow_ne_zero _ pq.ne_zero)))⟩
  choose π R using fun i => s3_pi (vx i).1 u rd
  let σ : (curvePoints₂ U →₀ ℤ) →+ Fin k → Fin n → DivisorClassGroup₂ p := AddMonoidHom.pi fun i => AddMonoidHom.pi fun a => (QuotientAddGroup.mk' (PrincipalDivisors₃ p)).comp (linearCombination ℤ (π i ∘ normalizerActionOnPoints (nm a))).toAddMonoidHom
  have σ1 : ∀ W m i a, σ (single (curvePointOfPlace U W) m) i a = m • (π i (curvePointOfPlace U (o ^ a.1 • W)) : DivisorClassGroup₂ p) := fun W m i a => congrArg (QuotientAddGroup.mk' (PrincipalDivisors₃ p)) (linearCombination_single ..)
  have dv : ∀ {w D}, IsDivisorOffCusps U w D → ∀ i (a : Fin n), ∃ E, IsDivisorReduction₃ U (v i) r ((o ^ a.1) w) E ∧ σ D i a = E := fun d i a =>
    ⟨_, isDivisorReduction_linearCombination (vx i).1 u o2 le (R i) (isDivisorOffCusps_mapDomain_normalizerActionOnPoints (nm a) d), congrArg (QuotientAddGroup.mk' (PrincipalDivisors₃ p)) (linearCombination_mapDomain ..).symm⟩
  let s := QuotientAddGroup.lift (s3N U o2) σ fun D ⟨f, m, d⟩ => funext₂ fun i a => (dv d i a).elim fun E h =>
    h.2.trans ((QuotientAddGroup.eq_zero_iff E).2 ((s2 i).1 _ E ((map_ne_zero _).2 d.1) ((apply_mem_levelField_iff_of_normalizes (nm a) f).2 m) h.1))
  obtain ⟨D, rfl⟩ : c ∈ σ.range := by
    rw [← Finset.univ_sum_single c]
    refine sum_mem fun i _ => ?_
    rw [← Finset.univ_sum_single (c i)]
    refine (σ.range.comap (AddMonoidHom.single _ i)).sum_mem fun a _ => ?_
    obtain ⟨E, h⟩ := QuotientAddGroup.mk_surjective (c i a)
    rw [← h, ← sum_single E]
    refine (((σ.range.comap (AddMonoidHom.single (fun _ => Fin n → DivisorClassGroup₂ p) i)).comap (AddMonoidHom.single (fun _ => DivisorClassGroup₂ p) a)).comap (QuotientAddGroup.mk' (PrincipalDivisors₃ p))).sum_mem fun x _ => ?_
    obtain ⟨W, w, hx⟩ := (s2 i).2 x
    refine ⟨single (curvePointOfPlace U ((o ^ a.1)⁻¹ • W)) (E x), funext₂ fun j b => ?_⟩
    have m := mul_mem (pow_mem oJ b) (inv_mem (pow_mem oJ a))
    rw [σ1, ← mul_smul]
    by_cases z : (o ^ b.1 * (o ^ a.1)⁻¹) • W ∈ (v j).P
    · obtain rfl := (vx i).2 j _ m W w z
      have := ((vx i).1.2.2.1.2.2.2.2 _ (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_singleton_iff.1 ((vx i).1.2.1 m), s3_cs m⟩) W w z).2
      rw [ci _ (pow_mem oJ b) _ (pow_mem oJ a), cp, cp, nsmul_eq_mul', sub_mul, sub_eq_zero, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at this
      obtain rfl : b = a := Fin.ext ((this.mul_right_cancel' hp.out.ne_zero).eq_of_lt_of_lt b.2 a.2)
      obtain ⟨y, y1, y2⟩ := (R i).1 W w
      rw [mul_inv_cancel, one_smul, y2, show y = x from Subtype.ext (y1.trans hx.symm), ← QuotientAddGroup.mk_zsmul]
      simp
    rw [(R j).2 _ z, QuotientAddGroup.mk_zero, smul_zero]
    by_cases ij : j = i
    · subst ij
      have : b ≠ a := by rintro rfl; exact z (by simpa using w)
      simp [this]
    · simp [ij]
  obtain ⟨y, j, y1, y2⟩ := f1 q _ _ s pq dq (QuotientAddGroup.mk_surjective.forall.2 fun D => by
    obtain ⟨-, -, l1, l2, -⟩ := lv p X o2 U
    obtain ⟨S, fS, hS⟩ := nr_and₂ l1 (nr_and₂ (nearOne_forall_mem_finite D.support.finite_toSet (R := fun z g => IsPlaceTrivialOnConstants ℚ_[p] z.out → ∃ s ∈ U.J, (s * g) • z.out = z.out) fun z => by
        by_cases h : IsPlaceTrivialOnConstants ℚ_[p] z.out
        · exact (l2 _ h).2.imp fun _ b => ⟨b.1, fun s m _ => b.2 s m⟩
        · exact ⟨∅, Set.finite_empty, fun _ _ b => (h b).elim⟩)
      (nearOne_forall_mem_finite Set.finite_univ (R := fun (z : Fin k × Fin n) g => o ^ z.2.1 * g * (o ^ z.2.1)⁻¹ ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions (v z.1))) fun z =>
        ⟨(o ^ z.2.1) ⁻¹' reductionMarkedFunctions (v z.1), Set.Finite.preimage (s := reductionMarkedFunctions (v z.1)) (o ^ z.2.1).injective.injOn (by simp [reductionMarkedFunctions]), fun s m => (conj_mem_fx_iff fun _ => Iff.rfl).2 m⟩))
    obtain ⟨V, b⟩ := ne
    obtain ⟨O, hO⟩ := ((ev_holds₂ p X o2).1 V (A.st V b).1).2.2.2 S fS
    obtain ⟨φ, b, m, m0, f⟩ := (wi p o2 1).2.2.2 O
    obtain ⟨g, gS, -, rfl⟩ := hO φ b
    obtain ⟨g1, g2, g3⟩ := hS g gS
    obtain ⟨F, M, -⟩ := (a0 p o2).1 1 0 m (by simp)
    simp only [one_mul, one_pow, Nat.cast_zero, add_zero] at M
    have fx : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → D (curvePointOfPlace U W) ≠ 0 → normalizerActionOnPoints g1 (curvePointOfPlace U W) = curvePointOfPlace U W := fun W a z => by
      obtain ⟨s, -, b⟩ := s3_k.1 (curvePointOfPlace U W).out_eq
      obtain ⟨s, j, b⟩ := g2 _ (mem_support_iff.2 z) (pl_smul_iff.1 (b ▸ a))
      rw [← (curvePointOfPlace U W).out_eq]
      exact s3_k.2 ⟨s, j, (mul_smul s g (curvePointOfPlace U W).out).symm.trans b⟩
    refine ⟨QuotientAddGroup.map _ _ (mapDomain.addMonoidHom (normalizerActionOnPoints g1)) fun D ⟨f, m, d⟩ => ⟨_, (apply_mem_levelField_iff_of_normalizes g1 f).2 m, isDivisorOffCusps_mapDomain_normalizerActionOnPoints g1 d⟩, (F.toAddMonoidHom.compLeft _).compLeft _,
      s3_eq o2 ((MulAction.surjective g).forall.2 fun W a _ => (s3_ap g1).trans ?_), QuotientAddGroup.mk_surjective.forall.2 fun D => ?_,
      (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => a1 p o2 m m0 F M).subset fun t h i a => congrFun (congrFun h i) a⟩
    · by_cases z : D (curvePointOfPlace U W) = 0
      · exact z.trans (by_contra fun z' => z' (z.symm.trans (congrArg D (normalizerActionOnPoints_injective g1 (a₂ := curvePointOfPlace U W) (fx _ a (Ne.symm z'))).symm)))
      · exact congrArg D (fx W (pl_smul_iff.1 a) z).symm
    refine DFunLike.congr_fun (addHom_ext (f := σ.comp (mapDomain.addMonoidHom (normalizerActionOnPoints g1))) (g := ((F.toAddMonoidHom.compLeft _).compLeft _).comp σ) ?_) D
    rintro ⟨W⟩ z
    refine funext₂ fun i a => (congrFun (congrFun (congrArg σ mapDomain_single) i) a).trans ((σ1 (g • W) z i a).trans (.trans ?_ (congrArg F (σ1 W z i a)).symm))
    rw [map_zsmul, ← s3_fr (vx i).1 rd (R i) (g3 (i, a) trivial) (n := m) _ M, mul_smul, inv_smul_smul, mul_smul]
    rwa [map_mul, map_mul, map_inv, res_eq_one_iff_fixes_Cs.2 (mem_Fx_Cs_iff.2 (s3_cs (pow_mem oJ a))), one_mul, inv_one, mul_one]) D e ce
  obtain ⟨D', rfl⟩ := QuotientAddGroup.mk_surjective y
  have q0 := pow_ne_zero j pq.ne_zero
  obtain ⟨w, w1, w2⟩ := exists_root_isDivisorOffCusps_of_nsmul_eq_zero o2 q0 y1
  obtain ⟨h, h1, h2, h3⟩ := exists_torsion_class_of_root_isDivisorOffCusps o2 ξ xi q0 (s3_xi xi q0) w1 w2
  refine ⟨h, ⟨h1, j, h2⟩, fun i a => ?_⟩
  obtain ⟨E, d, z⟩ := dv w2 i a
  refine ⟨_, E, (map_ne_zero _).2 w2.1, fun t m => ?_, d, (congrFun (congrFun y2 i) a).symm.trans z⟩
  have := congrArg (o ^ a.1) (h3 ((o ^ a.1)⁻¹ * t * o ^ a.1) (((nm a).1 _).1 (by simpa [mul_assoc] using m)))
  rwa [AlgEquiv.mul_apply, AlgEquiv.mul_apply, apply_inv_apply_self, map_mul, s3_cs (pow_mem oJ a)] at this
end ProPGrothendieck.CurvesOverTowers
