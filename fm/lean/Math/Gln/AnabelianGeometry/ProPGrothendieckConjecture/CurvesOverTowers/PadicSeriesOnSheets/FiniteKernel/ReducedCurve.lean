import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.PrincipalDivisorDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Finsupp
open scoped Pointwise
theorem u3_of : U3 := by
  classical
  intro p hp X o2 A U q n χ o k v pq nq hm le u oJ o1 vx r ξ c e rd xi ce
  rcases A.C.eq_empty_or_nonempty with ne | ne
  swap
  · exact j_s3 p X o2 A U q n χ o k v ne pq nq hm le u oJ o1 vx r ξ c e rd xi ce
  replace ne := le.2.trans ne
  rcases k with - | k
  · exact ⟨0, ⟨⟨by simp, by simp, fun W w => ⟨U.J, (curveWithCusps_le_refl U).1, fun _ _ => w⟩⟩, 0, by simp⟩, fun i => i.elim0⟩
  have s2 : ∀ i, (∀ w E, w ≠ 0 → (∀ s ∈ U.J, s w = w) → IsDivisorReduction₃ U (v i) r w E → E ∈ PrincipalDivisors₃ p) ∧ ∀ x : QuadraticArtinSchreierPoint p, ∃ W ∈ (v i).P, x.1 = (r ((v i).S W), r (X.ev W (v i).y)) :=
    fun i => (s2_mk o2 hm le u (vx i).1 rd).elim fun _ h => ⟨fun _ _ w0 j => h.pr w0 j, h.su⟩
  obtain ⟨Q, ⟨⟨vQ, -⟩, -⟩, -⟩ := (s2 0).2 ⟨(0, 0), by simp [zero_pow hp.out.ne_zero]⟩
  have c0 : χ 1 = 0 := by simpa using hm.1 1 (one_mem _) 1 (one_mem _)
  have ci : ∀ s ∈ A.J, ∀ x ∈ A.J, χ (s * x⁻¹) = χ s - χ x := fun s a x b => eq_sub_of_add_eq (by rw [← hm.1 _ (mul_mem a (inv_mem b)) x b, inv_mul_cancel_right])
  have cp : ∀ a : ℕ, χ (o ^ a) = a := fun a => by
    induction a with
    | zero => simpa using c0
    | succ a i => rw [pow_succ, hm.1 _ (pow_mem oJ a) o oJ, i, o1, Nat.cast_succ]
  have nm : ∀ a : ℕ, U.NormalisesGroupAndCusps (o ^ a) := fun a => ⟨fun s => by
    rw [u, u, (level_normalizes_of_mem_group (pow_mem oJ a)).1]
    exact and_congr_right fun j => by rw [ci _ (mul_mem (pow_mem oJ a) j) _ (pow_mem oJ a), hm.1 _ (pow_mem oJ a) s j, add_sub_cancel_left], le.2 ▸ (level_normalizes_of_mem_group (pow_mem oJ a)).2⟩
  choose π R using fun i => s3_pi (vx i).1 u rd
  let σ : (curvePoints₂ U →₀ ℤ) →+ Fin (k + 1) → Fin n → DivisorClassGroup₂ p := AddMonoidHom.pi fun i => AddMonoidHom.pi fun a => (QuotientAddGroup.mk' (PrincipalDivisors₃ p)).comp (linearCombination ℤ (π i ∘ normalizerActionOnPoints (nm a))).toAddMonoidHom
  have σ1 : ∀ W m i a, σ (single (curvePointOfPlace U W) m) i a = m • (π i (curvePointOfPlace U (o ^ a.1 • W)) : DivisorClassGroup₂ p) := fun W m i a => congrArg (QuotientAddGroup.mk' (PrincipalDivisors₃ p)) (linearCombination_single ..)
  have dv : ∀ {w D}, IsDivisorOffCusps U w D → ∀ i (a : Fin n), ∃ E, IsDivisorReduction₃ U (v i) r ((o ^ a.1) w) E ∧ σ D i a = E := fun d i a =>
    ⟨_, isDivisorReduction_linearCombination (vx i).1 u o2 le (R i) (isDivisorOffCusps_mapDomain_normalizerActionOnPoints (nm a) d), congrArg (QuotientAddGroup.mk' (PrincipalDivisors₃ p)) (linearCombination_mapDomain ..).symm⟩
  let s := QuotientAddGroup.lift (curveMinusPointDivisorSubgroup U vQ o2) (σ.comp (degreeZeroCorrection U Q).toAddMonoidHom) fun D m => ((u3_iff vQ o2 ne).1 m).elim fun f ⟨m, d⟩ =>
    funext₂ fun i a => (dv d i a).elim fun E h => h.2.trans ((QuotientAddGroup.eq_zero_iff E).2 ((s2 i).1 _ E ((map_ne_zero _).2 d.1) ((apply_mem_levelField_iff_of_normalizes (nm a) f).2 m) h.1))
  have sg : ∀ i a (E : QuadraticArtinSchreierPoint p →₀ ℤ), ∃ D, placeDivisorDegree U D = E.degree ∧ σ D = Pi.single i (Pi.single a (E : DivisorClassGroup₂ p)) := by
    intro i a E
    induction E using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add _ _ h h' =>
      obtain ⟨D, d1, d2⟩ := h
      obtain ⟨D', d3, d4⟩ := h'
      exact ⟨D + D', by simp [d1, d3], by simp [d2, d4, Pi.single_add]⟩
    | single x z0 => ?_
    obtain ⟨W, w, hx⟩ := (s2 i).2 x
    refine ⟨single (curvePointOfPlace U ((o ^ a.1)⁻¹ • W)) z0, by rw [u3_g1 (Pl_smul_valuationSubring w.1.1 _), degree_single], funext₂ fun j b => ?_⟩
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
  obtain ⟨D, rfl⟩ : ∃ D, σ (degreeZeroCorrection U Q D) = c := by
    obtain ⟨D, rfl⟩ : c ∈ σ.range := by
      rw [← Finset.univ_sum_single c]
      refine sum_mem fun i _ => ?_
      rw [← Finset.univ_sum_single (c i)]
      refine (σ.range.comap (AddMonoidHom.single _ i)).sum_mem fun a _ => ?_
      obtain ⟨E, h⟩ := QuotientAddGroup.mk_surjective (c i a)
      exact h ▸ (sg i a E).imp fun _ => And.right
    obtain ⟨E, e1, e2⟩ := exists_principalDivisor_degree_eq_prime p
    obtain ⟨D₀, d1, d2⟩ := sg 0 ⟨0, Nat.pos_of_ne_zero fun z => nq (by simp [z])⟩ E
    rw [(QuotientAddGroup.eq_zero_iff E).2 e1, Pi.single_zero, Pi.single_zero] at d2
    obtain ⟨α, β, z⟩ : IsCoprime (p : ℤ) ((q ^ e : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right _
      ((Nat.coprime_primes hp.out pq).2 fun z => nq (z ▸ dvd_mul_left _ _)))
    refine ⟨(α * p) • D - (α * placeDivisorDegree U D) • D₀, ?_⟩
    rw [degreeZeroCorrection_eq_sub_smul_single, map_sub (placeDivisorDegree U), map_smul, map_smul, d1, e2, smul_eq_mul, smul_eq_mul, mul_right_comm, sub_self, zero_smul, sub_zero, map_sub, map_zsmul, map_zsmul, d2,
      smul_zero, sub_zero, eq_sub_of_add_eq z, sub_smul, mul_smul, natCast_zsmul, ce, smul_zero, sub_zero, one_smul]
  obtain ⟨y, j, y1, y2⟩ := f1_holds q _ _ s pq (isDivisibleWithFiniteTorsion_quotient_curveMinusPoint vQ o2 pq) (QuotientAddGroup.mk_surjective.forall.2 fun D => by
    obtain ⟨-, -, l1, l2, -⟩ := levelsRanksParameters_holds p X o2 U
    obtain ⟨S, fS, hS⟩ := nr_and₂ l1 (nr_and₂ (nearOne_forall_mem_finite (D.support.finite_toSet.insert (curvePointOfPlace U Q)) (R := fun z g => IsPlaceTrivialOnConstants ℚ_[p] z.out → ∃ s ∈ U.J, (s * g) • z.out = z.out) fun z => by
        by_cases h : IsPlaceTrivialOnConstants ℚ_[p] z.out
        · exact (l2 _ h).2.imp fun _ b => ⟨b.1, fun s m _ => b.2 s m⟩
        · exact ⟨∅, Set.finite_empty, fun _ _ b => (h b).elim⟩)
      (nearOne_forall_mem_finite Set.finite_univ (R := fun (z : Fin (k + 1) × Fin n) g => o ^ z.2.1 * g * (o ^ z.2.1)⁻¹ ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions (v z.1))) fun z =>
        ⟨(o ^ z.2.1) ⁻¹' reductionMarkedFunctions (v z.1), Set.Finite.preimage (s := reductionMarkedFunctions (v z.1)) (o ^ z.2.1).injective.injOn (by simp [reductionMarkedFunctions]), fun s m => (conj_mem_fx_iff fun _ => Iff.rfl).2 m⟩))
    obtain ⟨O, hO⟩ := ((ev_holds₂ p X o2).1 Q vQ).2.2.2 S fS
    obtain ⟨φ, b, m, m0, f⟩ := (wildInertiaAndTameGroup_holds p o2 1).2.2.2 O
    obtain ⟨g, gS, -, rfl⟩ := hO φ b
    obtain ⟨g1, g2, g3⟩ := hS g gS
    obtain ⟨F, M, -⟩ := (a0_holds p o2).1 1 0 m (by simp)
    simp only [one_mul, one_pow, Nat.cast_zero, add_zero] at M
    have fx : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → curvePointOfPlace U W ∈ insert (curvePointOfPlace U Q) (D.support : Set (curvePoints₂ U)) → normalizerActionOnPoints g1 (curvePointOfPlace U W) = curvePointOfPlace U W := fun W a z => by
      obtain ⟨s, -, b⟩ := s3_k.1 (curvePointOfPlace U W).out_eq
      obtain ⟨s, j, b⟩ := g2 _ z (pl_smul_iff.1 (b ▸ a))
      rw [← (curvePointOfPlace U W).out_eq]
      exact s3_k.2 ⟨s, j, (mul_smul s g (curvePointOfPlace U W).out).symm.trans b⟩
    refine ⟨QuotientAddGroup.map _ _ (mapDomain.addMonoidHom (normalizerActionOnPoints g1)) fun D m => (u3_iff vQ o2 ne).2 (((u3_iff vQ o2 ne).1 m).elim fun f ⟨m, d⟩ =>
        ⟨_, (apply_mem_levelField_iff_of_normalizes g1 f).2 m, (degreeZeroCorrection_mapDomain g1 (fx Q vQ (.inl rfl))).symm ▸ isDivisorOffCusps_mapDomain_normalizerActionOnPoints g1 d⟩), (F.toAddMonoidHom.compLeft _).compLeft _,
      QuotientAddGroup.eq_iff_sub_mem.2 (u3_le vQ o2 ne (QuotientAddGroup.eq_iff_sub_mem.1 (s3_eq o2 ((MulAction.surjective g).forall.2 fun W a _ => (s3_ap g1).trans ?_)))), QuotientAddGroup.mk_surjective.forall.2 fun D => ?_,
      (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => a1_holds p o2 m m0 F M).subset fun t h i a => congrFun (congrFun h i) a⟩
    · by_cases z : D (curvePointOfPlace U W) = 0
      · exact z.trans (by_contra fun z' => z' (z.symm.trans (congrArg D (normalizerActionOnPoints_injective g1 (a₂ := curvePointOfPlace U W) (fx _ a (.inr (mem_support_iff.2 (Ne.symm z'))))).symm)))
      · exact congrArg D (fx W (pl_smul_iff.1 a) (.inr (mem_support_iff.2 z))).symm
    refine (congrArg σ (degreeZeroCorrection_mapDomain g1 (fx Q vQ (.inl rfl)))).trans (DFunLike.congr_fun (addHom_ext (f := σ.comp (mapDomain.addMonoidHom (normalizerActionOnPoints g1))) (g := ((F.toAddMonoidHom.compLeft _).compLeft _).comp σ) ?_) (degreeZeroCorrection U Q D))
    rintro ⟨W⟩ z
    refine funext₂ fun i a => (congrFun (congrFun (congrArg σ mapDomain_single) i) a).trans ((σ1 (g • W) z i a).trans (.trans ?_ (congrArg F (σ1 W z i a)).symm))
    rw [map_zsmul, ← s3_fr (vx i).1 rd (R i) (g3 (i, a) trivial) (n := m) _ M, mul_smul, inv_smul_smul, mul_smul]
    rwa [map_mul, map_mul, map_inv, res_eq_one_iff_fixes_Cs.2 (mem_Fx_Cs_iff.2 (s3_cs (pow_mem oJ a))), one_mul, inv_one, mul_one]) D e ce
  obtain ⟨D', rfl⟩ := QuotientAddGroup.mk_surjective y
  have q0 := pow_ne_zero j pq.ne_zero
  obtain ⟨w, w1, w2⟩ := exists_root_isDivisorOffCusps_of_nsmul_eq_zero o2 (D := degreeZeroCorrection U Q D') q0 ((QuotientAddGroup.eq_zero_iff (q ^ j • degreeZeroCorrection U Q D')).2
    (map_nsmul (degreeZeroCorrection U Q) _ _ ▸ (u3_iff vQ o2 ne).1 ((QuotientAddGroup.eq_zero_iff (q ^ j • D')).1 y1)))
  obtain ⟨h, h1, h2, h3⟩ := exists_torsion_class_of_root_isDivisorOffCusps o2 ξ xi q0 (s3_xi xi q0) w1 w2
  refine ⟨h, ⟨h1, j, h2⟩, fun i a => ?_⟩
  obtain ⟨E, d, z⟩ := dv w2 i a
  refine ⟨_, E, (map_ne_zero _).2 w2.1, fun t m => ?_, d, (congrFun (congrFun y2 i) a).symm.trans z⟩
  have := congrArg (o ^ a.1) (h3 ((o ^ a.1)⁻¹ * t * o ^ a.1) (((nm a).1 _).1 (by simpa [mul_assoc] using m)))
  rwa [AlgEquiv.mul_apply, AlgEquiv.mul_apply, apply_inv_apply_self, map_mul, s3_cs (pow_mem oJ a)] at this
end ProPGrothendieck.CurvesOverTowers
