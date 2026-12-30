import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.SheetPlaces

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Finsupp
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {κ : ArtinSchreierExponent₂ p} {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {W : X.ValuationRings} {g : X.Au} {π : curvePoints₂ U → ArtinSchreierPoint₂ κ →₀ ℤ}
variable (U v r π) in
def s3R : Prop := (∀ W ∈ v.P, ∃ x : ArtinSchreierPoint₂ κ, x.1 = (r (v.S W), r (X.ev W v.y)) ∧ π (curvePointOfPlace U W) = single x 1) ∧ ∀ W ∉ v.P, π (curvePointOfPlace U W) = 0
section
variable (vx : IsArtinSchreierVertexOfOrder A κ.ν v χ)
include vx
theorem s3_le (w : W ∈ v.P) : ‖v.S W‖ ≤ 1 ∧ ‖X.ev W v.y‖ ≤ 1 := by
  have a : ‖v.S W‖ ≤ 1 := by rw [SheetVertexData.S, norm_div]; exact div_le_one_of_le₀ (mem_closedBall_iff_norm.1 w.1.2.2) (norm_nonneg _)
  refine ⟨a, le_of_not_gt fun o => (lt_self_pow₀ o hp.out.one_lt).not_ge ?_⟩
  rw [← norm_pow, ← sub_add_cancel (_ ^ p) (X.ev W v.y), ← sub_add_cancel (_ - _) (v.S W ^ κ.ν)]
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
theorem s3_fr (h : IsResidueReductionMap p r) (R : s3R U v r π) (m : g ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions v)) {n : ℕ} (f : ∀ a : Qb p, ‖a‖ ≤ 1 → ‖X.res g a - a ^ p ^ n‖ < 1) {F} (M : InducesArtinSchreierClassMap (κ := κ) (fun x => (x.1 ^ p ^ n, x.2 ^ p ^ n)) F) :
    (π (curvePointOfPlace U (g • W)) : ArtinSchreierClassGroup κ) = F (π (curvePointOfPlace U W)) := by
  by_cases w : W ∈ v.P
  · obtain ⟨a, b, c⟩ := s3_P vx m w
    obtain ⟨x, x1, x2⟩ := R.1 W w
    obtain ⟨y, y1, y2⟩ := R.1 _ a
    have k : ∀ a : Qb p, ‖a‖ ≤ 1 → r (X.res g a) = r a ^ p ^ n := fun a l => by rw [s3_re h (f a l) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l), reduction_pow_of_norm_le_one h l]
    rw [x2, y2, M x y (by rw [y1, x1, b, c, k _ (s3_le vx w).1, k _ (s3_le vx w).2])]
  · rw [R.2 W w, R.2 _ (mt (s3_Pi vx m).1 w), QuotientAddGroup.mk_zero, map_zero]
variable (u : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0)
include u
theorem mem_fixing_reductionMarkedFunctions₂ (m : g ∈ U.J) : g ∈ X.PointwiseFixingSubgroup (reductionMarkedFunctions v) := by
  obtain ⟨a, b⟩ := (u g).1 m
  have c : p • χ g = 0 := by rw [b, smul_zero]
  simp only [mem_Fx_iff_forall_apply_eq, reductionMarkedFunctions, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  exact ⟨mem_Fx_singleton_iff.1 (vx.2.1 a), vx.2.2.1.2.2.1 g ⟨a, c⟩, (vx.2.2.2.2.2 g a c).1 b, s3_cs m _, s3_cs m _⟩
theorem s3_pi (h : IsResidueReductionMap p r) : ∃ π, s3R (κ := κ) U v r π := by
  classical
  have ex : ∀ W ∈ v.P, ∃ x : ArtinSchreierPoint₂ κ, x.1 = (r (v.S W), r (X.ev W v.y)) := fun W w => ⟨⟨_, by
    obtain ⟨a, b⟩ := s3_le vx w
    have c : ‖v.S W ^ κ.ν‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a
    rw [← reduction_pow_of_norm_le_one h b, ← reduction_pow_of_norm_le_one h a, s3_re h (by simpa only [sub_sub] using (vx.2.2.2.1 W w).2.2) (norm_add_le_of_norm_le₂ b c), (h.2.1 _ _ b c).1, add_sub_cancel_left]⟩, rfl⟩
  choose x hx using ex
  refine ⟨fun o => if h : o.out ∈ v.P then single (x _ h) 1 else 0, fun W w => ?_, fun W w => ?_⟩ <;> obtain ⟨s, j, e⟩ := s3_k.1 (curvePointOfPlace U W).out_eq.symm
  · obtain ⟨a, b, c⟩ := s3_P vx (mem_fixing_reductionMarkedFunctions₂ vx u j) w
    rw [res_eq_one_iff_fixes_Cs.2 (mem_Fx_Cs_iff.2 (s3_cs j)), e] at b c
    exact ⟨x _ (e ▸ a), by rw [hx, b, c]; rfl, dif_pos _⟩
  · exact dif_neg (e ▸ mt (s3_Pi vx (mem_fixing_reductionMarkedFunctions₂ vx u j)).1 w)
theorem isDivisorReductionOfExponent_linearCombination (o : p ≠ 2) (le : A.IsCoveringWithSameCusps U) (R : s3R U v r π) {w D} (d : IsDivisorOffCusps U w D) : IsDivisorReductionOfExponent U v r w (linearCombination ℤ π D) := by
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
  exact .inr ⟨e.symm ⟨curvePointOfPlace U W, Finset.mem_filter.2 ⟨mem_support_iff.2 z, (s3_Pi vx (mem_fixing_reductionMarkedFunctions₂ vx u j)).1 (b.symm ▸ a)⟩⟩, s, j, by simpa using b⟩
end
variable (κ) in
theorem exists_artinSchreierPrincipalDivisor_degree_eq : ∃ E ∈ ArtinSchreierPrincipalDivisors κ, E.degree = p := by
  have n : (a1_S : Rb κ) ≠ 0 := fun e => (sub_algebraMap_mem_maximalIdeal_notMem_sq (κ := κ) ⟨(0, 0), by simp [zero_pow (Fact.out : p.Prime).ne_zero, κ.ne]⟩).2 (by rw [e, map_zero]; exact sub_mem (zero_mem _) (zero_mem _))
  obtain ⟨E, e, h⟩ := a1_fac (Ideal.span {(a1_S : Rb κ)}) (by simpa)
  refine ⟨E, AddSubgroup.subset_closure ⟨e, _, h⟩, ?_⟩
  rw [← a1_deg E e, h, a1_df n, a1_d]
  have := Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' (artinSchreier_monic_natDegree (κ := κ)).1).basis Polynomial.X
  rw [show a1_S = algebraMap (Polynomial (PrimeFieldAlgClosure p)) (Rb κ) Polynomial.X from rfl, this]
  simp [-map_pow, artinSchreier_monic_natDegree.2]
omit hp in
theorem u3_of : ForallArtinSchreierVertexData fun p _ _ A U q n _ o k v κ => A.C = ∅ → ∀ r (ξ : AddChar RatModInt₂ (Qb p)) (c : ∀ i, Fin n → ArtinSchreierClassGroup (κ i)) e, IsResidueReductionMap p r → Function.Injective ξ → q ^ e • c = 0 → ∃ h, IsPrimaryTorsionCharacter U q h ∧ ∀ i a, IsReducedArtinSchreierClass U (v i) r ξ (cj RatModInt₂ (o ^ a.1) h) (c i a) := by
  classical
  intro p hp X o2 A U q n χ o k v κ pq nq hm le u oJ o1 vx ne r ξ c e rd xi ce
  replace ne := le.2.trans ne
  rcases k with - | k
  · exact ⟨0, ⟨⟨by simp, by simp, fun W w => ⟨U.J, (curveWithCusps_le_refl U).1, fun _ _ => w⟩⟩, 0, by simp⟩, fun i => i.elim0⟩
  have s2 : ∀ i, (∀ w E, w ≠ 0 → (∀ s ∈ U.J, s w = w) → IsDivisorReductionOfExponent U (v i) r w E → E ∈ ArtinSchreierPrincipalDivisors (κ i)) ∧ ∀ x : ArtinSchreierPoint₂ (κ i), ∃ W ∈ (v i).P, x.1 = (r ((v i).S W), r (X.ev W (v i).y)) :=
    fun i => (s2_mk o2 hm le u (vx i).1 rd).elim fun _ h => ⟨fun _ _ w0 j => h.pr w0 j, h.su⟩
  obtain ⟨Q, ⟨⟨vQ, -⟩, -⟩, -⟩ := (s2 0).2 ⟨(0, 0), by simp [zero_pow hp.out.ne_zero, (κ 0).ne]⟩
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
  let σ : (curvePoints₂ U →₀ ℤ) →+ ∀ i, Fin n → ArtinSchreierClassGroup (κ i) := AddMonoidHom.pi fun i => AddMonoidHom.pi fun a => (QuotientAddGroup.mk' (ArtinSchreierPrincipalDivisors (κ i))).comp (linearCombination ℤ (π i ∘ normalizerActionOnPoints (nm a))).toAddMonoidHom
  have σ1 : ∀ W m i a, σ (single (curvePointOfPlace U W) m) i a = m • (π i (curvePointOfPlace U (o ^ a.1 • W)) : ArtinSchreierClassGroup (κ i)) := fun W m i a => congrArg (QuotientAddGroup.mk' (ArtinSchreierPrincipalDivisors (κ i))) (linearCombination_single ..)
  have dv : ∀ {w D}, IsDivisorOffCusps U w D → ∀ i (a : Fin n), ∃ E : ArtinSchreierPoint₂ (κ i) →₀ ℤ, IsDivisorReductionOfExponent U (v i) r ((o ^ a.1) w) E ∧ σ D i a = E := fun d i a =>
    ⟨_, isDivisorReductionOfExponent_linearCombination (vx i).1 u o2 le (R i) (isDivisorOffCusps_mapDomain_normalizerActionOnPoints (nm a) d), congrArg (QuotientAddGroup.mk' (ArtinSchreierPrincipalDivisors (κ i))) (linearCombination_mapDomain ..).symm⟩
  let s := QuotientAddGroup.lift (curveMinusPointDivisorSubgroup U vQ o2) (σ.comp (degreeZeroCorrection U Q).toAddMonoidHom) fun D m => ((u3_iff vQ o2 ne).1 m).elim fun f ⟨m, d⟩ =>
    funext₂ fun i a => (dv d i a).elim fun E h => h.2.trans ((QuotientAddGroup.eq_zero_iff E).2 ((s2 i).1 _ E ((map_ne_zero _).2 d.1) ((apply_mem_levelField_iff_of_normalizes (nm a) f).2 m) h.1))
  have sg : ∀ i a (E : ArtinSchreierPoint₂ (κ i) →₀ ℤ), ∃ D, placeDivisorDegree U D = E.degree ∧ σ D = Pi.single i (Pi.single a (E : ArtinSchreierClassGroup (κ i))) := by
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
    obtain ⟨E, e1, e2⟩ := exists_artinSchreierPrincipalDivisor_degree_eq (κ 0)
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
    choose F M _ using fun i => a0_mv (κ i) 0 m
    let Φ : (∀ i, Fin n → ArtinSchreierClassGroup (κ i)) →+ ∀ i, Fin n → ArtinSchreierClassGroup (κ i) := AddMonoidHom.pi fun i => ((F i).toAddMonoidHom.compLeft _).comp (Pi.evalAddMonoidHom _ i)
    simp only [Nat.cast_zero, add_zero] at M
    have fx : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → curvePointOfPlace U W ∈ insert (curvePointOfPlace U Q) (D.support : Set (curvePoints₂ U)) → normalizerActionOnPoints g1 (curvePointOfPlace U W) = curvePointOfPlace U W := fun W a z => by
      obtain ⟨s, -, b⟩ := s3_k.1 (curvePointOfPlace U W).out_eq
      obtain ⟨s, j, b⟩ := g2 _ z (pl_smul_iff.1 (b ▸ a))
      rw [← (curvePointOfPlace U W).out_eq]
      exact s3_k.2 ⟨s, j, (mul_smul s g (curvePointOfPlace U W).out).symm.trans b⟩
    refine ⟨QuotientAddGroup.map _ _ (mapDomain.addMonoidHom (normalizerActionOnPoints g1)) fun D m => (u3_iff vQ o2 ne).2 (((u3_iff vQ o2 ne).1 m).elim fun f ⟨m, d⟩ =>
        ⟨_, (apply_mem_levelField_iff_of_normalizes g1 f).2 m, (degreeZeroCorrection_mapDomain g1 (fx Q vQ (.inl rfl))).symm ▸ isDivisorOffCusps_mapDomain_normalizerActionOnPoints g1 d⟩), Φ,
      QuotientAddGroup.eq_iff_sub_mem.2 (u3_le vQ o2 ne (QuotientAddGroup.eq_iff_sub_mem.1 (s3_eq o2 ((MulAction.surjective g).forall.2 fun W a _ => (s3_ap g1).trans ?_)))), QuotientAddGroup.mk_surjective.forall.2 fun D => ?_,
      (Set.Finite.pi' fun i => Set.Finite.pi' fun _ => a1_holds m m0 _ (M i)).subset fun t h i a => congrFun (congrFun h i) a⟩
    · by_cases z : D (curvePointOfPlace U W) = 0
      · exact z.trans (by_contra fun z' => z' (z.symm.trans (congrArg D (normalizerActionOnPoints_injective g1 (a₂ := curvePointOfPlace U W) (fx _ a (.inr (mem_support_iff.2 (Ne.symm z'))))).symm)))
      · exact congrArg D (fx W (pl_smul_iff.1 a) (.inr (mem_support_iff.2 z))).symm
    refine (congrArg σ (degreeZeroCorrection_mapDomain g1 (fx Q vQ (.inl rfl)))).trans (DFunLike.congr_fun (addHom_ext (f := σ.comp (mapDomain.addMonoidHom (normalizerActionOnPoints g1))) (g := (Φ).comp σ) ?_) (degreeZeroCorrection U Q D))
    rintro ⟨W⟩ z
    refine funext₂ fun i a => (congrFun (congrFun (congrArg σ mapDomain_single) i) a).trans ((σ1 (g • W) z i a).trans (.trans ?_ (congrArg (F i) (σ1 W z i a)).symm))
    rw [map_zsmul, ← s3_fr (vx i).1 rd (R i) (g3 (i, a) trivial) (n := m) _ (M i), mul_smul, inv_smul_smul, mul_smul]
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
end ProPGrothendieck.CurvesOverTowers.N
