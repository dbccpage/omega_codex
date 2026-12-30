import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] {V : ValuationSubring Ω}
theorem eq_one_of_valuation_sub_lt_valuation (n : ∀ m : ℕ, m ≠ 0 → V.valuation m = 1) {d : Ω ≃ₐ[F] Ω} (h : ∀ r ≠ 0, V.valuation (d r - r) < V.valuation r) : d = 1 := AlgEquiv.ext fun x => by_contra fun e => by
  obtain ⟨m, m0, o⟩ : ∃ m ≠ 0, (d ^ m) x = x := by
    obtain ⟨a, -, b, -, u, v⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo (f := fun m : ℕ => (d ^ m) x) (fun m _ => mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), by
      rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩) ((minpoly F x).rootSet_finite Ω)
    exact ⟨b - a, by omega, (d ^ a).injective (by rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' u.le, v])⟩
  have y0 : d x - x ≠ 0 := sub_ne_zero.2 e
  have k : ∀ i, V.valuation ((d ^ i) (d x - x) - (d x - x)) < V.valuation (d x - x) := fun i => by
    induction i with
    | zero => simpa [zero_lt_iff] using y0
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((d ^ i) (d x - x))]
      exact V.valuation.map_add_lt ((h _ (by simpa only [ne_eq, map_eq_zero] using y0)).trans_eq (V.valuation.map_eq_of_sub_lt ih)) ih
  have := V.valuation.map_sum_lt (s := .range m) (by simpa using y0) fun i _ => k i
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => show _ = (d ^ (i + 1)) x - (d ^ i) x by rw [map_sub, pow_succ]; rfl, Finset.sum_range_sub fun i => (d ^ i) x, o] at this
  rw [pow_zero, AlgEquiv.one_apply, sub_self, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, n m m0, one_mul] at this
  exact this.false
theorem exists_valuation_pow_eq_valuation_algebraMap (r : Ω) : ∃ n ≠ 0, ∃ w : F, V.valuation r ^ n = V.valuation (algebraMap F Ω w) := by
  classical
  obtain rfl | r0 := eq_or_ne r 0
  · exact ⟨1, one_ne_zero, 0, by simp⟩
  obtain ⟨q, q0, e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) r
  have k : ∀ i j, i < j → j ∈ q.support → V.valuation (algebraMap F Ω (q.coeff i) * r ^ i) = V.valuation (algebraMap F Ω (q.coeff j) * r ^ j) →
      ∃ n ≠ 0, ∃ w : F, V.valuation r ^ n = V.valuation (algebraMap F Ω w) := fun i j l m o => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l.le
    refine ⟨n, by omega, q.coeff i / q.coeff (i + n), ?_⟩
    rw [pow_add, mul_comm (r ^ i), ← mul_assoc, map_mul, map_mul] at o
    rw [map_div₀, map_div₀, mul_right_cancel₀ (by simp [r0]) o, map_mul, map_pow, mul_div_cancel_left₀ _ (by simpa using m)]
  obtain ⟨j, m, w⟩ := q.support.exists_max_image (fun i => V.valuation (algebraMap F Ω (q.coeff i) * r ^ i)) (support_nonempty.2 q0)
  by_contra n
  have := V.valuation.map_sum_eq_of_lt m fun i o => (w i (Finset.mem_sdiff.1 o).1).lt_of_ne fun u => n ((lt_or_gt_of_ne (by simpa using (Finset.mem_sdiff.1 o).2)).elim
    (k i j · m u) (k j i · (Finset.mem_sdiff.1 o).1 u.symm))
  rw [aeval_def, eval₂_eq_sum, sum_def] at e
  rw [e, map_zero, eq_comm] at this
  simp [r0, mem_support_iff.1 m] at this
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem eq_one_of_sq_dvd_sub_one_of_isOfFinOrder {u : ℤ_[p]} (h : (p : ℤ_[p]) ^ 2 ∣ u - 1) (f : IsOfFinOrder u) : u = 1 := by_contra fun n => by
  obtain ⟨q, q1, m, e⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 n)
  have m0 : 0 < m := Nat.pos_of_mul_pos_left (e ▸ f.orderOf_pos)
  have s := mul_geom_sum (u ^ m) q
  rw [← pow_mul, mul_comm m, ← e, pow_orderOf_eq_one, sub_self, mul_eq_zero, or_iff_right (sub_ne_zero.2 (pow_ne_one_of_lt_orderOf m0.ne' (e ▸ lt_mul_left m0 q1.one_lt)))] at s
  have d := Finset.dvd_sum (s := .range q) fun i _ => h.trans (sub_one_dvd_pow_sub_one u (m * i))
  simp only [Finset.sum_sub_distrib, pow_mul, s, Finset.sum_const, Finset.card_range, zero_sub, dvd_neg, nsmul_one] at d
  exact hp.1.not_isUnit (q1.squarefree p (sq p ▸ Int.natCast_dvd_natCast.1 (by exact_mod_cast (PadicInt.pow_p_dvd_int_iff 2 q).1 (by exact_mod_cast d))))
variable (p) in
theorem exists_fixing_not_isOfFinOrder_cyclotomic (K κ : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (T : Finset κ) :
    ∃ σ : κ ≃ₐ[K] κ, (∀ y ∈ T, σ y = y) ∧ ¬ IsOfFinOrder (ck p σ) := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  let := ((algebraMap K κ).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K κ := .of_algebraMap_eq fun _ => rfl
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic (Algebra.IsAlgebraic.trans ℚ_[p] K κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] κ).injective
  let ι := IsAlgClosure.equiv ℚ_[p] κ (PadicAlgCl p)
  obtain ⟨B, b⟩ := Module.Finite.fg_top (R := ℚ_[p]) (M := K)
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (p ^ 2)
  obtain ⟨τ, -, a, n⟩ := (ine_holds₂ p).2 ((insert ζ (T ∪ B.image (algebraMap K κ))).image ι)
  have f : ∀ y ∈ insert ζ (T ∪ B.image (algebraMap K κ)), ι.symm (τ (ι y)) = y := fun y m => ι.symm_apply_eq.2 (a _ (Finset.mem_image_of_mem _ m))
  let σ : κ ≃ₐ[K] κ := .ofRingEquiv (f := ((ι.trans τ).trans ι.symm).toRingEquiv) fun c => LinearMap.eqOn_span' (s := (B : Set K)) (f := (((ι.trans τ).trans ι.symm).toAlgHom.comp
    (IsScalarTower.toAlgHom ℚ_[p] K κ)).toLinearMap) (g := (IsScalarTower.toAlgHom ℚ_[p] K κ).toLinearMap) (fun c m => f _ (by simp [show c ∈ B from m])) (b.ge trivial)
  refine ⟨σ, fun y m => f y (by simp [m]), fun o => n ((CurvesBelowTowersStatements.chi_eq p ι.toRingEquiv.toRingHom σ.toRingEquiv τ.toRingEquiv fun c => ι.apply_symm_apply _).trans (Units.ext (eq_one_of_sq_dvd_sub_one_of_isOfFinOrder ?_ o)))⟩
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp.1.one_lt⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]
  exact ZMod.val_injective _ (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p σ.toRingEquiv ζ z.pow_eq_one).symm.trans ((f ζ (by simp)).trans (by rw [ZMod.val_one, pow_one]))))
variable {Q : Type} [Group Q] [TopologicalSpace Q]
theorem toAdd_eq_mul_of_padicPow {y w : Q} {u} (h : IsPadicPower₅ p y u w) {l : Q →* Multiplicative ℤ_[p]} (c : Continuous l) : (l w).toAdd = u * (l y).toAdd := by
  obtain ⟨e, e1, rfl, rfl⟩ := h
  exact congrFun (PadicInt.denseRange_natCast.equalizer (g := fun u => (l (e (.ofAdd u))).toAdd) (h := fun u => u * (l (e (.ofAdd 1))).toAdd) (by fun_prop) (by fun_prop)
    (funext fun n => by simp [← nsmul_eq_mul, ← toAdd_pow, ← map_pow, ← ofAdd_nsmul])) u
theorem eq_one_of_padicPow_one [T2Space Q] {w : Q} {u} (h : IsPadicPower₅ p 1 u w) : w = 1 := by
  obtain ⟨e, e1, e2, rfl⟩ := h
  exact congrFun (PadicInt.denseRange_natCast.equalizer (g := fun u => e (.ofAdd u)) (h := fun _ => 1) (by fun_prop) (by fun_prop)
    (funext fun n => show e (.ofAdd (n : ℤ_[p])) = 1 by rw [← nsmul_one n, ofAdd_nsmul, map_pow, e2, one_pow])) u
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q} (mk : IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e)
include mk hP
theorem eq_top_of_isClosed_of_conj_marks_mem {H : Subgroup Q} (c : IsClosed (H : Set Q)) (h : ∀ i, ∃ y ∈ H, IsConj y (x i)) : H = ⊤ := by
  rw [show H = _ from ProfiniteGrp.closedSubgroup_eq_sInf_open (G := Q) ⟨H, c⟩, sInf_eq_top]
  rintro U ⟨o, l⟩
  obtain ⟨N, m⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o U.one_mem
  obtain ⟨e, i⟩ := hP N.toOpenSubgroup
  have g : IsPGroup p (Q ⧸ N.toSubgroup) := .of_card i
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain t | ⟨M, a, b⟩ := eq_top_or_exists_le_coatom (U.map (QuotientGroup.mk' N.toSubgroup))
  · rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' N.toSubgroup) (H := U) ((QuotientGroup.ker_mk' _).le.trans m), t, Subgroup.comap_top]
  have := g.isNilpotent
  have := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent a
  have d := QuotientGroup.discreteTopology N.isOpen
  have := (mk.2.2 _ (g.to_quotient M) 1 (by simp [List.prod_eq_one])).unique (y₁ := (QuotientGroup.mk' M).comp (QuotientGroup.mk' _)) (y₂ := 1)
    ⟨((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp (QuotientGroup.mk' M), funext fun i => let ⟨y, u, v⟩ := h i
      isConj_one_right.1 ((congrArg (IsConj · _) ((QuotientGroup.eq_one_iff _).2 (b ⟨y, l u, rfl⟩))).mp (((QuotientGroup.mk' M).comp (QuotientGroup.mk' _)).map_isConj v))⟩ ⟨.const 1, rfl⟩
  exact (a.1 (top_unique (QuotientGroup.mk_surjective.forall.2 fun y _ => (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun this y)))).elim
omit hp in
theorem hopfian_injective_of_continuous_surjective {β : Q →* Q} (c : Continuous β) (s : Function.Surjective β) : Function.Injective β := (injective_iff_map_eq_one β).2 fun y o => by_contra fun n0 => by
  obtain ⟨N, m⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y)) (Ne.symm n0)
  obtain ⟨e, i⟩ := hP N.toOpenSubgroup
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have d := QuotientGroup.discreteTopology N.isOpen
  have : Finite {t : Q →* Q ⧸ N.toSubgroup // IsLocallyConstant t} := .of_injective (fun t => t.1 ∘ x) fun t u a => Subtype.ext ((mk.2.2 _ (.of_card i) (u.1 ∘ x)
    (by rw [← List.map_ofFn, ← map_list_prod, mk.2.1, map_one])).unique ⟨t.2, a⟩ ⟨u.2, rfl⟩)
  obtain ⟨t, a⟩ := Finite.surjective_of_injective (f := fun t : {t : Q →* Q ⧸ N.toSubgroup // IsLocallyConstant t} => ⟨t.1.comp β, t.2.comp_continuous c⟩)
    (fun t u a => Subtype.ext ((MonoidHom.cancel_right s).1 (congrArg Subtype.val a))) ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩
  exact m ((QuotientGroup.eq_one_iff y).1 ((DFunLike.congr_fun (congrArg Subtype.val a) y).symm.trans (by simp [o]))) rfl
end ProPGrothendieck.MarkedLine
