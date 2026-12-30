import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.PoleOrder
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem a1_red (p2 : p ≠ 2) {g h : Rb p} (g0 : g ≠ 0) (h0 : h ≠ 0) (e : a1_d h = a1_d g) : ∃ c : PrimeFieldAlgClosure p, h - c • g ≠ 0 → a1_d (h - c • g) < a1_d g := by
  have de (u : (PrimeFieldAlgClosure p)[X]) : (expand (PrimeFieldAlgClosure p) 2 u).degree = u.degree + u.degree := by
    by_cases z : u = 0
    · simp [z]
    rw [degree_eq_natDegree z, degree_eq_natDegree ((expand_ne_zero two_pos).2 z), natDegree_expand, mul_two, Nat.cast_add]
  have k (u v : (PrimeFieldAlgClosure p)[X]) (n : aeval a1_Y u + aeval a1_Y v * (a1_S : Rb p) ≠ 0) : (expand (PrimeFieldAlgClosure p) 2 u + expand (PrimeFieldAlgClosure p) 2 v * X ^ p).degree = (a1_d (aeval a1_Y u + aeval a1_Y v * (a1_S : Rb p)) : WithBot ℕ) :=
    (degree_add_eq_max_of_parity p2 (de u) (by rw [degree_mul, de, degree_X_pow])).trans (poleOrder_aeval_add_aeval_mul p2 u v (by by_contra! z; simp [z] at n)).2.symm
  obtain ⟨u, v, rfl⟩ := exists_eq_aeval_add_aeval_mul₂ g
  obtain ⟨u', v', rfl⟩ := exists_eq_aeval_add_aeval_mul₂ h
  have a := k u v g0
  have b := k u' v' h0
  rw [e] at b
  set G := expand (PrimeFieldAlgClosure p) 2 u + expand (PrimeFieldAlgClosure p) 2 v * X ^ p with hG
  set H := expand (PrimeFieldAlgClosure p) 2 u' + expand (PrimeFieldAlgClosure p) 2 v' * X ^ p with hH
  have G0 : G ≠ 0 := degree_ne_bot.1 (by simp [a])
  have H0 : H ≠ 0 := degree_ne_bot.1 (by simp [b])
  have c0 := div_ne_zero (leadingCoeff_ne_zero.2 H0) (leadingCoeff_ne_zero.2 G0)
  have l := degree_sub_lt_left (p := H) (q := C (H.leadingCoeff / G.leadingCoeff) * G) (by rw [degree_C_mul c0, a, b]) H0 (by rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 G0)])
  generalize H.leadingCoeff / G.leadingCoeff = c at l
  have q : aeval a1_Y u' + aeval a1_Y v' * (a1_S : Rb p) - c • (aeval a1_Y u + aeval a1_Y v * a1_S) = aeval a1_Y (u' - C c * u) + aeval a1_Y (v' - C c * v) * a1_S := by
    simp only [map_sub, map_mul, aeval_C, Algebra.smul_def]; ring
  refine ⟨c, fun n => ?_⟩
  rw [q] at n ⊢
  rw [← Nat.cast_lt (α := WithBot ℕ), ← k _ _ n, ← b]
  refine lt_of_eq_of_lt (congrArg degree ?_) l
  simp only [hG, hH, map_sub, map_mul, expand_C]; ring
theorem exists_mem_poleOrder_le_finrank_add (p2 : p ≠ 2) (I : Ideal (Rb p)) [Module.Finite (PrimeFieldAlgClosure p) (Rb p ⧸ I)] : ∃ g ∈ I, g ≠ 0 ∧ a1_d g ≤ Module.finrank (PrimeFieldAlgClosure p) (Rb p ⧸ I) + 2 + p := by
  set n := Module.finrank (PrimeFieldAlgClosure p) (Rb p ⧸ I) / 2 + 1 with hn
  let a := (aeval (a1_Y : Rb p)).toLinearMap ∘ₗ (degreeLT (PrimeFieldAlgClosure p) n).subtype
  obtain ⟨⟨u, v⟩, h, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := (Ideal.Quotient.mkₐ (PrimeFieldAlgClosure p) I).toLinearMap ∘ₗ a.coprod (LinearMap.mulRight _ a1_S ∘ₗ a)) (by
    rw [Module.finrank_prod, (degreeLTEquiv (PrimeFieldAlgClosure p) n).finrank_eq, Module.finrank_fin_fun]; omega))
  obtain ⟨n0, e⟩ := poleOrder_aeval_add_aeval_mul p2 u.1 v.1 (by by_contra! q; exact z (Prod.ext (Subtype.ext q.1) (Subtype.ext q.2)))
  refine ⟨_, Ideal.Quotient.eq_zero_iff_mem.1 h, n0, le_trans (b := n + n + p) (Nat.cast_le (α := WithBot ℕ).1 (e.trans_le ?_)) (by omega)⟩
  have b := (mem_degreeLT.1 u.2).le
  have c := (mem_degreeLT.1 v.2).le
  exact max_le ((add_le_add b b).trans (by norm_cast; omega)) (add_le_add (add_le_add c c) le_rfl)
theorem exists_divisorIdeal_eq_span_of_principal {G : QuadraticArtinSchreierPoint p →₀ ℤ} (e : 0 ≤ G) (h : G ∈ PrincipalDivisors₃ p) : ∃ g ≠ 0, mE G = Ideal.span {g} := by
  have ne {E : QuadraticArtinSchreierPoint p →₀ ℤ} (e : 0 ≤ E) {g} (h : mE E = Ideal.span {g}) : g ≠ 0 := fun z => (exists_divisorIdeal_mul_eq_span E e).elim fun n ⟨_, g0, q⟩ => g0 (by simpa [h, z] using q.symm)
  obtain ⟨P, Q, a, b, P0, Q0, ha, hb, q⟩ : ∃ P Q a b, 0 ≤ P ∧ 0 ≤ Q ∧ mE P = Ideal.span {a} ∧ mE Q = Ideal.span {b} ∧ P = Q + G := by
    clear e
    induction h using AddSubgroup.closure_induction with
    | mem E h => obtain ⟨e, g, h⟩ := h; exact ⟨E, 0, g, 1, e, le_rfl, h, by simp [mE], by simp⟩
    | zero => exact ⟨0, 0, 1, 1, le_rfl, le_rfl, by simp [mE], by simp [mE], by simp⟩
    | add E F _ _ u v =>
      obtain ⟨_, Q, a, b, P0, Q0, ha, hb, rfl⟩ := u
      obtain ⟨_, Q', a', b', P1, Q1, ha', hb', rfl⟩ := v
      exact ⟨_, _, a * a', b * b', add_nonneg P0 P1, add_nonneg Q0 Q1, by rw [a1_add P0 P1, ha, ha', Ideal.span_singleton_mul_span_singleton], by rw [a1_add Q0 Q1, hb, hb', Ideal.span_singleton_mul_span_singleton], by abel⟩
    | neg E _ u => obtain ⟨_, Q, a, b, P0, Q0, ha, hb, rfl⟩ := u; exact ⟨_, _, b, a, Q0, P0, hb, ha, by abel⟩
  rw [q, a1_add Q0 e, hb] at ha
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.mul_le_left (ha.ge (Ideal.mem_span_singleton_self a)))
  have := (Ideal.span_singleton_mul_right_inj (ne Q0 hb)).1 (ha.trans (Ideal.span_singleton_mul_span_singleton b g).symm)
  exact ⟨g, ne e this, this⟩
theorem exists_effective_class_eq_neg {E : QuadraticArtinSchreierPoint p →₀ ℤ} (e : 0 ≤ E) {g : Rb p} (g0 : g ≠ 0) (h : g ∈ mE E) : ∃ F : QuadraticArtinSchreierPoint p →₀ ℤ, 0 ≤ F ∧ mE (E + F) = Ideal.span {g} ∧ (F : DivisorClassGroup₂ p) = -E := by
  obtain ⟨J, hJ⟩ := a1_div e ((Ideal.span_singleton_le_iff_mem _).2 h)
  obtain ⟨F, f, rfl⟩ := a1_fac J fun z => g0 (by simpa [z] using hJ)
  have := (a1_add e f).trans hJ.symm
  exact ⟨F, f, this, eq_neg_of_add_eq_zero_right ((QuotientAddGroup.eq_zero_iff (E + F)).2 (AddSubgroup.subset_closure ⟨add_nonneg e f, g, this⟩))⟩
theorem a1_min (p2 : p ≠ 2) (c : DivisorClassGroup₂ p) : ∃ E : QuadraticArtinSchreierPoint p →₀ ℤ, 0 ≤ E ∧ E = c ∧ E.degree ≤ 2 + p ∧ ∀ F : QuadraticArtinSchreierPoint p →₀ ℤ, 0 ≤ F → F = c → F.degree = E.degree → F = E := by
  have ne {E : QuadraticArtinSchreierPoint p →₀ ℤ} (e : 0 ≤ E) : ∃ g, g ∈ mE E ∧ g ≠ 0 := (exists_divisorIdeal_mul_eq_span E e).elim fun n ⟨g, g0, h⟩ => ⟨g, Ideal.mul_le_left (h.ge (Ideal.mem_span_singleton_self g)), g0⟩
  obtain ⟨D, d, rfl⟩ : ∃ D : QuadraticArtinSchreierPoint p →₀ ℤ, 0 ≤ D ∧ c = -D := by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨g, h, g0⟩ := ne (posPart_nonneg c)
    obtain ⟨F, f, -, e⟩ := exists_effective_class_eq_neg (posPart_nonneg c) g0 h
    exact ⟨F + c⁻, add_nonneg f (negPart_nonneg c), by rw [QuotientAddGroup.mk_add, e, neg_add, neg_neg, ← sub_eq_add_neg, ← QuotientAddGroup.mk_sub, posPart_sub_negPart]⟩
  obtain ⟨g, ⟨h, g0⟩, mn⟩ := (measure a1_d).wf.has_min {g | g ∈ mE D ∧ g ≠ 0} (ne d)
  obtain ⟨E, e, q, cl⟩ := exists_effective_class_eq_neg d g0 h
  have dg {E : QuadraticArtinSchreierPoint p →₀ ℤ} {g} (e : 0 ≤ E) (g0 : g ≠ 0) (q : mE (D + E) = Ideal.span {g}) : (a1_d g : ℤ) = D.degree + E.degree := by rw [← a1_df g0, ← q, a1_deg _ (add_nonneg d e), map_add]
  have := a0_fin g0 h
  have k := dg e g0 q
  refine ⟨E, e, cl, ?_, fun F f cf df => ?_⟩
  · obtain ⟨w, w1, w0, l⟩ := exists_mem_poleOrder_le_finrank_add p2 (mE D)
    have : a1_d g ≤ a1_d w := not_lt.1 (mn w ⟨w1, w0⟩)
    have := a1_deg D d
    omega
  · obtain ⟨w, w0, r⟩ := exists_divisorIdeal_eq_span_of_principal (add_nonneg d f) ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_add, cf, add_neg_cancel]))
    have := dg f w0 r
    obtain ⟨a, ha⟩ := a1_red p2 g0 w0 (by omega)
    have w1 : w ∈ mE D := Ideal.mul_le_left ((r.symm.trans (a1_add d f)).le (Ideal.mem_span_singleton_self w))
    obtain rfl : w = a • g := sub_eq_zero.1 (by_contra fun n => mn _ ⟨sub_mem w1 (Submodule.smul_of_tower_mem _ a h), n⟩ (ha n))
    rw [Algebra.smul_def, Ideal.span_singleton_mul_left_unit ((Ne.isUnit (left_ne_zero_of_smul w0)).map _)] at r
    exact add_left_cancel (a1_inj (add_nonneg d f) (add_nonneg d e) (r.trans q.symm))
theorem a1_holds : A1 := by
  classical
  intro p _ p2 n n0 F mv
  have hp : p.Prime := Fact.out
  let φ := iterateFrobenius (PrimeFieldAlgClosure p) p n
  let f : QuadraticArtinSchreierPoint p → QuadraticArtinSchreierPoint p := fun x => ⟨(φ x.1.1, φ x.1.2), by simp only [← map_pow, ← map_sub, x.2]⟩
  have fi : f.Injective := fun x y e => Subtype.ext (Prod.ext (φ.injective (congrArg (·.1.1) e)) (φ.injective (congrArg (·.1.2) e)))
  have FE (E : QuadraticArtinSchreierPoint p →₀ ℤ) : F E = E.mapDomain f := DFunLike.congr_fun (Finsupp.addHom_ext' (f := F.toAddMonoidHom.comp (QuotientAddGroup.mk' _)) (g := (QuotientAddGroup.mk' _).comp (Finsupp.mapDomain.addMonoidHom f))
    fun x => AddMonoidHom.ext_int ((mv x (f x) rfl).trans (congrArg _ Finsupp.mapDomain_single.symm))) E
  have it (k : ℕ) x : (f^[k] x).1 = (x.1.1 ^ (p ^ n) ^ k, x.1.2 ^ (p ^ n) ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', pow_succ, pow_mul, pow_mul]; exact congrArg (Prod.map φ φ) ih
  have fz : {a : PrimeFieldAlgClosure p | a ^ (p ^ n) ^ (2 + p).factorial = a}.Finite := (finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (PrimeFieldAlgClosure p) (one_lt_pow₀ (one_lt_pow₀ hp.one_lt n0) (Nat.factorial_ne_zero _)))).subset fun a h => by simpa [sub_eq_zero] using h
  have fS : {x | f^[(2 + p).factorial] x = x}.Finite := ((fz.prod fz).preimage Subtype.val_injective.injOn).subset fun x h => Prod.ext_iff.1 ((it _ x).symm.trans (congrArg Subtype.val h))
  refine ((Set.finite_Icc 0 (Finsupp.indicator fS.toFinset fun _ _ => (2 + p : ℤ))).image (↑)).subset fun c hc => ?_
  obtain ⟨E, e, rfl, b, u⟩ := a1_min p2 c
  have iv := u _ (Finsupp.mapDomain_nonneg e) ((FE E).symm.trans hc) (Finsupp.degree_mapDomain f E)
  have le x (h : x ∈ E.support) : E x ≤ 2 + p := (Finset.single_le_sum (fun i _ => e i) h).trans b
  have cd : E.support.card ≤ 2 + p := by
    have := (Finset.card_nsmul_le_sum E.support E 1 fun x h => lt_of_le_of_ne (e x) (Finsupp.mem_support_iff.1 h).symm).trans b
    simp at this; omega
  refine ⟨E, ⟨e, fun x => ?_⟩, rfl⟩
  rw [Finsupp.indicator_apply]
  by_cases h : x ∈ E.support
  · have mp : Set.MapsTo f E.support E.support := fun y hy => Finsupp.mem_support_iff.2 (by rw [← iv, Finsupp.mapDomain_apply_of_injective fi]; exact Finsupp.mem_support_iff.1 hy)
    let π : Equiv.Perm (E.support : Set (QuadraticArtinSchreierPoint p)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (mp.restrict_inj.2 fi.injOn))
    have : π ^ (2 + p).factorial = 1 := orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_card.trans (by rw [Fintype.card_perm]; exact Nat.factorial_dvd_factorial (by simpa using cd)))
    rw [dif_pos (fS.mem_toFinset.2 ((mp.coe_iterate_restrict ⟨x, h⟩ _).symm.trans (congrArg Subtype.val ((congrFun (Equiv.Perm.coe_pow π _) _).symm.trans (DFunLike.congr_fun this _)))))]
    exact le x h
  · rw [Finsupp.notMem_support_iff.1 h]; split_ifs <;> positivity
end ProPGrothendieck.CurvesOverTowers
