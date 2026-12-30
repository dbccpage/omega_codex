import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.EulerProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusPlaces.FixedPeriodicPlaces

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Polynomial Module Filter AbsoluteGrothendieck.ClassGroupPTorsion
open scoped Classical
theorem exists_prime_dvd_root_pow_sub_one {P : ℤ[X]} (mo : P.Monic) {q : ℕ} (hq : q.Prime) (n : ¬ (q : ℤ) ∣ P.coeff 0) : ∃ r ≠ 0, ∀ (O : Type) [CommRing O] (b : O), aeval b P = 0 → (q : O) ∣ b ^ r - 1 := by
  have := Fact.mk hq
  let f := Int.castRingHom (ZMod q)
  have := (AdjoinRoot.powerBasis' (mo.map f)).finite
  have : Finite (AdjoinRoot (P.map f)) := Module.finite_of_finite (ZMod q)
  have u : IsUnit (AdjoinRoot.mk (P.map f) X) := isUnit_of_mul_isUnit_left (y := AdjoinRoot.mk _ (P.map f).divX) (by
    rw [← map_mul, eq_sub_of_add_eq (X_mul_divX_add (P.map f)), map_sub, AdjoinRoot.mk_self, zero_sub]
    exact (((Ne.isUnit (by rwa [coeff_map, Ne, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd])).map C).map _).neg)
  obtain ⟨r, r0, e⟩ := (isOfFinOrder_of_finite u.unit).exists_pow_eq_one
  obtain ⟨V, h⟩ := AdjoinRoot.mk_eq_mk.1 (show AdjoinRoot.mk (P.map f) (X ^ r) = AdjoinRoot.mk _ 1 by simpa using congrArg Units.val e)
  obtain ⟨V, rfl⟩ := map_surjective f ZMod.intCast_surjective V
  obtain ⟨U, k⟩ := (C_dvd_iff_dvd_coeff (q : ℤ) (X ^ r - 1 - P * V)).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 ((coeff_map f i).symm.trans (by simp [h]))
  exact ⟨r, r0.ne', fun O _ b o => ⟨aeval b U, by simpa [o] using congrArg (aeval b) k⟩⟩
theorem nz_co {K : Type} [Field K] {Q : K} (Q0 : Q ≠ 0) (P : K[X]) {n} (l : P.natDegree ≤ n) : PowerSeries.coeff n ((P : PowerSeries K) * PowerSeries.mk fun n => Q ^ n) = Q ^ n * P.eval Q⁻¹ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, eval_eq_sum_range' (Nat.lt_succ_of_le l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i m => by rw [coeff_coe, PowerSeries.coeff_mk, pow_sub₀ _ Q0 (Nat.le_of_lt_succ (Finset.mem_range.1 m)), inv_pow]; ring
theorem exists_prime_pow_dvd_classNumber_growth {Q G n₀ m : ℕ} (Q0 : Q ≠ 0) (a : ℕ → ℕ → ℕ) (S h : ℕ → ℕ) (hr : ∀ r, 1 ≤ r → (a r 0 : ℂ) = 1 ∧ ∀ n : ℕ, (n : ℂ) * a r n = ∑ m ∈ Finset.Icc 1 n, (S (r * m) : ℂ) * a r (n - m))
    (hc : ∀ r, 1 ≤ r → ∀ n ≥ n₀, a r n * (Q ^ r) ^ G = h r * (Q ^ r) ^ n) (hd : ∃ n, m ≤ n + 1 ∧ a 1 (n + 1) ≠ a 1 n * Q) : ∃ t : ℤ, t ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ∣ t → ∃ r ≠ 0, ∀ j ≠ 0, ∀ k, q ^ (m * k) ∣ h (r * j * q ^ k) := by
  have QC : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Q0
  obtain ⟨L, L0, L1⟩ : ∃ L : ℤ[X], L.coeff 0 = 1 ∧ ∀ n, L.coeff (n + 1) = a 1 (n + 1) - a 1 n * Q := ⟨PowerSeries.trunc (n₀ + 1) (.mk fun n => n.casesOn 1 fun n => a 1 (n + 1) - a 1 n * Q), by simp [PowerSeries.coeff_trunc], fun n => by
    rw [PowerSeries.coeff_trunc]; split_ifs with o
    · simp
    · rw [Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos Q0.bot_lt 1) G) (show a 1 (n + 1) * _ = a 1 n * Q * _ by rw [hc 1 le_rfl _ (by omega), mul_right_comm, hc 1 le_rfl _ (by omega)]; ring)]; simp⟩
  obtain ⟨s, sc, es⟩ := exists_eq_linearFactorProduct (L.map (Int.castRingHom ℂ)) (by rw [← coeff_zero_eq_eval_zero, coeff_map, L0, map_one])
  have ij : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have rt : ∀ b ∈ s, aeval b L.reverse = 0 := fun b o => by
    have b0 : b ≠ 0 := by
      rintro rfl
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem o
      have := natDegree_linearFactorProduct_le t
      rw [es, linearFactorProduct_cons, Multiset.card_cons] at sc; simp at sc; omega
    let := invertibleOfNonzero (inv_ne_zero b0)
    have := (eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) b⁻¹ L).2 (by rw [← eval_map, es, P_eval]; exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, o, by simp [b0]⟩))
    rwa [invOf_eq_inv, inv_inv] at this
  have mo : L.reverse.Monic := by rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (L0 ▸ one_ne_zero), L0]
  have e1 : PowerSeries.mk (fun n => (a 1 n : ℂ)) = linearFactorProduct s * PowerSeries.mk fun n => (Q : ℂ) ^ n := by
    have : PowerSeries.mk (fun n => (a 1 n : ℂ)) * (1 - PowerSeries.C (Q : ℂ) * PowerSeries.X) = (linearFactorProduct s : PowerSeries ℂ) := by
      rw [← es]; ext n
      cases n with
      | zero => simp [L0, (hr 1 le_rfl).1]
      | succ n => rw [coeff_succ_mul_one_sub_C_mul_X]; simp [L1]
    rw [← this, mul_assoc, mul_comm (1 - _), geometric_mul_one_sub_C_mul_X, mul_one]
  have two := fun (s : Multiset ℂ) (c : ℂ) => isLogDerivativeSeries_mul (isLogDerivativeSeries_prod s) (isLogDerivativeSeries_geometric c)
  simp only [seriesWithoutConstantTerm_add, ← P_coe] at two
  have hR := fun r o => isLogDerivativeSeries_of_recurrence (fun n => (a r n : ℂ)) (fun m => S (r * m)) (hr r o).1 (hr r o).2
  have hS := eq_of_seriesWithoutConstantTerm_eq (isLogDerivativeSeries_unique_right (e1 ▸ hR 1 le_rfl) (two s _))
  have ev : ∀ r, 1 ≤ r → (h r : ℂ) * (Q ^ r) ^ s.card = (Q ^ r) ^ G * (s.map fun b => (Q : ℂ) ^ r - b ^ r).prod := fun r o => by
    have h3 := two (s.map (· ^ r)) (Q ^ r)
    rw [show seriesWithoutConstantTerm _ = seriesWithoutConstantTerm fun m => (S (r * m) : ℂ) by
      ext m
      rw [seriesWithoutConstantTerm, seriesWithoutConstantTerm, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs with hm
      · rfl
      · have := hS (r * m) (Nat.mul_pos o (by omega))
        simp only [one_mul] at this
        simp [this, pow_mul]] at h3
    have := congrArg (PowerSeries.coeff (n₀ + s.card)) (isLogDerivativeSeries_unique_left (hR r o) h3)
    rw [nz_co (pow_ne_zero r QC) _ ((natDegree_linearFactorProduct_le _).trans (by simp)), PowerSeries.coeff_mk, P_eval] at this
    have c := congrArg (Nat.cast : ℕ → ℂ) (hc r o _ (le_self_add : n₀ ≤ n₀ + s.card))
    push_cast at c
    rw [this, mul_assoc, mul_comm] at c
    rw [← mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero r QC)) c, mul_right_comm, mul_comm, ← Multiset.prod_replicate s.card, ← Multiset.map_const', Multiset.map_map, ← Multiset.prod_map_mul]
    exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun b _ => by simp [sub_mul, QC]))
  have L2 : L ≠ 0 := fun o => by simp [o] at L0
  refine ⟨L.leadingCoeff * Q, mul_ne_zero (leadingCoeff_ne_zero.2 L2) (Nat.cast_ne_zero.2 Q0), fun q hq nd => ?_⟩
  obtain ⟨r, r0, H⟩ := exists_prime_dvd_root_pow_sub_one (mo.mul (monic_X_sub_C (Q : ℤ))) hq (by simpa [mul_coeff_zero] using nd)
  refine ⟨r, r0, fun j j0 k => ?_⟩
  have ms : m ≤ s.card := hd.elim fun n o => o.1.trans (by rw [sc, natDegree_map_eq_of_injective ij]; exact le_natDegree_of_ne_zero (by rw [L1, sub_ne_zero]; exact_mod_cast o.2))
  replace ev := ev (r * j * q ^ k) (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero r0 j0) (pow_ne_zero k hq.ne_zero)))
  refine (pow_dvd_pow q (Nat.mul_le_mul_right k ms)).trans ((Nat.Coprime.pow _ s.card (Nat.Coprime.pow_right (r * j * q ^ k) (hq.coprime_iff_not_dvd.2 fun o => nd (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 o) _)))).dvd_of_dvd_mul_right ?_)
  obtain ⟨z, iz, ez⟩ : ∃ z : ℂ, IsIntegral ℤ z ∧ (s.map fun b => (Q : ℂ) ^ (r * j * q ^ k) - b ^ (r * j * q ^ k)).prod = q ^ (s.card * k) * z := by
    clear ev ms hS e1 es sc
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, isIntegral_one, by simp⟩
    | cons b s ih =>
      obtain ⟨z, i, e⟩ := ih fun b o => rt b (Multiset.mem_cons_of_mem o)
      let β : integralClosure ℤ ℂ := ⟨b, _, mo, rt b (Multiset.mem_cons_self ..)⟩
      have := dvd_sub (H (integralClosure ℤ ℂ) Q (by simp)) (H _ β (by rw [map_mul, show aeval β L.reverse = 0 from Subtype.ext ((aeval_algebraMap_apply ℂ β _).symm.trans (rt b (Multiset.mem_cons_self ..))), zero_mul]))
      rw [sub_sub_sub_cancel_right] at this
      obtain ⟨y, ey⟩ := dvd_sub_pow_of_dvd_sub (this.trans (sub_dvd_pow_sub_pow _ _ j)) k
      have : (((Q : ℂ) ^ r) ^ j) ^ q ^ k - ((b ^ r) ^ j) ^ q ^ k = q ^ (k + 1) * y := congrArg Subtype.val ey
      exact ⟨q * y * z, ((isIntegral_natCast q).mul y.2).mul i, by rw [Multiset.map_cons, Multiset.prod_cons, e, pow_mul b, pow_mul b, pow_mul (Q : ℂ), pow_mul (Q : ℂ), this, Multiset.card_cons]; ring⟩
  have qC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  obtain ⟨y, ey⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (R := ℤ) (x := ((h (r * j * q ^ k) * (Q ^ (r * j * q ^ k)) ^ s.card : ℕ) / q ^ (s.card * k) : ℚ)) (algebraMap ℚ ℂ).injective).1 (by
    rw [eq_ratCast]; push_cast; rw [ev, ez, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ qC)]
    exact (((isIntegral_natCast Q).pow _).pow G).mul iz))
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne_zero)), eq_intCast] at ey
  exact Int.natCast_dvd_natCast.1 (Dvd.intro_left y (by exact_mod_cast ey))
section
variable {M : Type} [AddCommGroup M] {q : ℕ} (T : {x : M | q • x = 0}.Finite)
include T
theorem nz_fib {s t : Set M} (f : t.Finite) (h : ∀ x ∈ s, q • x ∈ t) : s.Finite ∧ s.ncard ≤ t.ncard * {x : M | q • x = 0}.ncard := by
  have i : s.InjOn fun x => (q • x, x - Function.invFun (q • ·) (q • x)) := fun x _ y _ e => by
    have := congrArg Prod.snd e
    simpa only [show q • x = q • y from congrArg Prod.fst e, sub_left_inj] using this
  have m : s.MapsTo (fun x => (q • x, x - Function.invFun (q • ·) (q • x))) (t ×ˢ {x : M | q • x = 0}) := fun x o => ⟨h x o, (smul_sub ..).trans (sub_eq_zero.2 (Function.invFun_eq (f := (q • ·)) ⟨x, rfl⟩).symm)⟩
  exact ⟨.of_injOn m i (f.prod T), (Set.ncard_le_ncard_of_injOn _ m i (f.prod T)).trans_eq (Set.ncard_prod ..)⟩
theorem nz_gl (hq : q.Prime) (F : Module.End ℤ M) (pe : ∀ x, ∃ r ≠ 0, (F ^ r) x = x) (fi : ∀ r ≠ 0, {x | (F ^ r) x = x}.Finite) {m r : ℕ} (r0 : r ≠ 0) (h : ∀ j ≠ 0, ∀ k, q ^ (m * k) ∣ {x | (F ^ (r * j * q ^ k)) x = x}.ncard) :
    q ^ m ≤ {x : M | q • x = 0}.ncard := by
  have := Fact.mk hq
  have pw : ∀ {G : Module.End ℤ M} {x}, G x = x → ∀ i, (G ^ i) x = x := fun o i => by rw [Module.End.pow_apply]; exact Function.iterate_fixed o i
  choose e e0 he using pe
  have T2 := (nz_fib T (s := {x | q • q • x = 0}) T fun _ => id).1
  obtain ⟨j, j0, hj⟩ : ∃ j ≠ 0, ∀ x, q • q • x = 0 → (F ^ j) x = x := ⟨∏ x ∈ T2.toFinset, e x, Finset.prod_ne_zero_iff.2 fun x _ => e0 x, fun x o => (Finset.dvd_prod_of_mem e (T2.mem_toFinset.2 o)).elim fun c q => by rw [q, pow_mul]; exact pw (he x) c⟩
  have n0 := fun k => mul_ne_zero (mul_ne_zero r0 j0) (pow_ne_zero k hq.ne_zero)
  let P := fun k => {x | (F ^ (r * j * q ^ k)) x = x ∧ ∃ i, q ^ i • x = 0}
  have fP : ∀ k, (P k).Finite := fun k => (fi _ (n0 k)).subset fun _ => And.left
  have st : ∀ k, ∀ x ∈ P (k + 1), q • x ∈ P k := fun k x ⟨a, i, b⟩ => by
    refine ⟨?_, i, by rw [smul_comm, b, smul_zero]⟩
    have g : ∀ x, q • q • x = 0 → (F ^ (r * j * q ^ k)) x = x := fun x o => by rw [mul_right_comm, pow_mul']; exact pw (hj x o) _
    rw [pow_succ, ← mul_assoc, pow_mul] at a
    generalize F ^ (r * j * q ^ k) = G at a g ⊢
    have c : ∑ l ∈ Finset.range q, (G ^ l) (G x - x) = 0 := by simpa [a] using LinearMap.congr_fun (geom_sum_mul G q) x
    have d : q ^ (i + 1) • (G x - x) = 0 := by rw [pow_succ', mul_smul, smul_sub, ← map_nsmul, b]; simp
    rw [map_nsmul, ← sub_eq_zero, ← smul_sub]
    generalize G x - x = y at c d
    clear b
    induction i with
    | zero => simpa using d
    | succ i ih =>
      have := congrArg (q ^ i • ·) c
      simp only [Finset.smul_sum, ← map_nsmul, pw (g (q ^ i • y) (by rw [← d, smul_smul, smul_smul]; congr 1; ring)), Finset.sum_const, Finset.card_range, smul_zero] at this
      exact ih (by rwa [pow_succ', mul_smul])
  have up : ∀ k, (P k).ncard ≤ (P 0).ncard * {x : M | q • x = 0}.ncard ^ k := fun k => k.rec (by simp) fun k o => (nz_fib T (fP k) (st k)).2.trans ((Nat.mul_le_mul_right _ o).trans_eq (mul_assoc ..))
  have lo : ∀ k, (q ^ m) ^ k ≤ (P k).ncard := fun k => by
    let A := LinearMap.eqLocus (F ^ (r * j * q ^ k)) .id
    have : Finite A := fi _ (n0 k)
    obtain ⟨K, c⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative A) q (h j j0 k)
    have := (fP k).to_subtype
    rw [← pow_mul, ← c]
    exact Nat.card_le_card_of_injective (fun y : K => (⟨y.1.toAdd.1, y.1.toAdd.2, m * k, congrArg (·.1.toAdd.1) (c ▸ pow_card_eq_one' (x := y))⟩ : P k)) fun y z o => Subtype.ext (Subtype.ext (congrArg (fun t : P k => t.1) o))
  by_contra n
  have t0 : (0 : ℝ) < {x : M | q • x = 0}.ncard := Nat.cast_pos.2 ((Set.ncard_pos T).2 ⟨0, smul_zero q⟩)
  obtain ⟨k, o⟩ := pow_unbounded_of_one_lt ((P 0).ncard : ℝ) ((one_lt_div t0).2 (Nat.cast_lt.2 (not_le.1 n)))
  rw [div_pow, lt_div_iff₀ (pow_pos t0 k)] at o
  exact o.not_ge (by exact_mod_cast (lo k).trans (up k))
end
end ProPGrothendieck.CurvesOverTowers.N
