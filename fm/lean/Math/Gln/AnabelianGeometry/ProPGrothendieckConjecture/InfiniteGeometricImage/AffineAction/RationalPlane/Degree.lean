import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.CombinedWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix ProPGrothendieck.SO.P
theorem rank_pi_le_card_mul_rank {R L T : Type} [CommRing R] [IsDomain R] [AddCommGroup L] [Module R L] [Fintype T] [DecidableEq T] : Module.rank R (T → L) ≤ Fintype.card T * Module.rank R L := by
  have (s : Finset T) : Module.rank R (s.sup fun x => LinearMap.range (LinearMap.single R (fun _ => L) x) : Submodule _ _) ≤ s.card * Module.rank R L := by
    induction s using Finset.cons_induction with
    | empty => exact (rank_bot R _).trans_le zero_le
    | cons x s _ I => rw [Finset.sup_cons, Finset.card_cons, Nat.cast_succ, add_one_mul, add_comm]; exact (Submodule.rank_add_le_rank_add_rank ..).trans (add_le_add (rank_range_le _) I)
  replace this := this .univ
  rwa [Finset.sup_univ_eq_iSup, LinearMap.iSup_range_single, rank_top] at this
set_option maxHeartbeats 600000 in
theorem boundedDegreeOfFiniteRank_holds₂ : BoundedDegreeOfFiniteRank := by
  classical
  rintro k _ _ _ _ _ r a0 μ B ⟨s, t, η, s0, st, rfl, rfl⟩ h ⟨A, m, M, tr, m1, m2, m3⟩
  have η0 := right_ne_zero_of_mul a0
  generalize hd : de (s * η) (t * η) μ B 0 = δ at *
  unfold PowersBoundedDegree
  rw [hd]
  replace hd (x) : δ x = B *ᵥ x + fun a => X * dw (x a) := by simp [← hd, de]
  have ad (N x y) : δ^[N] (x + y) = δ^[N] x + δ^[N] y := by
    induction N generalizing x y with
    | zero => rfl
    | succ N I => simp only [Function.iterate_succ_apply', I, hd, mulVec_add]; funext a; simp only [Pi.add_apply, ← aw_eq_X_mul_dw, map_add]; ring
  have le (f : PolynomialPowerSeries k⟦X⟧) (x) : δ (f • x) = f • δ x + (X * dw f) • x := funext fun a => by simp [hd, mulVec_smul, dw_leibniz]; ring
  have dX (n) : dw (X ^ n : PolynomialPowerSeries k⟦X⟧) = 0 := PowerSeries.ext fun j => Polynomial.ext fun i => by rw [coeff_coeff_dw, coeff_X_pow]; split_ifs <;> simp [Polynomial.coeff_one, apply_ite (derivative (R := k))]
  have xv (n N x) : δ^[N] ((X ^ n : PolynomialPowerSeries k⟦X⟧) • x) = (X ^ n : PolynomialPowerSeries k⟦X⟧) • δ^[N] x := by
    induction N with
    | zero => rfl
    | succ N I => simp [Function.iterate_succ_apply', I, le, dX]
  have hg (N a b i n j) (o : cf i n j (δ^[N] (Pi.single b 1) a) ≠ 0) : n = 0 ∧ (i * s + j * t - N * (t - s : ℤ) : ℤ) * η = μ b - μ a := by
    induction N generalizing a i n j with
    | zero =>
      by_cases e : a = b <;> simp [e, cf, coeff_one, Polynomial.coeff_one, apply_ite (Polynomial.coeff · n), apply_ite (coeff i)] at o
      simp [o, e]
    | succ N I =>
      contrapose! o
      rw [Function.iterate_succ_apply', hd, Pi.add_apply, cf_eq_cl, map_add, mulVec, dotProduct, map_sum, ← aw_eq_X_mul_dw, add_eq_zero_iff_eq_neg, Finset.sum_eq_zero fun c _ => (cf_eq_cl ..).symm.trans <| polynomialPowerSeries_coeff_mul.trans (Finset.sum_eq_zero fun u u1 => Finset.sum_eq_zero fun v v1 =>
        Finset.sum_eq_zero fun w w1 => by_contra fun q => ?_), zero_eq_neg, ← cf_eq_cl]
      · rcases j with _ | j
        · exact (cf_aw i n 0).2
        · exact (cf_aw ..).1.trans (mul_eq_zero_of_right _ (by_contra fun q => o (I _ _ _ _ q).1 (by rw [← (I _ _ _ _ q).2]; push_cast; ring)))
      have a1 := weight_eq_of_coeff_ne_zero h _ _ _ _ _ (left_ne_zero_of_mul q)
      have a2 := I _ _ _ _ (right_ne_zero_of_mul q)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at u1 v1 w1
      exact o (by omega) (by rw [← u1, ← w1]; push_cast at a2 ⊢; linear_combination a1.2 + a2.2)
  let O (N j : ℕ) := ∀ x a, X ^ j ∣ δ^[N] x a
  have li (N j) (o : ∀ n < N, O n (j + 1 - (N - n))) (f : PolynomialPowerSeries k⟦X⟧) (x a) : X ^ (j + 1) ∣ δ^[N] (f • x) a - f * δ^[N] x a := by
    suffices ∀ n ≤ N, ∀ i (f : PolynomialPowerSeries k⟦X⟧), X ^ (j + 1 - (N - n - i)) ∣ δ^[n] (f • δ^[i] x) a - f * δ^[n + i] x a ∨ N < n + i by simpa using this N le_rfl 0 f
    intro n
    induction n with
    | zero => simp
    | succ n I =>
      refine fun l i f => or_iff_not_imp_right.2 fun u => ?_
      have a1 := (I (by omega) (i + 1) f).resolve_right (by omega)
      have a2 := mul_dvd_mul_left X (dvd_add ((I (by omega) i (dw f)).resolve_right (by omega)) (((Nat.sub_sub N n i).symm ▸ o (n + i) (by omega) x a).mul_left (dw f)))
      rw [Function.iterate_succ_apply, le, ad, mul_smul, ← pow_one X, xv, ← Function.iterate_succ_apply' δ, pow_one, Pi.add_apply, add_sub_right_comm, show n + 1 + i = n + (i + 1) by omega]
      rw [sub_add_cancel, ← pow_succ'] at a2
      exact dvd_add ((pow_dvd_pow _ (by omega)).trans a1) ((pow_dvd_pow _ (by omega)).trans a2)
  let R := {z : ℕ × ℕ | O z.1 z.2 ∧ ¬ O z.1 (z.2 + 1) ∧ ∀ n < z.1, O n (z.2 + 1 - (z.1 - n))}
  have lx (z) (o : z ∈ R) (x a) : coeff z.2 (δ^[z.1] x a) = ∑ b, coeff z.2 (δ^[z.1] (Pi.single b 1) a) * constantCoeff (x b) := by
    let F : (Fin r → PolynomialPowerSeries k⟦X⟧) →+ _ := .mk' (fun x => coeff z.2 (δ^[z.1] x a)) fun x y => by rw [ad, Pi.add_apply, map_add]
    refine (congrArg F (pi_eq_sum_univ' x)).trans ((map_sum F ..).trans (Finset.sum_congr rfl fun b _ => (sub_eq_zero.1 ((map_sub ..).symm.trans (X_pow_dvd_iff.1 (li _ _ o.2.2 _ _ a) _ (Nat.lt_succ_self _)))).trans ?_))
    obtain ⟨y, e⟩ := o.1 (Pi.single b 1) a
    simp [e, mul_left_comm (x b), coeff_X_pow_mul', mul_comm (constantCoeff y)]
  obtain ⟨c, hc⟩ : BddAbove ((fun z : ℕ × ℕ => (z.1 * (t - s) - z.2 * t : ℤ)) '' R) := Set.Finite.bddAbove (by_contra fun inf => by
    let _ := (Polynomial.mapRingHom A.val.toRingHom).toAlgebra
    choose f f0 y y1 y2 using fun b => m3 (Pi.single b 1) trivial
    choose S s1 s2 using fun b => Submodule.mem_span_finite_of_mem_span (y1 b)
    let T := Finset.univ.biUnion S
    have up {v : Fin r → _} {j} (n) : (∃ x ∈ M, ∀ a, X ^ j ∣ x a ∧ v a = coeff j (x a)) → ∃ x ∈ M, ∀ a, X ^ (j + n) ∣ x a ∧ v a = coeff (j + n) (x a) := fun ⟨x, o, q⟩ => ⟨_, (m1 x o).2.2 (X ^ n), fun a => by
      simp only [mp, map_pow, map_X, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul, (q a).2, and_true, pow_add, mul_comm (X ^ j)]; exact mul_dvd_mul_left _ (q a).1⟩
    let L : Submodule (Polynomial A) (Fin r → Polynomial k⟦X⟧) := ⟨⟨⟨{v | ∃ j, ∃ x ∈ M, ∀ a, X ^ j ∣ x a ∧ v a = coeff j (x a)}, fun ⟨i, u⟩ ⟨j, w⟩ => let ⟨x, o, q⟩ := up j u; let ⟨y, o', q'⟩ := add_comm j i ▸ up i w
      ⟨i + j, x + y, add_mem o o', fun a => ⟨dvd_add (q a).1 (q' a).1, by simp [(q a).2, (q' a).2]⟩⟩⟩, 0, 0, zero_mem _, by simp⟩, fun c _ ⟨j, x, o, q⟩ => ⟨j, _, (m1 x o).2.2 (C c), fun a => ⟨(q a).1.mul_left _, by simp [mp, (q a).2]; rfl⟩⟩⟩
    have rk : Module.rank (Polynomial A) L ≤ m := rank_le fun U li => by_contra fun l => by
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := U) (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
      choose j hj using fun i => (e i).1.2
      choose x x1 x2 using fun i => Nat.add_sub_cancel' (Finset.le_sup (f := j) (Finset.mem_univ i)) ▸ up (Finset.univ.sup j - j i) (hj i)
      obtain ⟨f, f0, hf⟩ := m2 fun i => ⟨_, x1 i⟩
      refine f0 (funext fun i => PowerSeries.ext fun n => ?_)
      induction n using Nat.strong_induction_on generalizing i with
      | _ n I =>
        refine Fintype.linearIndependent_iff.1 (li.comp _ e.injective) (fun i => coeff n (f i)) (Subtype.ext (funext fun a => ?_)) i
        choose g hg using fun i => (X_pow_dvd_iff (φ := f i)).2 fun n l => I n l i
        choose y hy using fun i => (x2 i a).1
        have := congrArg (coeff (n + Finset.univ.sup j) <| · a) hf
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy, map_sum, hg, map_mul, mp, map_pow, map_X, mul_mul_mul_comm (X ^ n), ← pow_add, coeff_X_pow_mul'] at this
        simp only [le_refl, if_true, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul] at this
        refine .trans ?_ (this.trans (map_zero _))
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, Function.comp, (x2 _ a).2, hy, hg, coeff_X_pow_mul', le_refl, if_true, Nat.sub_self]
        exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def ..).trans (by rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map, RingHom.algebraMap_toAlgebra])
    choose z z1 z2 using fun i : Fin (T.card * m + 1) => (Set.Infinite.natEmbedding _ inf i).2
    have it (N x) (o : x ∈ M) : δ^[N] x ∈ M := Function.Iterate.rec (· ∈ M) o (fun x o => (m1 x o).2.1) N
    obtain ⟨g, g1, i, g2⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent (Polynomial A) fun i (x : T) => (⟨_, (z i).2, _, it (z i).1 x (let ⟨b, _, o⟩ := Finset.mem_biUnion.1 x.2; s1 b o),
      fun a => ⟨(z1 i).1 _ a, rfl⟩⟩ : L) => by
      have := li.cardinal_le_rank.trans (rank_pi_le_card_mul_rank.trans (mul_le_mul_right rk _))
      rw [Cardinal.mk_fin, Fintype.card_coe] at this; norm_cast at this; omega
    obtain ⟨a, b, o⟩ : ∃ a b, coeff (z i).2 (δ^[(z i).1] (Pi.single b 1) a) ≠ 0 := by
      by_contra! o
      exact (z1 i).2.1 fun x a => X_pow_dvd_iff.2 fun j l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (X_pow_dvd_iff.1 ((z1 i).1 x a) j) fun e => by simp [e, lx _ (z1 i) x, o]
    have u (x) (o : x ∈ Submodule.span (PolynomialPowerSeries k⟦X⟧) (S b : Set (Fin r → PolynomialPowerSeries k⟦X⟧))) : ∑ c, (∑ i, g i • coeff (z i).2 (δ^[(z i).1] (Pi.single c 1) a)) * constantCoeff (x c) = 0 := by
      induction o using Submodule.span_induction with
      | mem x o =>
        have := congrArg (fun v => (v ⟨x, Finset.mem_biUnion.2 ⟨b, Finset.mem_univ b, o⟩⟩).1 a) g1
        simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul, lx _ (z1 _) x, Finset.smul_sum] at this
        simp only [Finset.sum_mul, smul_mul_assoc]
        exact Finset.sum_comm.trans this
      | zero => simp
      | add x y _ _ a b => simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, a, b, add_zero]
      | smul c x _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (constantCoeff c), ← Finset.mul_sum, a, mul_zero]
    replace u := u _ (s2 b)
    simp only [fun c => (sub_eq_zero.1 ((map_sub ..).symm.trans (X_dvd_iff.1 (y2 b c)))).symm, Pi.single_apply, mul_ite, mul_one, mul_zero, apply_ite constantCoeff, map_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, constantCoeff_C,
      mul_eq_zero_iff_right (f0 b)] at u
    have mo (i) : ∃ (e : ℕ) (c : k), coeff (z i).2 (δ^[(z i).1] (Pi.single b 1) a) = .C (c • X ^ e) ∧ (c ≠ 0 → (e * s + (z i).2 * t - (z i).1 * (t - s : ℤ) : ℤ) * η = μ b - μ a) := by
      by_cases q : ∃ e n, cf e n (z i).2 (δ^[(z i).1] (Pi.single b 1) a) ≠ 0
      · obtain ⟨e, n, q⟩ := q
        refine ⟨e, cf e 0 (z i).2 (δ^[(z i).1] (Pi.single b 1) a), Polynomial.ext fun n => PowerSeries.ext fun e' => ?_, fun _ => (hg _ _ _ _ _ _ q).2⟩
        simp only [Polynomial.coeff_C, apply_ite (coeff e'), map_smul, coeff_X_pow, map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs with v w
        · rw [v, w]; rfl
        · exact by_contra fun q' => w (by simpa [s0.ne'] using Int.cast_injective (mul_right_cancel₀ η0 ((hg _ _ _ _ _ _ q').2.trans (hg _ _ _ _ _ _ q).2.symm)))
        · exact by_contra fun q' => v (hg _ _ _ _ _ _ q').1
      · exact ⟨0, 0, Polynomial.ext fun n => PowerSeries.ext fun e => by simpa [cf] using not_exists.1 (not_exists.1 q e) n, by simp⟩
    choose e c e1 e2 using mo
    have c0 : c i ≠ 0 := fun q => o (by simp [e1, q])
    refine g2 (Polynomial.ext fun n => (smul_eq_zero_iff_right c0).1 ?_)
    have := congrArg (Polynomial.coeff · (e i)) (transcendental_iff.1 tr (∑ i, .monomial (e i) (c i • (g i).coeff n)) (by
      simp only [map_sum, Polynomial.aeval_monomial]
      simpa [e1, Algebra.smul_def (R := Polynomial A), RingHom.algebraMap_toAlgebra, Subalgebra.algebraMap_apply, -map_smul, -map_pow] using congrArg (Polynomial.coeff · n) u))
    rwa [Polynomial.finsetSum_coeff, Finset.sum_eq_single i (fun j _ q => by_contra fun w => q (Fin.ext ((Set.Infinite.natEmbedding _ inf).injective (Subtype.ext (by
      rw [Polynomial.coeff_monomial] at w
      have := Int.cast_injective (mul_right_cancel₀ η0 ((e2 j fun v => by simp [v] at w).trans (e2 i c0).symm))
      rw [show e j = e i from by_contra fun v => w (if_neg v)] at this
      rw [← z2, ← z2]
      linear_combination -this))))) (by simp), Polynomial.coeff_monomial_same] at this)
  have b (N) : ∀ j, ¬ O N (j + 1) → (N * (t - s) - j * t : ℤ) ≤ c := by
    induction N using Nat.strong_induction_on with
    | _ N I =>
      intro j
      induction j using Nat.strong_induction_on with
      | _ j J =>
        intro o
        by_cases u : (N, j) ∈ R
        · exact hc ⟨_, u, rfl⟩
        rcases not_and_or.1 u with u | u
        · rcases j with _ | j
          · exact (u fun _ _ => one_dvd _).elim
          · have := J j j.lt_succ_self u
            push_cast; nlinarith
        obtain ⟨n, l, u⟩ : ∃ n < N, ¬ O n (j + 1 - (N - n)) := by simpa [o] using u
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ j from by_contra fun v => u fun _ _ => by simp [show j + 1 - (n + d + 1 - n) = 0 by omega])
        have := I n l i (by rwa [show d + 1 + i + 1 - (n + d + 1 - n) = i + 1 by omega] at u)
        push_cast; nlinarith
  choose! d hd using fun (x : Fin r × Fin r) (h : ∃ d : ℤ, d * η = μ x.2 - μ x.1) => h
  refine ⟨Finset.univ.sup fun x => (d x + c).toNat, fun N a a' i n j o => (Finset.le_sup (Finset.mem_univ (a, a'))).trans' ?_⟩
  have e := (hg _ _ _ _ _ _ o).2
  have := Int.cast_injective (mul_right_cancel₀ η0 ((hd (a, a') ⟨_, e⟩).trans e.symm))
  have := b N j fun u => o (by simp [cf, X_pow_dvd_iff.1 (u _ a) j j.lt_succ_self])
  have := Nat.le_mul_of_pos_right i s0
  omega
end ProPGrothendieck.SO.A
