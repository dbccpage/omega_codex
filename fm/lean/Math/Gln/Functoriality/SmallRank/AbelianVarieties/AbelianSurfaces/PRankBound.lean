import Mathlib
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.KernelCardinalityDeterminant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
section
open Polynomial
open scoped Classical
noncomputable section
namespace AbelianSurfaceModularity.PRankPadicNorms
variable {p : ℕ} [Fact p.Prime]

lemma pow_sub_one_le {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (i : ℕ) : ‖y ^ i - 1‖ ≤ ‖y - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : y ^ (i + 1) - 1 = y * (y ^ i - 1) + (y - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    calc _ ≤ 1 * ‖y ^ i - 1‖ := by gcongr
      _ ≤ _ := by simpa using ih

lemma norm_prime_padicAlgCl₃ : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [this]
  exact (PadicAlgCl.norm_extends p _).trans Padic.norm_p

lemma norm_le_one_of_sub {y : PadicAlgCl p} (h : ‖y - 1‖ ≤ 1) : ‖y‖ ≤ 1 := by
  have e : y = (y - 1) + 1 := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by simp))

lemma norm_pow_p {y : PadicAlgCl p} (h : ‖y - 1‖ < (p : ℝ)⁻¹) :
    ‖y ^ p - 1‖ = ‖y - 1‖ * (p : ℝ)⁻¹ := by
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hy : ‖y‖ ≤ 1 := norm_le_one_of_sub (h.le.trans hp1)
  have e : y ^ p - 1 = (y - 1) * ((p : PadicAlgCl p) + ∑ i ∈ Finset.range p, (y ^ i - 1)) := by
    have := mul_geom_sum y p
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← this]; ring
  have s : ‖∑ i ∈ Finset.range p, (y ^ i - 1)‖ < (p : ℝ)⁻¹ :=
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      (fun i _ => pow_sub_one_le hy i)).trans_lt h
  rw [e, norm_mul]
  congr 1
  have hne : ‖(p : PadicAlgCl p)‖ ≠ ‖∑ i ∈ Finset.range p, (y ^ i - 1)‖ := by
    rw [norm_prime_padicAlgCl₃]; exact s.ne'
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_prime_padicAlgCl₃, max_eq_left s.le]

lemma exists_pow_near (x : PadicAlgCl p) (hx : ‖x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, 0 < m ∧ ‖x ^ m - 1‖ < ε := by
  let V : Submodule ℚ_[p] (PadicAlgCl p) := (Algebra.adjoin ℚ_[p] {x}).toSubmodule
  have : FiniteDimensional ℚ_[p] V :=
    Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral x).fg_adjoin_singleton
  have : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  have mem : ∀ n, x ^ n ∈ V := fun n =>
    Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) n
  let s : ℕ → V := fun n => ⟨x ^ n, mem n⟩
  have hs : ∀ n, s n ∈ Metric.closedBall (0 : V) 1 := fun n => by
    simp [s, Submodule.coe_norm, hx]
  obtain ⟨a, -, f, hf, ht⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq hs
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq ε hε
  have hd := hN (N + 1) (by omega) N le_rfl
  have hlt : f N < f (N + 1) := hf (by omega)
  refine ⟨f (N + 1) - f N, by omega, ?_⟩
  have e : x ^ f (N + 1) - x ^ f N = x ^ f N * (x ^ (f (N + 1) - f N) - 1) := by
    rw [mul_sub, ← pow_add, mul_one]; congr 2; omega
  have : ‖x ^ f (N + 1) - x ^ f N‖ < ε := by
    simpa [s, Function.comp, Subtype.dist_eq, dist_eq_norm] using hd
  rwa [e, norm_mul, norm_pow, hx, one_pow, one_mul] at this

lemma exists_common (S : Multiset (PadicAlgCl p)) :
    ∃ m, 0 < m ∧ ∀ x ∈ S, ‖x‖ = 1 → ‖x ^ m - 1‖ < (p : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < (p : ℝ)⁻¹ := by
    have := (Fact.out : p.Prime).pos
    positivity
  induction S using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons a S ih =>
    obtain ⟨m, hm, h⟩ := ih
    obtain ⟨k, hk, hk'⟩ : ∃ k, 0 < k ∧ (‖a‖ = 1 → ‖a ^ k - 1‖ < (p : ℝ)⁻¹) := by
      by_cases ha : ‖a‖ = 1
      · obtain ⟨k, h1, h2⟩ := exists_pow_near a ha hp
        exact ⟨k, h1, fun _ => h2⟩
      · exact ⟨1, one_pos, fun h => absurd h ha⟩
    refine ⟨m * k, Nat.mul_pos hm hk, fun x hx h1 => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · rw [mul_comm, pow_mul]
      exact (pow_sub_one_le (by simp [norm_pow, h1]) m).trans_lt (hk' h1)
    · rw [pow_mul]
      exact (pow_sub_one_le (by simp [norm_pow, h1]) k).trans_lt (h x hx h1)

lemma norm_pow_sub_one_of_lt {x : PadicAlgCl p} (h : ‖x‖ < 1) {N : ℕ} (hN : 0 < N) :
    ‖x ^ N - 1‖ = 1 := by
  have h' : ‖x ^ N‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h hN.ne'
  have hne : ‖x ^ N‖ ≠ ‖(1 : PadicAlgCl p)‖ := by simpa using h'.ne
  have hne' : ‖x ^ N‖ ≠ ‖(-1 : PadicAlgCl p)‖ := by simpa using hne
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne', norm_neg, norm_one,
    max_eq_right h'.le]

lemma prod_step (S : Multiset (PadicAlgCl p)) {m : ℕ} (hm : 0 < m) (h1 : ∀ x ∈ S, ‖x‖ ≤ 1)
    (h2 : ∀ x ∈ S, ‖x‖ = 1 → ‖x ^ m - 1‖ < (p : ℝ)⁻¹) :
    (S.map fun x => ‖x ^ (m * p) - 1‖).prod =
      (p : ℝ)⁻¹ ^ (S.countP fun x => ‖x‖ = 1) * (S.map fun x => ‖x ^ m - 1‖).prod := by
  have hp := (Fact.out : p.Prime).pos
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have ih' := ih (fun x hx => h1 x (Multiset.mem_cons_of_mem hx))
      (fun x hx => h2 x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.prod_cons, ih']
    rcases (h1 a (Multiset.mem_cons_self a S)).lt_or_eq with ha | ha
    · rw [Multiset.countP_cons_of_neg (p := fun x => ‖x‖ = 1) _ ha.ne, norm_pow_sub_one_of_lt ha (Nat.mul_pos hm hp),
        norm_pow_sub_one_of_lt ha hm]
      ring
    · rw [Multiset.countP_cons_of_pos (p := fun x => ‖x‖ = 1) _ ha, pow_mul, norm_pow_p (h2 a (Multiset.mem_cons_self a S) ha)]
      ring

lemma norm_root_le (f : (PadicAlgCl p)[X]) (hf : f.Monic) (hc : ∀ i, ‖f.coeff i‖ ≤ 1)
    {x : PadicAlgCl p} (hx : f.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, hf.leadingCoeff, one_mul] at hx
  have hd : f.natDegree ≠ 0 := by
    intro h0
    simp [h0] at hx
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have e : x ^ f.natDegree = - ∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i :=
    eq_neg_of_add_eq_zero_right hx
  have b : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i‖ ≤ ‖x‖ ^ d := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d := by
      have := Finset.mem_range.1 hi
      omega
    calc _ ≤ 1 * ‖x‖ ^ i := by gcongr; exact hc i
      _ ≤ ‖x‖ ^ d := by
        rw [one_mul]; exact pow_le_pow_right₀ h.le hi'
  have := congrArg norm e
  rw [norm_neg, norm_pow, hd', pow_succ] at this
  rw [hd'] at b
  have hpos : 0 < ‖x‖ ^ d := by positivity
  nlinarith

lemma padicAlgCl_norm_sub_le_max₅ (a b : PadicAlgCl p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

lemma coeff_prod (S : Multiset (PadicAlgCl p)) (h : ∀ x ∈ S, ‖x‖ ≤ 1) :
    (∀ i, ‖((S.map fun a => X - C a).prod).coeff i‖ ≤ 1) ∧
      ∀ i < S.countP (fun x => ‖x‖ < 1), ‖((S.map fun a => X - C a).prod).coeff i‖ < 1 := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨fun i => ?_, by simp⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a S ih =>
    obtain ⟨i1, i2⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have ha := h a (Multiset.mem_cons_self a S)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set F := (S.map fun a => X - C a).prod with hF
    have c0 : ((X - C a) * F).coeff 0 = - a * F.coeff 0 := by
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]; ring
    have cs : ∀ j, ((X - C a) * F).coeff (j + 1) = F.coeff j - a * F.coeff (j + 1) := fun j => by
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    have le1 : ∀ j, ‖a * F.coeff j‖ ≤ ‖F.coeff j‖ := fun j => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha
    have le2 : ∀ j, ‖a * F.coeff j‖ ≤ ‖a‖ := fun j => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (i1 j)
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => rw [c0, neg_mul, norm_neg]; exact (le1 0).trans (i1 0)
      | succ j =>
        rw [cs]
        exact (padicAlgCl_norm_sub_le_max₅ _ _).trans (max_le (i1 j) ((le1 _).trans (i1 _)))
    · by_cases hu : ‖a‖ < 1
      · rw [Multiset.countP_cons_of_pos (p := fun x => ‖x‖ < 1) _ hu] at hi
        cases i with
        | zero => rw [c0, neg_mul, norm_neg]; exact (le2 0).trans_lt hu
        | succ j =>
          rw [cs]
          exact (padicAlgCl_norm_sub_le_max₅ _ _).trans_lt
            (max_lt (i2 j (by omega)) ((le2 _).trans_lt hu))
      · rw [Multiset.countP_cons_of_neg (p := fun x => ‖x‖ < 1) _ hu] at hi
        cases i with
        | zero => rw [c0, neg_mul, norm_neg]; exact (le1 0).trans_lt (i2 0 hi)
        | succ j =>
          rw [cs]
          exact (padicAlgCl_norm_sub_le_max₅ _ _).trans_lt
            (max_lt (i2 j (by omega)) ((le1 _).trans_lt (i2 _ hi)))
end PRankPadicNorms
end AbelianSurfaceModularity
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace AbelianSurfaceModularity.PRankPadicNorms
variable {p : ℕ} [Fact p.Prime]

lemma res_eq {F : Type} [Field F] [IsAlgClosed F] (P : ℤ[X]) (hP : P.Monic) {N : ℕ} (hN : 0 < N) :
    (((X ^ N - 1 : ℤ[X]).resultant P : ℤ) : F) = (-1) ^ (N * P.natDegree) *
      ((P.map (Int.castRingHom F)).roots.map fun x => x ^ N - 1).prod := by
  have hQ : (X ^ N - 1 : ℤ[X]).natDegree = N := by
    simpa using natDegree_X_pow_sub_C (n := N) (r := (1 : ℤ))
  have hd : (P.map (Int.castRingHom F)).natDegree = P.natDegree := hP.natDegree_map _
  have hQm : (X ^ N - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hN.ne'
  have e := resultant_map_map (X ^ N - 1 : ℤ[X]) P N P.natDegree (Int.castRingHom F)
  rw [resultant_comm] at e
  have e2 := resultant_eq_prod_eval (P.map (Int.castRingHom F)) ((X ^ N - 1 : ℤ[X]).map (Int.castRingHom F))
    N ((hQm.natDegree_map _).le.trans hQ.le) (IsAlgClosed.splits _)
  rw [hd, (hP.map _).leadingCoeff, one_pow, one_mul] at e2
  have e0 : (X ^ N - 1 : ℤ[X]).resultant P = (X ^ N - 1 : ℤ[X]).resultant P N P.natDegree := by
    rw [hQ]
  rw [e0, ← eq_intCast (Int.castRingHom F), ← e, e2]
  congr 2
  exact Multiset.map_congr rfl fun x _ => by simp

lemma nprod (S : Multiset (PadicAlgCl p)) : ‖S.prod‖ = (S.map norm).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

lemma norm_eval (f : (PadicAlgCl p)[X]) (hf : f.Monic) (t : PadicAlgCl p) :
    ‖f.eval t‖ = (f.roots.map fun b => ‖t - b‖).prod := by
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hf]
  rw [eval_multiset_prod, nprod, Multiset.map_map, Multiset.map_map]
  simp

lemma norm_det {n : ℕ} (A : Matrix (Fin n) (Fin n) (PadicAlgCl p)) {N : ℕ} (hN : 0 < N) :
    ‖(A ^ N - 1).det‖ = (A.charpoly.roots.map fun x => ‖x ^ N - 1‖).prod := by
  have hQ : (X ^ N - 1 : (PadicAlgCl p)[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : PadicAlgCl p) hN.ne'
  set Q : (PadicAlgCl p)[X] := X ^ N - 1 with hQd
  have eQ := (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ
  have e1 : ∀ T : Multiset (PadicAlgCl p), ‖(aeval A (T.map fun t => X - C t).prod).det‖ =
      (T.map fun t => ‖(A - algebraMap _ _ t).det‖).prod := by
    intro T
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih => simp [Matrix.det_mul, ih]
  have e2 : ∀ t, ‖(A - algebraMap _ _ t).det‖ = (A.charpoly.roots.map fun b => ‖t - b‖).prod := by
    intro t
    rw [← norm_eval _ (Matrix.charpoly_monic A) t, Matrix.eval_charpoly, ← neg_sub, Matrix.det_neg,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rfl
  have e3 : ∀ b, (Q.roots.map fun t => ‖t - b‖).prod = ‖b ^ N - 1‖ := by
    intro b
    have := norm_eval Q hQ b
    simp only [Q, eval_sub, eval_pow, eval_X, eval_one] at this
    rw [this]
    exact congrArg _ (Multiset.map_congr rfl fun t _ => norm_sub_rev _ _)
  have e4 : ‖(A ^ N - 1).det‖ = (Q.roots.map fun t => ‖(A - algebraMap _ _ t).det‖).prod := by
    rw [← e1, ← eQ]
    simp [Q]
  rw [e4]
  simp only [e2]
  rw [Multiset.prod_map_prod_map]
  simp only [e3]

lemma nI (c : ℤ) : ‖((c : ℤ) : PadicAlgCl p)‖ = ‖(c : ℤ_[p])‖ := by
  have : (c : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (c : ℚ_[p]) := (map_intCast _ c).symm
  rw [this, PadicInt.norm_def]
  simpa using PadicAlgCl.norm_extends p (c : ℚ_[p])

lemma norm_unit {n : ℕ} (h : ¬ p ∣ n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  have e := nI (p := p) (n : ℤ)
  rw [Int.cast_natCast] at e
  rw [e]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => h ?_)
  exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd _).1 hlt

lemma root_norm (P : ℤ[X]) (hP : P.Monic) : ∀ x ∈ (P.map (Int.castRingHom (PadicAlgCl p))).roots,
    ‖x‖ ≤ 1 := fun x hx =>
  norm_root_le _ (hP.map _) (fun i => by
    rw [coeff_map, eq_intCast, nI]; exact PadicInt.norm_le_one _)
    ((mem_roots (hP.map _).ne_zero).1 hx)

lemma norm_res (P : ℤ[X]) (hP : P.Monic) {N : ℕ} (hN : 0 < N) :
    ‖(((X ^ N - 1 : ℤ[X]).resultant P : ℤ) : PadicAlgCl p)‖ =
      ((P.map (Int.castRingHom (PadicAlgCl p))).roots.map fun x => ‖x ^ N - 1‖).prod := by
  rw [res_eq P hP hN, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, nprod,
    Multiset.map_map]
  rfl

lemma nonunit_le (P : ℤ[X]) (hP : P.Monic) :
    (P.map (Int.castRingHom (PadicAlgCl p))).roots.countP (fun x => ‖x‖ < 1) ≤
      (P.map (Int.castRingHom (ZMod p))).rootMultiplicity 0 := by
  set PK := P.map (Int.castRingHom (PadicAlgCl p)) with hPKd
  have hPK : PK.Monic := hP.map _
  have hS : ∀ x ∈ PK.roots, ‖x‖ ≤ 1 := root_norm P hP
  have e := (IsAlgClosed.splits PK).eq_prod_roots_of_monic hPK
  obtain ⟨-, h2⟩ := coeff_prod PK.roots hS
  rw [← e] at h2
  have hne : P.map (Int.castRingHom (ZMod p)) ≠ 0 := (hP.map _).ne_zero
  rw [le_rootMultiplicity_iff hne]
  simp only [map_zero, sub_zero]
  rw [X_pow_dvd_iff]
  intro i hi
  have := h2 i hi
  rw [hPKd, coeff_map, eq_intCast, nI, PadicInt.norm_int_lt_one_iff_dvd] at this
  rw [coeff_map, eq_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 this

lemma exists_card_torsionBy_pow_eq (M : Type) [AddCommGroup M] (hdiv : ∀ y : M, ∃ x, p • x = y)
    (hfin : Finite (Submodule.torsionBy ℤ M (p : ℤ))) :
    ∃ r, ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r := by
  have hpg : IsPGroup p (Multiplicative (Submodule.torsionBy ℤ M (p : ℤ))) := fun g =>
    ⟨1, by
      have h := (Submodule.mem_torsionBy_iff (p : ℤ) (Multiplicative.toAdd g).1).1 (Multiplicative.toAdd g).2
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      show (p ^ 1) • (Multiplicative.toAdd g).1 = 0
      rw [pow_one, ← natCast_zsmul]
      exact h⟩
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 hpg
  rw [Nat.card_congr Multiplicative.toAdd] at hr
  refine ⟨r, fun n => ?_⟩
  have eP : ∀ n : ℕ, ((p ^ (n + 1) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * (p : ℤ) := fun n => by
    push_cast; ring
  induction n with
  | zero =>
    have : Subsingleton (Submodule.torsionBy ℤ M ((p ^ 0 : ℕ) : ℤ)) := ⟨fun a b => Subtype.ext (by
      have ha := (Submodule.mem_torsionBy_iff _ _).1 a.2
      have hb := (Submodule.mem_torsionBy_iff _ _).1 b.2
      simp at ha hb
      rw [ha, hb])⟩
    simp
  | succ n ih =>
    let f : Submodule.torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ) →+ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
      { toFun := fun x => ⟨(p : ℤ) • x.1, by
          rw [Submodule.mem_torsionBy_iff, smul_smul, ← eP]
          exact (Submodule.mem_torsionBy_iff _ _).1 x.2⟩
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp }
    have hsurj : Function.Surjective f := fun y => by
      obtain ⟨x, hx⟩ := hdiv y.1
      have hx' : (p : ℤ) • x = y.1 := by simpa using hx
      refine ⟨⟨x, ?_⟩, Subtype.ext hx'⟩
      rw [Submodule.mem_torsionBy_iff]
      have := (Submodule.mem_torsionBy_iff _ _).1 y.2
      rw [← hx', smul_smul] at this
      rw [eP]; exact this
    have hk : Nat.card f.ker = p ^ r := by
      rw [← hr]
      refine Nat.card_congr ⟨fun x => ⟨x.1.1, ?_⟩, fun y => ⟨⟨y.1, ?_⟩, ?_⟩, fun x => rfl, fun y => rfl⟩
      · have := congrArg Subtype.val (AddMonoidHom.mem_ker.1 x.2)
        exact (Submodule.mem_torsionBy_iff _ _).2 this
      · rw [Submodule.mem_torsionBy_iff]
        have := (Submodule.mem_torsionBy_iff _ _).1 y.2
        rw [eP, mul_smul, this, smul_zero]
      · rw [AddMonoidHom.mem_ker]
        exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).1 y.2)
    have hi : f.ker.index = Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) := by
      rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj]
      exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
    rw [← AddSubgroup.card_mul_index f.ker, hk, hi, ih]
    ring

lemma card_primary (G : Type) [AddCommGroup G] [Finite G] :
    ∃ n', Nat.card G = Nat.card (AddCommGroup.primaryComponent G p) * n' ∧ ¬ p ∣ n' := by
  set H := AddCommGroup.primaryComponent G p with hH
  refine ⟨H.index, (AddSubgroup.card_mul_index H).symm, fun hd => ?_⟩
  rw [AddSubgroup.index_eq_card] at hd
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' p hd
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h1 : p • (y : G ⧸ H) = 0 := by rw [← hy]; exact addOrderOf_nsmul_eq_zero _
  have h2 : p • y ∈ H := (QuotientAddGroup.eq_zero_iff _).1 (by simpa using h1)
  obtain ⟨e, he⟩ := h2
  have h4 : y ∈ H := ⟨e + 1, by rw [pow_succ, mul_smul]; exact he⟩
  have h5 : (y : G ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff _).2 h4
  rw [h5, addOrderOf_zero] at hy
  exact (Fact.out : p.Prime).one_lt.ne hy
end PRankPadicNorms
end AbelianSurfaceModularity
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace AbelianSurfaceModularity
namespace PRankPadicNorms

def iot (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

lemma norm_padicInt_toPadicAlgCl {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖iot p x‖ = ‖x‖ :=
  PadicAlgCl.norm_extends p _

lemma res_ne (P : ℤ[X]) (q : ℕ) (hq : 1 < q) (hP : P.Monic) (hpure : AbelianSurfaceModularity.Pure q P) {N : ℕ} (hN : 0 < N) :
    (X ^ N - 1 : ℤ[X]).resultant P ≠ 0 := by
  intro h
  have e := res_eq (F := ℂ) P hP hN
  rw [h, Int.cast_zero] at e
  have h0 := (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
  have hroot : aeval x P = 0 := by
    have := (mem_roots (hP.map _).ne_zero).1 hx
    rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def] at this
  have h1 := hpure x hroot
  have hx1 : x ^ N = 1 := sub_eq_zero.1 hx0
  rw [Complex.norm_eq_one_of_pow_eq_one hx1 hN.ne'] at h1
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have : (1 : ℝ) < √(q : ℝ) := (Real.lt_sqrt (by norm_num)).2 (by simpa using hq')
  exact this.ne h1

lemma key {p : ℕ} [Fact p.Prime] (M : Type) [AddCommGroup M] (φ : Module.End ℤ M) (P : ℤ[X]) (r : ℕ)
    (hr : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (b : Module.Basis (Fin r) ℤ_[p] (TateModule p M)) {N : ℕ}
    (hres : (X ^ N - 1 : ℤ[X]).resultant P ≠ 0)
    (hc : Nat.card (LinearMap.ker (aeval φ (X ^ N - 1 : ℤ[X]))) = ((X ^ N - 1 : ℤ[X]).resultant P).natAbs) :
    ‖(((X ^ N - 1 : ℤ[X]).resultant P : ℤ) : PadicAlgCl p)‖ =
      ‖(((LinearMap.toMatrix b b (TateModule.rep p M (Module.End ℤ M) φ)).map (iot p)) ^ N - 1).det‖ ∧
    (((LinearMap.toMatrix b b (TateModule.rep p M (Module.End ℤ M) φ)).map (iot p)) ^ N - 1).det ≠ 0 := by
  set Φ := TateModule.rep p M (Module.End ℤ M) φ with hΦ
  set A := LinearMap.toMatrix b b Φ with hA
  let G : M →+ M := (φ ^ N - 1).toAddMonoidHom
  have hG : G.toIntLinearMap = φ ^ N - 1 := LinearMap.ext fun _ => rfl
  have hcard : Nat.card G.ker = ((X ^ N - 1 : ℤ[X]).resultant P).natAbs := by
    rw [← hc]
    have : aeval φ (X ^ N - 1 : ℤ[X]) = φ ^ N - 1 := by simp
    rw [this]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)
  have hne : Nat.card G.ker ≠ 0 := by rw [hcard]; exact Int.natAbs_ne_zero.2 hres
  have : Finite G.ker := Nat.finite_of_card_ne_zero hne
  have hE : TateModule.rep p M (Module.End ℤ M) (φ ^ N - 1) = Φ ^ N - 1 := by
    rw [hΦ, ← map_pow]
    exact LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)
  have hmat : LinearMap.toMatrix b b (Φ ^ N - 1) = A ^ N - 1 := by
    rw [map_sub, LinearMap.toMatrix_one, hA, LinearMap.toMatrix_pow]
  have hfree : Module.Free ℤ_[p] (TateModule p M) := Module.Free.of_basis b
  have hD : LinearMap.det (TateModule.rep p M (Module.End ℤ M) G.toIntLinearMap) ≠ 0 := by
    intro h0
    rw [← LinearMap.det_toMatrix b] at h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set x := b.equivFun.symm v with hx
    have hx0 : x ≠ 0 := fun h => hv (by
      have t : b.equivFun x = v := b.equivFun.apply_symm_apply v
      rw [h, map_zero] at t
      exact t.symm)
    have h1 : ⇑(b.repr x) = v := (b.equivFun_apply x).symm.trans (b.equivFun.apply_symm_apply v)
    have h2 : ⇑(b.repr (TateModule.rep p M (Module.End ℤ M) G.toIntLinearMap x)) = 0 := by
      rw [← LinearMap.toMatrix_mulVec_repr b b, h1, hv0]
    have h3 : TateModule.rep p M (Module.End ℤ M) G.toIntLinearMap x = 0 :=
      b.repr.map_eq_zero_iff.1 (Finsupp.ext (congrFun h2))
    have h4 : ∀ n, G ((x : ℕ → M) n) = 0 := fun n => congrFun (congrArg Subtype.val h3) n
    have h5 : Nat.card G.ker • x = 0 := Subtype.ext (funext fun n =>
      congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨(x : ℕ → M) n, h4 n⟩ : G.ker))))
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at h5
    exact (smul_eq_zero.1 h5).elim (fun h => hne (by exact_mod_cast h)) hx0
  have hdet : iot p (LinearMap.det (Φ ^ N - 1)) = ((A.map (iot p)) ^ N - 1).det := by
    rw [← LinearMap.det_toMatrix b, hmat, RingHom.map_det, map_sub, map_pow, map_one,
      RingHom.mapMatrix_apply]
  have hDE : LinearMap.det (Φ ^ N - 1) = LinearMap.det (TateModule.rep p M (Module.End ℤ M) G.toIntLinearMap) := by
    rw [hG, hE]
  have hpc := TateModule.natCard_primaryComponent_ker_eq_pow_valuation_det p r hr G hD
  obtain ⟨n', hn, hn'⟩ := card_primary (p := p) G.ker
  rw [hpc, hcard] at hn
  have hval : ‖iot p (LinearMap.det (Φ ^ N - 1))‖ = (p : ℝ)⁻¹ ^
      (LinearMap.det (TateModule.rep p M (Module.End ℤ M) G.toIntLinearMap)).valuation := by
    rw [norm_padicInt_toPadicAlgCl, hDE, PadicInt.norm_eq_zpow_neg_valuation hD, zpow_neg, zpow_natCast, inv_pow]
  have hnorm : ‖(((X ^ N - 1 : ℤ[X]).resultant P : ℤ) : PadicAlgCl p)‖ =
      ‖((((X ^ N - 1 : ℤ[X]).resultant P).natAbs : ℕ) : PadicAlgCl p)‖ := by
    rcases Int.natAbs_eq ((X ^ N - 1 : ℤ[X]).resultant P) with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  refine ⟨?_, ?_⟩
  · rw [← hdet, hval, hnorm, hn, Nat.cast_mul, norm_mul, norm_unit hn', mul_one, Nat.cast_pow,
      norm_pow, norm_prime_padicAlgCl₃]
  · rw [← hdet, hDE]
    intro h
    exact hD ((map_eq_zero_iff _ (by
      intro a c hac
      have := congrArg norm (sub_eq_zero.2 hac)
      rw [← map_sub, norm_padicInt_toPadicAlgCl, norm_zero, norm_eq_zero] at this
      exact sub_eq_zero.1 this)).1 h)

end PRankPadicNorms
open PRankPadicNorms

theorem prk : T.PRankGeUnitRoots := by
  intro M _ p q _ φ P hq hdiv hfin hP hpure hcnt
  obtain ⟨r, hr⟩ := exists_card_torsionBy_pow_eq (p := p) M hdiv hfin
  refine ⟨r, hr, ?_⟩
  obtain ⟨⟨b⟩, -⟩ := TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow p M r hr
  set A := LinearMap.toMatrix b b (TateModule.rep p M (Module.End ℤ M) φ) with hA
  set AK := A.map (iot p) with hAK
  set PK := P.map (Int.castRingHom (PadicAlgCl p)) with hPK
  have hC : AK.charpoly.Monic := Matrix.charpoly_monic _
  have hk : ∀ N, 0 < N → (PK.roots.map fun x => ‖x ^ N - 1‖).prod =
      (AK.charpoly.roots.map fun x => ‖x ^ N - 1‖).prod ∧
      (AK.charpoly.roots.map fun x => ‖x ^ N - 1‖).prod ≠ 0 := by
    intro N hN
    have hres := res_ne P q hq hP hpure hN
    have hQm : (X ^ N - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hN.ne'
    have c0 : (((X ^ N - 1 : ℤ[X]).coeff 0 : ℤ) : ZMod p) ≠ 0 := by
      simp [coeff_X_pow, hN.ne]
    obtain ⟨e, hd⟩ := key M φ P r hr b hres ((hcnt _ hQm c0).1 hres)
    rw [← norm_det _ hN, ← norm_res P hP hN]
    exact ⟨e, norm_ne_zero_iff.2 hd⟩
  have hRb : ∀ x ∈ AK.charpoly.roots, ‖x‖ ≤ 1 := fun x hx =>
    norm_root_le _ hC (fun i => by
      rw [hAK, Matrix.charpoly_map, coeff_map, norm_padicInt_toPadicAlgCl]; exact PadicInt.norm_le_one _)
      ((mem_roots hC.ne_zero).1 hx)
  obtain ⟨m, hm, hS⟩ := exists_common (p := p) (PK.roots + AK.charpoly.roots)
  have s1 := prod_step PK.roots hm (root_norm P hP)
    (fun x hx => hS x (Multiset.mem_add.2 (Or.inl hx)))
  have s2 := prod_step AK.charpoly.roots hm hRb
    (fun x hx => hS x (Multiset.mem_add.2 (Or.inr hx)))
  have hp := (Fact.out : p.Prime)
  obtain ⟨k1, k1'⟩ := hk m hm
  rw [(hk (m * p) (Nat.mul_pos hm hp.pos)).1, s2, k1] at s1
  have hu := pow_right_injective₀ (a := (p : ℝ)⁻¹) (by have := hp.pos; positivity)
    (by
      have h2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      exact (inv_lt_one_of_one_lt₀ h2).ne) (mul_right_cancel₀ k1' s1)
  have hcard : PK.roots.card = P.natDegree := by
    rw [← (IsAlgClosed.splits PK).natDegree_eq_card_roots]
    exact hP.natDegree_map _
  have hcard2 : AK.charpoly.roots.card = r := by
    rw [← (IsAlgClosed.splits AK.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    simp
  have h1 : PK.roots.card = PK.roots.countP (fun x => ‖x‖ = 1) + PK.roots.countP (fun x => ‖x‖ < 1) := by
    convert Multiset.card_eq_countP_add_countP (fun x : PadicAlgCl p => ‖x‖ = 1) PK.roots using 2
    refine Multiset.countP_congr rfl fun x hx => ?_
    have := root_norm P hP x hx
    exact propext ⟨fun h => h.ne, fun h => lt_of_le_of_ne this h⟩
  have h3 : PK.roots.countP (fun x => ‖x‖ < 1) ≤ _ := nonunit_le (p := p) P hP
  have h4 := Multiset.countP_le_card (fun x : PadicAlgCl p => ‖x‖ = 1) AK.charpoly.roots
  omega

end AbelianSurfaceModularity
end
end
