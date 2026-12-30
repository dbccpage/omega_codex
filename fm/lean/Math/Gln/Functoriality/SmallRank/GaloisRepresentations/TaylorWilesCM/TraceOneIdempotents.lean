import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalDeformation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.KhareWintenberger
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
section

open scoped Matrix
open IsLocalRing PolarisedDeformation PolarisedDeformation.df1

namespace DerivedPatching.TraceOneIdempotents
section
variable {R : Type} [CommRing R]
abbrev M2 (R : Type) [CommRing R] : Type := Matrix (Fin 2) (Fin 2) R

theorem ent (e : M2 R) (h : e * e = e) : e 0 0 * e 0 0 + e 0 1 * e 1 0 = e 0 0 ∧ e 0 0 * e 0 1 + e 0 1 * e 1 1 = e 0 1 ∧
    e 1 0 * e 0 0 + e 1 1 * e 1 0 = e 1 0 ∧ e 1 0 * e 0 1 + e 1 1 * e 1 1 = e 1 1 := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 0
  have h3 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1 h2 h3
  exact ⟨h0, h1, by linear_combination h2, h3⟩

theorem idempotent_trace_one_diag_mul_eq {e : M2 R} (h : e * e = e) (t : e.trace = 1) : e 0 0 * e 1 1 = e 0 1 * e 1 0 := by
  obtain ⟨h0, -, -, -⟩ := ent e h
  rw [Matrix.trace_fin_two] at t
  linear_combination (e 0 0) * t - h0

theorem sc [IsLocalRing R] {a b c d x y z w : R} (t : a + d = 1) (dt : a * d = b * c) (h1 : y * c = b * z)
    (h2 : b * (x - w) = (a - d) * y) (h3 : (a - d) * z = c * (x - w)) :
    ∃ s, y = s * b ∧ z = s * c ∧ x - w = s * (a - d) := by
  have key : (a - d) * (a - d) + 4 * (b * c) = 1 := by
    have : (a + d) ^ 2 = 1 := by rw [t, one_pow]
    linear_combination this - 4 * dt
  by_cases u1 : IsUnit (a - d)
  · obtain ⟨i, hi⟩ := u1.exists_left_inv
    exact ⟨(x - w) * i, by linear_combination (-y) * hi - i * h2, by linear_combination (-z) * hi + i * h3,
      by linear_combination (-(x - w)) * hi⟩
  by_cases u2 : IsUnit b
  · obtain ⟨i, hi⟩ := u2.exists_left_inv
    exact ⟨y * i, by linear_combination (-y) * hi, by linear_combination (-z) * hi - i * h1,
      by linear_combination (-(x - w)) * hi + i * h2⟩
  by_cases u3 : IsUnit c
  · obtain ⟨i, hi⟩ := u3.exists_left_inv
    exact ⟨z * i, by linear_combination (-y) * hi + i * h1, by linear_combination (-z) * hi,
      by linear_combination (-(x - w)) * hi - i * h3⟩
  exfalso
  have m1 := (mem_maximalIdeal _).2 u1
  have m2 := (mem_maximalIdeal _).2 u2
  have : (1 : R) ∈ maximalIdeal R := key ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ m1) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ m2))
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal R).ne_top this

theorem form [IsLocalRing R] {e M : M2 R} (h : e * e = e) (t : e.trace = 1) (c : M * e = e * M) :
    ∃ u v : R, M = u • e + v • (1 - e) := by
  have c0 := congrFun (congrFun c 0) 0
  have c1 := congrFun (congrFun c 0) 1
  have c2 := congrFun (congrFun c 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at c0 c1 c2
  have t' := t
  rw [Matrix.trace_fin_two] at t'
  obtain ⟨s, s1, s2, s3⟩ := sc (x := M 0 0) (y := M 0 1) (z := M 1 0) (w := M 1 1) t' (idempotent_trace_one_diag_mul_eq h t)
    (by linear_combination c0) (by linear_combination c1) (by linear_combination c2)
  refine ⟨M 0 0 - s * e 0 0 + s, M 0 0 - s * e 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · linear_combination s1
  · linear_combination s2
  · linear_combination (-1 : R) * s3

theorem oe {e : M2 R} (h : e * e = e) : e * (1 - e) = 0 := by rw [mul_sub, mul_one, h, sub_self]
theorem eo {e : M2 R} (h : e * e = e) : (1 - e) * e = 0 := by rw [sub_mul, one_mul, h, sub_self]
theorem idempotent_combination_mul {e : M2 R} (h : e * e = e) (x y x' y' : R) : (x • e + y • (1 - e)) * (x' • e + y' • (1 - e)) =
    (x * x') • e + (y * y') • (1 - e) := by
  have a := oe h
  have b := eo h
  have c : (1 - e) * (1 - e) = 1 - e := by simp [mul_sub, sub_mul, h]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, h, a, b, c, smul_zero, add_zero, zero_add, smul_smul]
  congr 1 <;> rw [mul_comm]
theorem one_f (e : M2 R) : (1 : M2 R) = (1 : R) • e + (1 : R) • (1 - e) := by simp
theorem idempotent_combination_pow {e : M2 R} (h : e * e = e) (x y : R) (n : ℕ) :
    (x • e + y • (1 - e)) ^ n = x ^ n • e + y ^ n • (1 - e) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, idempotent_combination_mul h, pow_succ, pow_succ]
theorem tr1 {e : M2 R} (t : e.trace = 1) : (1 - e).trace = 1 := by
  rw [Matrix.trace_sub, t, Matrix.trace_one]; simp; norm_num
theorem cf {e : M2 R} (h : e * e = e) (t : e.trace = 1) (x y : R) :
    ((x • e + y • (1 - e)) * e).trace = x ∧ ((x • e + y • (1 - e)) * (1 - e)).trace = y := by
  have c : (1 - e) * (1 - e) = 1 - e := by simp [mul_sub, sub_mul, h]
  simp only [add_mul, Matrix.smul_mul, h, eo h, oe h, c, smul_zero, add_zero, zero_add, Matrix.trace_smul, t, tr1 t,
    smul_eq_mul, mul_one, and_self]
theorem coef {e : M2 R} (h : e * e = e) (t : e.trace = 1) {x y x' y' : R}
    (q : x • e + y • (1 - e) = x' • e + y' • (1 - e)) : x = x' ∧ y = y' :=
  ⟨by rw [← (cf h t x y).1, q, (cf h t x' y').1], by rw [← (cf h t x y).2, q, (cf h t x' y').2]⟩
theorem det_smul_idempotent_add {e : M2 R} (h : e * e = e) (t : e.trace = 1) (x y : R) : (x • e + y • (1 - e)).det = x * y := by
  have t' := t
  rw [Matrix.trace_fin_two] at t'
  have d := idempotent_trace_one_diag_mul_eq h t
  rw [Matrix.det_fin_two]
  simp
  have e1 : e 1 1 = 1 - e 0 0 := by linear_combination t'
  rw [e1] at d ⊢
  linear_combination (x - y) ^ 2 * d

theorem trace_mem_of_entries_mem_ideal {I : Ideal R} {X : M2 R} (h : EntriesMemIdeal₂ I X) : X.trace ∈ I := by
  rw [Matrix.trace_fin_two]; exact I.add_mem (h 0 0) (h 1 1)
theorem mt {I : Ideal R} {e : M2 R} (h : e * e = e) (t : e.trace = 1) {x y : R} (q : EntriesMemIdeal₂ I (x • e + y • (1 - e))) :
    x ∈ I ∧ y ∈ I :=
  ⟨(cf h t x y).1 ▸ trace_mem_of_entries_mem_ideal (q.mul_right e), (cf h t x y).2 ▸ trace_mem_of_entries_mem_ideal (q.mul_right (1 - e))⟩

theorem idem_loc [IsLocalRing R] {x : R} (h : x * x = x) : x = 0 ∨ x = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with u | u
  · right; exact u.mul_left_cancel (by rw [h, mul_one])
  · left; exact u.mul_left_cancel (by rw [mul_zero]; linear_combination -h)

theorem idem_tr [IsLocalRing R] {e : M2 R} (h : e * e = e) (m : e.trace - 1 ∈ maximalIdeal R) : e.trace = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := ent e h
  have dd : e.det * e.det = e.det := by rw [← Matrix.det_mul, h]
  rw [Matrix.trace_fin_two] at m ⊢
  rw [Matrix.det_fin_two] at dd
  set ε := e 0 0 + e 1 1 - 1 with hε
  have a1 : e 0 0 * ε = e 0 0 * e 1 1 - e 0 1 * e 1 0 := by rw [hε]; linear_combination h0
  have a2 : e 1 1 * ε = e 0 0 * e 1 1 - e 0 1 * e 1 0 := by rw [hε]; linear_combination h3
  have dm : e 0 0 * e 1 1 - e 0 1 * e 1 0 ∈ maximalIdeal R := a1 ▸ Ideal.mul_mem_left _ _ m
  rcases idem_loc dd with z | z
  · have u : IsUnit (1 + ε) := by
      by_contra hu
      have := (mem_maximalIdeal _).2 hu
      exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal R).ne_top (by simpa using Ideal.sub_mem _ this m)
    have : (1 + ε) * ε = 0 := by
      rw [show (1 + ε) = e 0 0 + e 1 1 by rw [hε]; ring]; linear_combination a1 + a2 + 2 * z
    have := (u.mul_right_eq_zero).1 this
    rw [hε] at this; linear_combination this
  · exfalso
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal R).ne_top (z ▸ dm)

theorem trace_one_idempotent_unique [IsLocalRing R] {e e' Φ : M2 R} {x y : R} (h : e * e = e) (t : e.trace = 1) (h' : e' * e' = e')
    (t' : e'.trace = 1) (c : Φ * e = e * Φ) (c' : Φ * e' = e' * Φ) (u : IsUnit (x - y))
    (m : EntriesMemIdeal₂ (maximalIdeal R) (Φ - (x • e + y • (1 - e))))
    (m' : EntriesMemIdeal₂ (maximalIdeal R) (Φ - (x • e' + y • (1 - e')))) : e = e' := by
  obtain ⟨a, b, rfl⟩ := form h t c
  have m2 : EntriesMemIdeal₂ (maximalIdeal R) ((a - x) • e + (b - y) • (1 - e)) := by
    convert m using 1; simp only [sub_smul]; abel
  obtain ⟨p, q⟩ := mt h t m2
  have ab : IsUnit (a - b) := by
    by_contra hu
    have w := Ideal.add_mem _ (Ideal.sub_mem _ ((mem_maximalIdeal _).2 hu) p) q
    exact (mem_maximalIdeal _).1 (show x - y ∈ maximalIdeal R by convert w using 1; ring) u
  obtain ⟨i, hi⟩ := ab.exists_left_inv
  have ee : e = (i : R) • ((a • e + b • (1 - e)) - b • 1) := by
    have : (a • e + b • (1 - e)) - b • (1 : M2 R) = (a - b) • e := by
      simp only [sub_smul, smul_sub]; abel
    rw [this, smul_smul, hi, one_smul]
  have ce : e' * e = e * e' := by
    have k : (a • e + b • (1 - e)) * e' = e' * (a • e + b • (1 - e)) := c'
    rw [ee, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, k]
    simp
  obtain ⟨p', q', rfl⟩ := form h t ce
  have i1 := coef h t ((idempotent_combination_mul h p' q' p' q').symm.trans h')
  have s1 : p' + q' = 1 := by
    have := t'
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, t, tr1 t] at this
    simpa using this
  rcases idem_loc i1.1 with z | z
  · exfalso
    have z' : q' = 1 := by rw [z] at s1; simpa using s1
    subst z; subst z'
    simp only [zero_smul, one_smul, zero_add, sub_sub_cancel] at m'
    have m3 : EntriesMemIdeal₂ (maximalIdeal R) ((a - y) • e + (b - x) • (1 - e)) := by
      convert m' using 1; simp only [sub_smul]; abel
    have w := Ideal.sub_mem _ (mt h t m3).1 p
    exact (mem_maximalIdeal _).1 (show x - y ∈ maximalIdeal R by convert w using 1; ring) u
  · have z' : q' = 0 := by rw [z] at s1; simpa using s1
    subst z; subst z'
    simp
end
end DerivedPatching.TraceOneIdempotents
end
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial LocalLiftingRing LocalLiftingRing.B

noncomputable section
namespace DerivedPatching.TraceOneIdempotents
attribute [local instance] Ideal.Quotient.field

theorem isAlgClosed_quotient_maximal (P : Ideal Zb) [P.IsMaximal] : IsAlgClosed (Zb ⧸ P) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨q, hq⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨q, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts _ |>.2 ⟨q, hq⟩) hp
  have d0 : (q.map (algebraMap Zb Qb)).degree ≠ 0 := by
    rw [h3.degree_map, Polynomial.degree_eq_natDegree h3.ne_zero, h2]
    exact_mod_cast hi.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ d0
  have ix : IsIntegral ℤ x := isIntegral_trans (R := ℤ) (A := Zb) x ⟨q, h3, by
    rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_def] at hx⟩
  obtain ⟨y, hy⟩ : ∃ y : Zb, algebraMap Zb Qb y = x := ⟨(⟨x, ix⟩ : integralClosure ℤ Qb), rfl⟩
  have e0 : q.eval y = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    have := Polynomial.eval_map_apply (algebraMap Zb Qb) y (p := q)
    rw [hy] at this
    exact (this.symm.trans hx).trans (map_zero _).symm
  refine ⟨Ideal.Quotient.mk P y, ?_⟩
  rw [← h1, Polynomial.eval_map_apply, e0, map_zero]

section
variable (F : Fld) (P : Ideal Zb) (l : ℕ)
abbrev qF : ℕ := Nat.card (𝓞 F ⧸ P.under (𝓞 F))
def ResidueExtensionPrimePower (n : ℕ) : Set (Zb ⧸ P) := {y | y ^ qF F P ^ l ^ n = y}
def ActsAsFrobeniusPower (n : ℕ) (g : G) (j : ℕ) : Prop :=
  ∀ x : Zb, Ideal.Quotient.mk P x ∈ ResidueExtensionPrimePower F P l n → Ideal.Quotient.mk P (g • x) = Ideal.Quotient.mk P x ^ qF F P ^ j
variable {F P l}
theorem pow_mem_Kn {n : ℕ} {y : Zb ⧸ P} (h : y ∈ ResidueExtensionPrimePower F P l n) (m : ℕ) : y ^ m ∈ ResidueExtensionPrimePower F P l n := by
  simp only [ResidueExtensionPrimePower, Set.mem_ofPred_eq] at h ⊢
  rw [← pow_mul, mul_comm, pow_mul, h]
theorem mem_Kn_succ {n : ℕ} {y : Zb ⧸ P} (h : y ∈ ResidueExtensionPrimePower F P l n) : y ∈ ResidueExtensionPrimePower F P l (n + 1) := by
  simp only [ResidueExtensionPrimePower, Set.mem_ofPred_eq] at h ⊢
  have aux : ∀ c : ℕ, y ^ (qF F P ^ l ^ n) ^ c = y := fun c => by
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, pow_mul, ih, h]
  rw [pow_succ, pow_mul]; exact aux l
theorem ActsAsFrobeniusPower.mul {n a b : ℕ} {g h : G} (hg : ActsAsFrobeniusPower F P l n g a) (hh : ActsAsFrobeniusPower F P l n h b) : ActsAsFrobeniusPower F P l n (g * h) (a + b) := fun x hx => by
  rw [mul_smul, hg _ (by rw [hh x hx]; exact pow_mem_Kn hx _), hh x hx, ← pow_mul, ← pow_add, add_comm]
theorem ActsAsFrobeniusPower.mono {n j : ℕ} {g : G} (h : ActsAsFrobeniusPower F P l (n + 1) g j) : ActsAsFrobeniusPower F P l n g j := fun x hx => h x (mem_Kn_succ hx)
theorem ActsAsFrobeniusPower.mono' {n m j : ℕ} {g : G} (e : n ≤ m) (h : ActsAsFrobeniusPower F P l m g j) : ActsAsFrobeniusPower F P l n g j := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih h.mono
theorem Dg_zero_of_mem_inertia {n : ℕ} {g : G} (h : g ∈ Ine P) : ActsAsFrobeniusPower F P l n g 0 := fun x _ => by
  simpa using Ideal.Quotient.eq.2 (h x)
theorem Dg_frobenius_pow {n : ℕ} {φ : G} (h : IsFrob F P φ) (m : ℕ) : ActsAsFrobeniusPower F P l n (φ ^ m) m := fun x _ => frob_pow h m x

variable [NumberField F] [P.IsMaximal]
theorem q_gt : 1 < qF F P := by
  have : Finite (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot F P)
  exact Finite.one_lt_card
theorem residueExtensionPrimePower_finite (h0 : l ≠ 0) (n : ℕ) : (ResidueExtensionPrimePower F P l n).Finite := by
  classical
  have hq : 1 < qF F P ^ l ^ n := Nat.one_lt_pow (pow_ne_zero _ h0) q_gt
  have hp : (X ^ (qF F P ^ l ^ n) - X : (Zb ⧸ P)[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hq
  refine (Multiset.toFinset (X ^ (qF F P ^ l ^ n) - X : (Zb ⧸ P)[X]).roots).finite_toSet.subset fun y hy => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
  exact hy
theorem ex_N (h0 : l ≠ 0) (n : ℕ) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ u ∈ Gal N, u ∈ Dec P → ActsAsFrobeniusPower F P l n u 0 := by
  choose o ho using Ideal.Quotient.mk_surjective (I := P)
  have fT : ((fun y => (o y : Qb)) '' ResidueExtensionPrimePower F P l n).Finite := (residueExtensionPrimePower_finite h0 n).image _
  have := fT.to_subtype
  refine ⟨IntermediateField.adjoin ℚ ((fun y => (o y : Qb)) '' ResidueExtensionPrimePower F P l n),
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun u hu hD x hx => ?_⟩
  have fix : u • o (Ideal.Quotient.mk P x) = o (Ideal.Quotient.mk P x) :=
    NumberField.RingOfIntegers.ext (by
      rw [coe_smul]; exact mem_Gal.1 hu _ (IntermediateField.subset_adjoin _ _ ⟨_, hx, rfl⟩))
  have d : x - o (Ideal.Quotient.mk P x) ∈ P := Ideal.Quotient.eq.1 (ho _).symm
  have d2 := (smul_mem_iff_of_Dec hD _).2 d
  rw [smul_sub, fix] at d2
  rw [Ideal.Quotient.eq.2 d2, ho]; simp
theorem exists_Dg_of_mem_loc (h0 : l ≠ 0) {g : G} (hg : g ∈ loc F P) (n : ℕ) : ∃ j, ActsAsFrobeniusPower F P l n g j := by
  obtain ⟨φ, hφ⟩ := exists_frob F P
  obtain ⟨N, fd, hN⟩ := ex_N (F := F) (P := P) h0 n
  obtain ⟨a, σ, u, hσ, hu, hu', rfl⟩ := exists_eq_inertia_mul_pow_mul inferInstance inferInstance hφ N fd g hg
  exact ⟨_, ((Dg_zero_of_mem_inertia hσ.1).mul (Dg_frobenius_pow hφ a)).mul (hN u hu' hu.1)⟩

theorem dvd_core {q L c : ℕ} (hq : 1 < q) (h : q ^ L - 1 ∣ q ^ c - 1) : L ∣ c := by
  have e := Nat.pow_sub_one_gcd_pow_sub_one q L c
  rw [Nat.gcd_eq_left h] at e
  have p1 := Nat.one_le_pow L q (by omega)
  have p2 := Nat.one_le_pow (Nat.gcd L c) q (by omega)
  have := Nat.pow_right_injective hq (show q ^ L = q ^ Nat.gcd L c by omega)
  exact this ▸ Nat.gcd_dvd_right L c
theorem zeta (h0 : l ≠ 0) (n : ℕ) : ∃ x : Zb ⧸ P, x ∈ ResidueExtensionPrimePower F P l n ∧ ∀ a b, a ≤ b → x ^ qF F P ^ a = x ^ qF F P ^ b →
    l ^ n ∣ b - a := by
  have hq := q_gt (F := F) (P := P)
  set q := qF F P
  set L := l ^ n
  have hL : 0 < L := Nat.pos_of_ne_zero (pow_ne_zero _ h0)
  have := isAlgClosed_quotient_maximal P
  have c0 : (q : Zb ⧸ P) = 0 := by
    have : Finite (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot F P)
    have := Fintype.ofFinite (𝓞 F ⧸ P.under (𝓞 F))
    have h1 : ((Nat.card (𝓞 F ⧸ P.under (𝓞 F)) : ℕ) : 𝓞 F ⧸ P.under (𝓞 F)) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero _
    exact (map_natCast (algebraMap (𝓞 F ⧸ P.under (𝓞 F)) (Zb ⧸ P)) _).symm.trans (by rw [h1, map_zero])
  have hM : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have hM2 : 1 < q ^ L := Nat.one_lt_pow hL.ne' hq
  have nz : NeZero ((q ^ L - 1 : ℕ) : Zb ⧸ P) := ⟨by
    rw [Nat.cast_sub hM, Nat.cast_pow, c0, zero_pow hL.ne']; simp⟩
  have nz' : NeZero (q ^ L - 1) := ⟨by omega⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Zb ⧸ P) (q ^ L - 1)
  have z0 : z ≠ 0 := hz.ne_zero nz'.out
  refine ⟨z, ?_, fun a b hab e => ?_⟩
  · change z ^ q ^ L = z
    rw [show q ^ L = (q ^ L - 1) + 1 by omega, pow_succ, hz.pow_eq_one, one_mul]
  have le : q ^ a ≤ q ^ b := Nat.pow_le_pow_right (by omega) hab
  have d := hz.dvd_of_pow_eq_one (q ^ b - q ^ a) (by
    have : z ^ (q ^ b - q ^ a) * z ^ q ^ a = 1 * z ^ q ^ a := by rw [← pow_add, Nat.sub_add_cancel le, one_mul, e]
    exact mul_right_cancel₀ (pow_ne_zero _ z0) this)
  have f : q ^ b - q ^ a = q ^ a * (q ^ (b - a) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab]
  rw [f] at d
  have cp : Nat.Coprime (q ^ L - 1) (q ^ a) := by
    refine Nat.Coprime.pow_right _ ?_
    have : Nat.Coprime (q ^ L - 1) (q ^ L) := by
      have := Nat.coprime_self_add_right (m := q ^ L - 1) (n := 1)
      rw [Nat.sub_add_cancel hM] at this
      exact this.2 (Nat.coprime_one_right _)
    exact this.coprime_dvd_right (dvd_pow_self q hL.ne')
  exact dvd_core hq (cp.dvd_of_dvd_mul_left d)
theorem pow_dvd_sub_of_Dg (h0 : l ≠ 0) {n a b : ℕ} {g : G} (hab : a ≤ b) (ha : ActsAsFrobeniusPower F P l n g a) (hb : ActsAsFrobeniusPower F P l n g b) : l ^ n ∣ b - a := by
  obtain ⟨x, h1, h2⟩ := zeta (F := F) (P := P) h0 n
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact h2 a b hab ((ha y h1).symm.trans (hb y h1))
end
end DerivedPatching.TraceOneIdempotents
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df1 TameTaylorWilesSystems.TameRingComponents

namespace DerivedPatching.TraceOneIdempotents
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ex2 (A : CompleteNoetherianLocalAlgebra E) (M : M2 A.R) (α β : OE E) (hab : rs E α ≠ rs E β)
    (hc : ((rr A).mapMatrix M).charpoly = (Polynomial.X - Polynomial.C (rs E α)) * (Polynomial.X - Polynomial.C (rs E β))) :
    ∃ e : M2 A.R, e * e = e ∧ e.trace = 1 ∧ (∀ Y, Commute M Y → Commute e Y) ∧
      EntriesMemIdeal₂ (maximalIdeal A.R) (M - (algebraMap (OE E) A.R α • e + algebraMap (OE E) A.R β • (1 - e))) := by
  set s := (rr A).mapMatrix M with hs
  set a := algebraMap (OE E) A.R α
  set b := algebraMap (OE E) A.R β
  have ra : rr A a = rs E α := residueMap_algebraMap₃ A α
  have rb : rr A b = rs E β := residueMap_algebraMap₃ A β
  have hu : IsUnit (a - b) := isUnit_of_residue_ne_zero₂ A (by rw [map_sub, ra, rb]; exact sub_ne_zero.2 hab)
  obtain ⟨c, hcab⟩ := hu.exists_left_inv
  have rc : rr A c * (rs E α - rs E β) = 1 := by rw [← ra, ← rb, ← map_sub, ← map_mul, hcab, map_one]
  have ch : (s - rs E α • 1) * (s - rs E β • 1) = 0 := by
    have := Matrix.aeval_self_charpoly s
    rw [hc] at this
    simpa [Algebra.algebraMap_eq_smul_one] using this
  have tr : s.trace = rs E α + rs E β := by
    have h2 : (Polynomial.X ^ 2 - Polynomial.C s.trace * Polynomial.X + Polynomial.C s.det : Polynomial (kl l)) =
        Polynomial.X ^ 2 - Polynomial.C (rs E α + rs E β) * Polynomial.X + Polynomial.C (rs E α * rs E β) := by
      rw [← Matrix.charpoly_fin_two, hc]; simp only [map_add, map_mul]; ring
    have h3 := congrArg (fun p => Polynomial.coeff p 1) h2
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X] at h3
    linear_combination -h3
  set E0 : M2 A.R := c • (M - b • 1) with hE0
  have mE : (rr A).mapMatrix E0 = rr A c • (s - rs E β • 1) := by
    rw [hE0, map_smul', map_sub, map_smul', map_one, rb]
  have sq : (s - rs E β • 1) * (s - rs E β • 1) = (rs E α - rs E β) • (s - rs E β • 1) := by
    have : s - rs E β • (1 : M2 (kl l)) = (s - rs E α • 1) + (rs E α - rs E β) • 1 := by rw [sub_smul]; abel
    conv_lhs => lhs; rw [this]
    rw [add_mul, ch, zero_add, Matrix.smul_mul, one_mul]
  obtain ⟨e, h1, h2, h3⟩ := newton A M E0 (fun Y hY => ((hY.sub_left ((Commute.one_left Y).smul_left b))).smul_left c)
    ((MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 (by
      rw [map_sub, map_mul, mE, Matrix.smul_mul, Matrix.mul_smul, sq, smul_smul, smul_smul, mul_assoc, rc, mul_one, sub_self]))
  have me : (rr A).mapMatrix e = rr A c • (s - rs E β • 1) := by
    rw [← mE, ← sub_eq_zero, ← map_sub]; exact (MI_maximalIdeal_iff_mapMatrix_eq_zero A).1 h2
  refine ⟨e, h1, idem_tr h1 ?_, h3, (MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 ?_⟩
  · have q : rr A e.trace = ((rr A).mapMatrix e).trace := by simp [Matrix.trace_fin_two]
    rw [← ker_residueMap, RingHom.mem_ker, map_sub, map_one, q, me, Matrix.trace_smul, Matrix.trace_sub, tr, Matrix.trace_smul,
      Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
    linear_combination rc
  · rw [map_sub, map_add, map_smul', map_smul', map_sub, map_one, me, ra, rb]
    have : s - (rs E α • (rr A c • (s - rs E β • 1)) + rs E β • (1 - rr A c • (s - rs E β • 1))) =
        (1 - rr A c * (rs E α - rs E β)) • (s - rs E β • 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [this, rc, sub_self, zero_smul]

section
variable {F : Fld} {P : Ideal Zb} {φ : G} {ρb : Rep 2 (kl l)} {α β : OE E} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R}

theorem exists_taylorWiles_characters_of_commute (hk : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hφ : IsFrob F P φ) (hR : Rgl F ρb P α β)
    (hr : IsLift E (loc F P) ρb (maximalIdeal A.R) r) (hc : ∀ g ∈ loc F P, ∀ h ∈ loc F P, r g * r h = r h * r g) :
    ∃ d₁ d₂, LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β A r d₁ d₂ := by
  have hl := inv_mem (frob_loc hk hP hφ)
  have hm : (rr A).mapMatrix (r φ⁻¹).val = (ρb φ⁻¹).val :=
    congrArg Units.val ((lift_iff.1 hr).2.2 _ hl)
  obtain ⟨e, h1, h2, h3, h4⟩ := ex2 A (r φ⁻¹).val α β hR.1 (by rw [hm]; exact hR.2 φ hφ)
  have ce : ∀ g ∈ loc F P, (r g).val * e = e * (r g).val := fun g hg =>
    (h3 _ (show Commute _ _ from congrArg Units.val (hc _ hl g hg))).eq.symm
  have : ∀ g, g ∈ Ine P ⊓ Gal F → ∃ u v : A.R, (r g).val = u • e + v • (1 - e) := fun g hg =>
    form h1 h2 (ce g (mem_loc_of_mem_inertia_inf_gal hg))
  choose! u v huv using this
  exact ⟨u, v, e, h1, h2, ce, huv, h4⟩

theorem commute_of_taylorWiles_characters {d₁ d₂ : G → A.R} (h : LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β A r d₁ d₂) :
    ∀ g ∈ loc F P, ∀ h ∈ loc F P, r g * r h = r h * r g := fun g hg k hk => by
  obtain ⟨e, h1, h2, h3, -, -⟩ := h
  obtain ⟨u, v, e1⟩ := form h1 h2 (h3 g hg)
  obtain ⟨u', v', e2⟩ := form h1 h2 (h3 k hk)
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e1, e2, idempotent_combination_mul h1, idempotent_combination_mul h1, mul_comm u, mul_comm v]

theorem TWc_characters_map_eq_on_inertia (hk : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hφ : IsFrob F P φ) (hab : rs E α ≠ rs E β)
    {d₁ d₂ : G → A.R} (h : LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β A r d₁ d₂) (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (γ : GL (Fin 2) B.R)
    (σ : Rep 2 B.R) (d₁' d₂' : G → B.R) (hp : ∀ g ∈ loc F P, push (f : A.R →+* B.R) r g = cj γ σ g)
    (h' : LocalGlobalTorsion.TaylorWilesSplitCondition F P φ⁻¹ α β B σ d₁' d₂') : ∀ g ∈ Ine P ⊓ Gal F, f (d₁ g) = d₁' g ∧ f (d₂ g) = d₂' g := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e', k1, k2, k3, k4, k5⟩ := h'
  have hl := inv_mem (frob_loc hk hP hφ)
  have cm : ∀ g ∈ loc F P, (σ g).val = Phi f γ (r g).val := fun g hg => by
    have : σ g = γ⁻¹ * push (f : A.R →+* B.R) r g * γ := by rw [hp g hg, cj]; group
    rw [this, Units.val_mul, Units.val_mul]; rfl
  have t2 : (Phi f γ e).trace = 1 := by
    rw [Phi_apply, Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    have : ((f : A.R →+* B.R).mapMatrix e).trace = f e.trace := by simp [Matrix.trace_fin_two]
    rw [this, h2, map_one]
  have i2 : Phi f γ e * Phi f γ e = Phi f γ e := by rw [← map_mul, h1]
  have ee : Phi f γ e = e' := by
    refine trace_one_idempotent_unique (x := algebraMap (OE E) B.R α) (y := algebraMap (OE E) B.R β) (Φ := (σ φ⁻¹).val) i2 t2 k1 k2
      (by rw [cm _ hl, ← map_mul, ← map_mul, h3 _ hl]) (k3 _ hl)
      (isUnit_of_residue_ne_zero₂ B (by rw [map_sub, residueMap_algebraMap₃, residueMap_algebraMap₃]; exact sub_ne_zero.2 hab)) ?_ k5
    have := entriesMemIdeal_maximalIdeal_Phi f γ (show EntriesMemIdeal₂ _ _ from h5)
    rw [map_sub, map_add, Phi_smul, Phi_smul, map_sub, map_one, ← cm _ hl, AlgHom.commutes, AlgHom.commutes] at this
    exact this
  intro g hg
  have := cm g (mem_loc_of_mem_inertia_inf_gal hg)
  rw [h4 g hg, map_add, Phi_smul, Phi_smul, map_sub, map_one, ee, k4 g hg] at this
  exact ⟨(coef k1 k2 this).1.symm, (coef k1 k2 this).2.symm⟩
end
end DerivedPatching.TraceOneIdempotents
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing PolarisedDeformation PolarisedDeformation.th1 TameTaylorWilesSystems.TameRingComponents

namespace DerivedPatching.TraceOneIdempotents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb} {A : CompleteNoetherianLocalAlgebra E} {t : A.R}

theorem hz {x : A.R} (h : ∀ n, x ∈ maximalIdeal A.R ^ (n + 1)) : x = 0 := by
  have : x ∈ ⨅ i, maximalIdeal A.R ^ i := (Submodule.mem_iInf _).2 fun i => Ideal.pow_le_pow_right (Nat.le_succ i) (h i)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top] at this
  simpa using this
theorem pm {B : Type} [CommRing B] {I : Ideal B} {u : B} (h : u - 1 ∈ I) (c : ℕ) : u ^ c - 1 ∈ I := by
  obtain ⟨w, hw⟩ : u - 1 ∣ u ^ c - 1 := by simpa using sub_dvd_pow_sub_pow u 1 c
  rw [hw]; exact I.mul_mem_right _ h
theorem pow_sub_pow_mem_maximalIdeal_pow_of_dvd (ht : t - 1 ∈ maximalIdeal A.R) {n a b : ℕ} (hab : a ≤ b) (d : l ^ n ∣ b - a) :
    t ^ a - t ^ b ∈ maximalIdeal A.R ^ (n + 1) := by
  obtain ⟨c, hc⟩ := d
  have e : b = a + l ^ n * c := by omega
  subst e
  have := pm (pow_prime_pow_sub_one_mem_ideal_pow (l_mem A) ht n) c
  have e2 : t ^ a - t ^ (a + l ^ n * c) = -t ^ a * ((t ^ l ^ n) ^ c - 1) := by rw [pow_add, pow_mul]; ring
  rw [e2]; exact Ideal.mul_mem_left _ _ this
section
variable [NumberField F] [P.IsMaximal]
theorem pow_sub_pow_mem_of_actsAsFrobeniusPower (ht : t - 1 ∈ maximalIdeal A.R) {n a b : ℕ} {g : G} (ha : ActsAsFrobeniusPower F P l n g a) (hb : ActsAsFrobeniusPower F P l n g b) :
    t ^ a - t ^ b ∈ maximalIdeal A.R ^ (n + 1) := by
  have h0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  rcases le_total a b with e | e
  · exact pow_sub_pow_mem_maximalIdeal_pow_of_dvd ht e (pow_dvd_sub_of_Dg h0 e ha hb)
  · have := Ideal.neg_mem_iff _ |>.2 (pow_sub_pow_mem_maximalIdeal_pow_of_dvd ht e (pow_dvd_sub_of_Dg h0 e hb ha))
    rwa [neg_sub] at this
theorem exists_limit_pow_of_actsAsFrobeniusPower (ht : t - 1 ∈ maximalIdeal A.R) {g : G} (hg : g ∈ loc F P) :
    ∃ c, ∀ n j, ActsAsFrobeniusPower F P l n g j → c - t ^ j ∈ maximalIdeal A.R ^ (n + 1) := by
  have h0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have := A.complete
  choose j hj using fun n => exists_Dg_of_mem_loc (F := F) (P := P) h0 hg n
  obtain ⟨L, hL⟩ := prec_ex (I := maximalIdeal A.R) (fun n => t ^ j n) fun m n e =>
    Ideal.pow_le_pow_right m.le_succ (pow_sub_pow_mem_of_actsAsFrobeniusPower ht (hj m) ((hj n).mono' e))
  refine ⟨L, fun n i hi => ?_⟩
  have := Ideal.sub_mem _ (pow_sub_pow_mem_of_actsAsFrobeniusPower ht (hj (n + 1)).mono hi) (hL (n + 1))
  convert this using 1; ring
theorem unr_ex (ht : t - 1 ∈ maximalIdeal A.R) : ∃ χ, DerivedPatching.IsUnramifiedCharacterWithFrobenius F P A χ t := by
  have h0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  choose! C hC using fun g (hg : g ∈ loc F P) => exists_limit_pow_of_actsAsFrobeniusPower (A := A) ht hg
  have Cu : ∀ g ∈ loc F P, IsUnit (C g) := fun g hg => by
    obtain ⟨j, hj⟩ := exists_Dg_of_mem_loc (F := F) (P := P) h0 hg 0
    have h1 := hC g hg 0 j hj
    rw [zero_add, pow_one] at h1
    by_contra hu
    have := Ideal.sub_mem _ (Ideal.sub_mem _ ((mem_maximalIdeal _).2 hu) h1) (pm ht j)
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal _).ne_top (show (1 : A.R) ∈ maximalIdeal A.R by convert this using 1; ring)
  classical
  let χ : G → A.Rˣ := fun g => if h : g ∈ loc F P then (Cu g h).unit else 1
  have hχ : ∀ g ∈ loc F P, (χ g : A.R) = C g := fun g hg => by simp [χ, hg]
  refine ⟨χ, ⟨fun a ha b hb => Units.ext ?_, fun g hg => Units.ext ?_, fun φ hφ => ?_, fun n => ?_⟩⟩
  · rw [Units.val_mul, hχ _ (mul_mem ha hb), hχ _ ha, hχ _ hb, ← sub_eq_zero]
    refine hz fun n => ?_
    obtain ⟨i, hi⟩ := exists_Dg_of_mem_loc (F := F) (P := P) h0 ha n
    obtain ⟨j, hj⟩ := exists_Dg_of_mem_loc (F := F) (P := P) h0 hb n
    have e := Ideal.sub_mem _ (Ideal.sub_mem _ (hC _ (mul_mem ha hb) n _ (hi.mul hj))
      (Ideal.mul_mem_right (C b) _ (hC a ha n i hi))) (Ideal.mul_mem_left _ (t ^ i) (hC b hb n j hj))
    convert e using 1; ring
  · have hl := LocalLiftingRing.B.mem_loc_of_mem_inertia hg
    rw [hχ _ hl, Units.val_one, ← sub_eq_zero]
    refine hz fun n => ?_
    simpa using hC g hl n 0 (Dg_zero_of_mem_inertia hg.1)
  · have hl := LocalLiftingRing.B.frob_loc inferInstance inferInstance hφ
    rw [hχ _ hl, ← sub_eq_zero]
    refine hz fun n => ?_
    have h1 : ActsAsFrobeniusPower F P l n φ 1 := by simpa using Dg_frobenius_pow (l := l) (n := n) hφ 1
    simpa using hC φ hl n 1 h1
  · obtain ⟨N, fd, hN⟩ := ex_N (F := F) (P := P) h0 n
    refine ⟨N, fd, fun g hg hg' => ?_⟩
    rw [hχ _ hg]
    exact Ideal.pow_le_pow_right n.le_succ (by simpa using hC g hg n 0 (hN g hg' hg.1))
theorem unramified_character_unique {χ χ' : G → A.Rˣ} (h : DerivedPatching.IsUnramifiedCharacterWithFrobenius F P A χ t) (h' : DerivedPatching.IsUnramifiedCharacterWithFrobenius F P A χ' t) : ∀ g ∈ loc F P, χ g = χ' g := by
  intro g hg
  obtain ⟨φ, hφ⟩ := exists_frob F P
  refine Units.ext (sub_eq_zero.1 (hz fun n => ?_))
  obtain ⟨N, a, b⟩ := h.cont (n + 1)
  obtain ⟨N', a', b'⟩ := h'.cont (n + 1)
  have hk : FiniteDimensional ℚ F := inferInstance
  obtain ⟨m, σ, u, hσ, hu, hu', rfl⟩ := exists_eq_inertia_mul_pow_mul hk inferInstance hφ (N ⊔ N') (fd_sup a a') g hg
  have f1 := LocalLiftingRing.B.frob_loc hk inferInstance hφ
  have f2 := pow_mem f1 m
  have f3 := LocalLiftingRing.B.mem_loc_of_mem_inertia hσ
  rw [h.hom _ (mul_mem f3 f2) _ hu, h'.hom _ (mul_mem f3 f2) _ hu, h.hom _ f3 _ f2, h'.hom _ f3 _ f2, h.hom.pow f1,
    h'.hom.pow f1, h.ine _ hσ, h'.ine _ hσ]
  have e := Ideal.sub_mem _ (b u hu (Gal_sup_le_left hu')) (b' u hu (Gal_sup_le_right hu'))
  have := Ideal.mul_mem_left _ (t ^ m) e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, h.frob φ hφ, h'.frob φ hφ, one_mul]
  convert this using 1; ring
end
theorem tw_lift {H : Subgroup G} {n : ℕ} {ρb : Rep n (kl l)} {s : Rep n A.R} (hs : IsLift E H ρb (maximalIdeal A.R) s)
    {χ : G → A.Rˣ} (hh : IsHom H χ) (hc : ∀ n : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N →
      (χ g : A.R) - 1 ∈ maximalIdeal A.R ^ n) (h1 : ∀ g ∈ H, (χ g : A.R) - 1 ∈ maximalIdeal A.R) :
    IsLift E H ρb (maximalIdeal A.R) fun g => χ g • s g := by
  obtain ⟨a, b, c⟩ := lift_iff.1 hs
  refine lift_iff.2 ⟨fun x hx y hy => Units.ext ?_, fun N => ?_, fun g hg => Units.ext ?_⟩
  · change ((χ (x * y) : A.R) • (s (x * y)).val) = ((χ x : A.R) • (s x).val) * ((χ y : A.R) • (s y).val)
    rw [hh x hx y hy, a x hx y hy, Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · obtain ⟨U, hU, h⟩ := b N
    obtain ⟨K, fd, hK⟩ := hc N
    refine ⟨U ∩ Gal K, Filter.inter_mem hU ((isOpen_Gal K).mem_nhds (Gal K).one_mem), fun g hg hH i j => ?_⟩
    have e : (((χ g • s g : GL (Fin n) A.R)).val - 1) i j =
        (χ g : A.R) * ((s g).val - 1) i j + ((χ g : A.R) - 1) * (1 : Matrix (Fin n) (Fin n) A.R) i j := by
      change (χ g : A.R) * (s g).val i j - (1 : Matrix (Fin n) (Fin n) A.R) i j = _
      simp only [Matrix.sub_apply]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (h g hg.1 hH i j)) (Ideal.mul_mem_right _ _ (hK g hH hg.2))
  · have e1 : rr A (χ g : A.R) = 1 := by
      have := (ker_residueMap A).symm ▸ h1 g hg
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
      exact this
    have := c g hg
    rw [← this]
    ext i j
    change rr A ((χ g : A.R) * (s g).val i j) = rr A ((s g).val i j)
    rw [map_mul, e1, one_mul]
end DerivedPatching.TraceOneIdempotents
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df2 PolarisedDeformation.th1

namespace DerivedPatching.UniversalDeformationRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {q : ℕ} {Q : Fin q → Ideal Zb} {N : ℕ}

theorem push_mul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep 2 A) (g h : G) :
    push f ρ g * push f ρ h = Matrix.GeneralLinearGroup.map f (ρ g * ρ h) := (map_mul _ _ _).symm

theorem push_pow {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep 2 A) (g : G) (m : ℕ) :
    push f ρ g ^ m = Matrix.GeneralLinearGroup.map f (ρ g ^ m) := (map_pow _ _ _).symm

theorem det_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep 2 A) (g : G) :
    (push f ρ g).val.det = f (ρ g).val.det := (RingHom.map_det f _).symm

theorem isTaylorWilesLift_of_push_eq_conj {A B : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} {r' : Rep 2 B.R} (f : A.R →ₐ[OE E] B.R)
    (β : GL (Fin 2) B.R) (hG : IsTaylorWilesLift F T ρb Q N A r) (hβ : One B β)
    (h : ∀ g ∈ Gal F, push (f : A.R →+* B.R) r g = cj β r' g) : IsTaylorWilesLift F T ρb Q N B r' := by
  have hc := fun {g : G} (hg : g ∈ Gal F) => df1.eq_inv_mul_push_mul f β h hg
  refine ⟨df1.lift_tr f β hG.lift hβ h, fun g hg => ?_, fun P hP hO hS g hg => ?_,
    fun i g hg k hk => ?_, fun i g hg => ?_⟩
  · have e : (r' g).val.det = f (r g).val.det := by
      rw [hc hg, Units.val_mul, Units.val_mul, Matrix.det_units_conj', det_push]; rfl
    have := congrArg f (hG.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [e]; exact this
  · rw [hc hg.2]; simp [push, hG.unr P hP hO hS g hg]
  · have e := (push_mul (f : A.R →+* B.R) r g k).trans
      ((congrArg _ (hG.com i g hg k hk)).trans (push_mul (f : A.R →+* B.R) r k g).symm)
    rw [hc hg.2, hc hk.2]
    calc _ = β⁻¹ * (push (f : A.R →+* B.R) r g * push (f : A.R →+* B.R) r k) * β := by group
      _ = _ := by rw [e]; group
  · have e := (push_pow (f : A.R →+* B.R) r g (l ^ N)).trans (by rw [hG.ord i g hg, map_one])
    rw [hc hg.2, show β⁻¹ * push (f : A.R →+* B.R) r g * β =
      β⁻¹ * push (f : A.R →+* B.R) r g * β⁻¹⁻¹ by simp, conj_pow, e]; group

def GlobalLiftRelations (E : Cf l) (F : Fld) {q : ℕ} (Q : Fin q → Ideal Zb) (N : ℕ) {R : Type} [CommRing R]
    [Algebra (OE E) R] (ρ : Rep 2 R) : Set R :=
  {x | (∃ g ∈ Gal F, x = algebraMap (OE E) R (integralCyclotomicChar E g) * (ρ g).val.det - 1) ∨
    (∃ i, ∃ g ∈ loc F (Q i), ∃ h ∈ loc F (Q i), ∃ j k, x = ((ρ g * ρ h).val - (ρ h * ρ g).val) j k) ∨
    (∃ i, ∃ g ∈ Ine (Q i) ⊓ Gal F, ∃ j k, x = ((ρ g ^ l ^ N).val - 1) j k)}

theorem map_globalLiftRelations_eq_zero {R S : Type} [CommRing R] [CommRing S] [Algebra (OE E) R] (φ : R →+* S)
    (c : OE E →+* S) (hc : ∀ o, φ (algebraMap (OE E) R o) = c o) (ρ : Rep 2 R)
    (h1 : ∀ g ∈ Gal F, c (integralCyclotomicChar E g) * (push φ ρ g).val.det = 1)
    (h2 : ∀ i, ∀ g ∈ loc F (Q i), ∀ h ∈ loc F (Q i), push φ ρ g * push φ ρ h = push φ ρ h * push φ ρ g)
    (h3 : ∀ i, ∀ g ∈ Ine (Q i) ⊓ Gal F, push φ ρ g ^ l ^ N = 1) : ∀ x ∈ GlobalLiftRelations E F Q N ρ, φ x = 0 := by
  rintro x (⟨g, hg, rfl⟩ | ⟨i, g, hg, h, hh, j, k, rfl⟩ | ⟨i, g, hg, j, k, rfl⟩)
  · rw [map_sub, map_mul, hc, map_one, ← det_push, h1 g hg, sub_self]
  · have e := h2 i g hg h hh
    rw [push_mul, push_mul] at e
    have e' : (Matrix.GeneralLinearGroup.map φ (ρ g * ρ h)).val j k =
        (Matrix.GeneralLinearGroup.map φ (ρ h * ρ g)).val j k := by rw [e]
    rw [Matrix.sub_apply, map_sub]; exact sub_eq_zero.2 e'
  · have e : Matrix.GeneralLinearGroup.map φ (ρ g ^ l ^ N) = Matrix.GeneralLinearGroup.map φ 1 := by
      rw [← push_pow, h3 i g hg, map_one]
    have e' : (Matrix.GeneralLinearGroup.map φ (ρ g ^ l ^ N)).val j k =
        (Matrix.GeneralLinearGroup.map φ 1).val j k := by rw [e]
    rw [Matrix.sub_apply, map_sub]; exact sub_eq_zero.2 e'

theorem commute_and_inertia_pow_eq_one_of_relations {R S : Type} [CommRing R] [CommRing S] [Algebra (OE E) R] [Algebra (OE E) S]
    (f : R →ₐ[OE E] S) (ρ : Rep 2 R) (h : ∀ x ∈ GlobalLiftRelations E F Q N ρ, f x = 0) :
    (∀ g ∈ Gal F, algebraMap (OE E) S (integralCyclotomicChar E g) * (push (f : R →+* S) ρ g).val.det = 1) ∧
    (∀ i, ∀ g ∈ loc F (Q i), ∀ k ∈ loc F (Q i),
      push (f : R →+* S) ρ g * push (f : R →+* S) ρ k = push (f : R →+* S) ρ k * push (f : R →+* S) ρ g) ∧
    ∀ i, ∀ g ∈ Ine (Q i) ⊓ Gal F, push (f : R →+* S) ρ g ^ l ^ N = 1 := by
  refine ⟨fun g hg => ?_, fun i g hg k hk => ?_, fun i g hg => ?_⟩
  · have := h _ (Or.inl ⟨g, hg, rfl⟩)
    rw [map_sub, map_mul, map_one, AlgHom.commutes, sub_eq_zero] at this
    rw [det_push]; exact this
  · rw [push_mul, push_mul]
    refine Units.ext (Matrix.ext fun j m => sub_eq_zero.1 ?_)
    have := h _ (Or.inr (Or.inl ⟨i, g, hg, k, hk, j, m, rfl⟩))
    rwa [Matrix.sub_apply, map_sub] at this
  · have e : Matrix.GeneralLinearGroup.map (f : R →+* S) (ρ g ^ l ^ N) =
        Matrix.GeneralLinearGroup.map (f : R →+* S) 1 := by
      refine Units.ext (Matrix.ext fun j m => sub_eq_zero.1 ?_)
      have := h _ (Or.inr (Or.inr ⟨i, g, hg, j, m, rfl⟩))
      rwa [Matrix.sub_apply, map_sub] at this
    rw [push_pow, e, map_one]

theorem framed (hR : Rsi F T E ρb) (hQ : ∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i))
    (hC : ∀ i, ∀ g ∈ loc F (Q i), ∀ h ∈ loc F (Q i), ρb g * ρb h = ρb h * ρb g) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), IsTaylorWilesLift F T ρb Q N R ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R),
      IsTaylorWilesLift F T ρb Q N A σ → ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ Gal F,
        push (f : R.R →+* A.R) ρ g = σ g := by
  obtain ⟨B, hB⟩ := exists_finset_off_imp_out_and_not_same F T hR.reps.1 Q fun i => (hQ i).1
  let Z : Set G := {g | ∃ P : Ideal Zb, P.IsMaximal ∧ GreenbergWilesCohomology.Out F T P ∧ (∀ i, ¬ Same F (Q i) P) ∧
    g ∈ Ine P ⊓ Gal F}
  obtain ⟨R₀, ρ₀, hU⟩ := univExZ hR.fd (Gal F) Z (fun g ⟨_, _, _, _, hg⟩ => hg.2) ρb hR.ovr
    (fun g ⟨P, hP, hO, _, hg⟩ => hR.unr P hP hO g hg)
    (fun N' fN' => by
      obtain ⟨Γ, h1, h2⟩ := mazur_condition_of_trivial_on_inertia (Fact.out : l.Prime) F hR.cm.fd B N' fN'
      exact ⟨Γ, h1, fun Q' _ f hf hs hz hp => h2 Q' f hf hs
        (fun P hP hB' g hg => hz g ⟨P, hP, (hB P hB').1, (hB P hB').2, hg⟩) hp⟩)
  have hrr : ∀ g ∈ Gal F, push (rr R₀) ρ₀ g = ρb g := fun g hg => df1.red_eq hU.1.1 hg
  have hI : Ideal.span (GlobalLiftRelations E F Q N ρ₀) ≤ maximalIdeal R₀.R := by
    rw [Ideal.span_le]; intro x hx
    rw [SetLike.mem_coe, ← ker_residueMap, RingHom.mem_ker]
    exact map_globalLiftRelations_eq_zero (rr R₀) (rs E) (residueMap_algebraMap₃ R₀) ρ₀ (fun g hg => by rw [hrr g hg]; exact hR.det g hg)
      (fun i g hg h hh => by rw [hrr g hg.2, hrr h hh.2]; exact hC i g hg h hh)
      (fun i g hg => by rw [hrr g hg.2, hR.unr _ (hQ i).1 (hQ i).2 g hg, one_pow]) x hx
  let R := quotientCompleteLocal R₀ _ hI
  let π : R₀.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) _
  have hπ := commute_and_inertia_pow_eq_one_of_relations (F := F) (Q := Q) (N := N) π ρ₀ fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hx)
  refine ⟨R, push (π : R₀.R →+* R.R) ρ₀, ⟨lift_push hU.1.1 π fun r hr => map_max π hr, hπ.1,
    fun P hP hO hS g hg => ?_, hπ.2.1, hπ.2.2⟩, fun A σ hσ => ?_⟩
  · simp [push, hU.1.2 g ⟨P, hP, hO, hS, hg⟩]
  obtain ⟨f₀, hf₀, hu⟩ := hU.2 A σ hσ.lift fun g ⟨P, hP, hO, hS, hg⟩ => hσ.unr P hP hO hS g hg
  have hk : Ideal.span (GlobalLiftRelations E F Q N ρ₀) ≤ RingHom.ker f₀ := by
    rw [Ideal.span_le]; intro x hx
    exact map_globalLiftRelations_eq_zero (f₀ : R₀.R →+* A.R) (algebraMap _ A.R) (fun o => f₀.commutes o) ρ₀
      (fun g hg => by rw [hf₀ g hg]; exact hσ.det g hg)
      (fun i g hg h hh => by rw [hf₀ g hg.2, hf₀ h hh.2]; exact hσ.com i g hg h hh)
      (fun i g hg => by rw [hf₀ g hg.2]; exact hσ.ord i g hg) x hx
  refine ⟨Ideal.Quotient.liftₐ _ f₀ hk, fun g hg => ?_, fun f' hf' => ?_⟩
  · rw [push_push, ← hf₀ g hg]; rfl
  · refine Ideal.Quotient.algHom_ext _ (hu (f'.comp π) fun g hg => ?_)
    rw [← hf' g hg, push_push, AlgHom.comp_toRingHom]

end DerivedPatching.UniversalDeformationRing
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df2 PolarisedDeformation.th1
open PolarisedDeformation.df1 hiding Phi

namespace DerivedPatching.UniversalDeformationRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {q : ℕ} {Q : Fin q → Ideal Zb} {N : ℕ}

theorem irrF (hR : Rsi F T E ρb) : Irr (Gal F) ρb := fun V hV => hR.irr V fun h hh v hv => hV h hh.1 v hv

theorem univEx (hR : Rsi F T E ρb) (hQ : ∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i))
    (hC : ∀ i, ∀ g ∈ loc F (Q i), ∀ h ∈ loc F (Q i), ρb g * ρb h = ρb h * ρb g) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (r : Rep 2 R.R), UnG F T ρb Q N R r := by
  obtain ⟨R₀, ρ₀, hGL, hU⟩ := framed (N := N) hR hQ hC
  have ha : 0 < 2 := two_pos
  obtain ⟨gs, hgs, hB⟩ := bas_b ha hR.ovr.1 (irrF hR)
  obtain ⟨cO, w, hcO, hw0, hw⟩ := exW (E := E) ha (fun p => (ρb (gs p)).val)
    (fun p i j => hR.ovr.2.2 _ (hgs p) i j) (fun D hD h0 => inj_of_basis ha _ hB D hD h0)
  have hnear : ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R), IsLift E (Gal F) ρb (maximalIdeal A.R) σ → ∀ p,
      EntriesMemIdeal₂ (maximalIdeal A.R) ((σ (gs p)).val - (algebraMap (OE E) A.R).mapMatrix (cO p)) := by
    intro A σ hσ p
    rw [MI_maximalIdeal_iff_mapMatrix_eq_zero, map_sub]
    have h1 := congrArg Units.val (red_eq hσ (hgs p))
    have h2 : (rr A).mapMatrix ((algebraMap (OE E) A.R).mapMatrix (cO p)) = (ρb (gs p)).val := by
      rw [← hcO p]; ext i j; simp [residueMap_algebraMap₃]
    rw [h2, sub_eq_zero]; exact h1
  set J := Ideal.span (Set.range fun ij : Fin 2 × Fin 2 => Phi w cO gs ρ₀ ij.1 ij.2)
  have hJ : J ≤ maximalIdeal R₀.R := by
    rw [Ideal.span_le]; rintro _ ⟨ij, rfl⟩
    exact MI_Wl_of_forall _ (hnear R₀ ρ₀ hGL.lift) ij.1 ij.2
  let R := quotientCompleteLocal R₀ J hJ
  let π : R₀.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) J
  have hπΦ : Phi w cO gs (push (π : R₀.R →+* R.R) ρ₀) = 0 := by
    ext i j; rw [← phi_map]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(i, j), rfl⟩)
  refine ⟨R, push (π : R₀.R →+* R.R) ρ₀,
    isTaylorWilesLift_of_push_eq_conj π 1 hGL (fun i j => by simp) (fun g _ => by simp [cj]), fun A σ hσ => ?_⟩
  obtain ⟨β, hβ, hΦβ⟩ := norm_ex A ha hw hw0 σ (hnear A σ hσ.lift)
  have hβi : One A β⁻¹ := (MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 (by rw [map_sub, (bar_one A hβ).2, map_one, sub_self])
  have hσ' : IsTaylorWilesLift F T ρb Q N A (cj β σ) := isTaylorWilesLift_of_push_eq_conj (AlgHom.id _ _) β⁻¹ hσ hβi
    (fun g _ => by
      rw [show cj β⁻¹ (cj β σ) g = σ g by simp only [cj]; group]
      simp [push])
  obtain ⟨f₀, hf₀, hu₀⟩ := hU A (cj β σ) hσ'
  have hk : J ≤ RingHom.ker f₀ := by
    rw [Ideal.span_le]; rintro _ ⟨ij, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, phi_map, phi_congr (fun p => hf₀ _ (hgs p)), hΦβ]; rfl
  refine ⟨Ideal.Quotient.liftₐ J f₀ hk, ⟨β, hβ, fun g hg => ?_⟩, fun f' ⟨β', hβ', hf'⟩ => ?_⟩
  · rw [push_push, ← hf₀ g hg]; rfl
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = β' * β⁻¹ := ⟨_, rfl⟩
  have hY : One A Y := (MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 (by
    rw [hYd, map_sub, Units.val_mul, map_mul, (bar_one A hβ').1, (bar_one A hβ).2, mul_one, map_one, sub_self])
  have e1 : cj β' σ = cj Y (cj β σ) := by funext g; simp only [hYd, cj]; group
  have hΦY : Phi w cO gs (cj Y (cj β σ)) = 0 := by
    rw [← e1, ← phi_congr (fun p => hf' _ (hgs p))]
    ext i j
    rw [← phi_map, hπΦ]; simp
  obtain ⟨c, hc⟩ := norm_uniq A ha hw (cj β σ) (fun p => cj_sub_mem_maximalIdeal A hβ (hnear A σ hσ.lift p)) hΦβ Y hY hΦY
  have descentField1 : ∀ x : GL (Fin 2) A.R, Y * x = x * Y := fun x => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hc]
    exact (Matrix.scalar_commute c (fun _ => Commute.all _ _) _).eq)
  have e2 : ∀ g, cj β' σ g = cj β σ g := fun g => by
    rw [e1]; simp only [cj] at *
    calc Y * (β * σ g * β⁻¹) * Y⁻¹ = (β * σ g * β⁻¹) * Y * Y⁻¹ := by rw [descentField1]
      _ = β * σ g * β⁻¹ := by group
  have h3 : f'.comp π = f₀ := hu₀ _ fun g hg => by
    rw [AlgHom.comp_toRingHom, ← push_push, hf' g hg, e2]
  exact Ideal.Quotient.algHom_ext _ (h3.trans (Ideal.Quotient.liftₐ_comp J f₀ hk).symm)

theorem maximalIdeal_le_span_traces_sup_sq (hR : Rsi F T E ρb) {R : CompleteNoetherianLocalAlgebra E} {r : Rep 2 R.R} (hU : UnG F T ρb Q N R r) :
    maximalIdeal R.R ≤ Ideal.span {u | u ∈ Algebra.adjoin (OE E)
      {t : R.R | ∃ g ∈ Gal F, t = (r g).val.trace} ∧ u ∈ maximalIdeal R.R} ⊔ maximalIdeal R.R ^ 2 := by
  set S₀ := Algebra.adjoin (OE E) {t : R.R | ∃ g ∈ Gal F, t = (r g).val.trace}
  set K := Ideal.span {u | u ∈ S₀ ∧ u ∈ maximalIdeal R.R} ⊔ maximalIdeal R.R ^ 2
  have hK : K ≤ maximalIdeal R.R :=
    sup_le (Ideal.span_le.2 fun u hu => hu.2) (Ideal.pow_le_self two_ne_zero)
  let B := quotientCompleteLocal R K hK
  let π : R.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) K
  have hπ : ∀ u ∈ S₀, u ∈ maximalIdeal R.R → π u = 0 := fun u h1 h2 =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨h1, h2⟩))
  obtain ⟨fc, hfc⟩ := exConst R B.R fun o ho => by
    have := hπ (algebraMap _ _ o) (Subalgebra.algebraMap_mem _ _) (R.lam o ho)
    rwa [AlgHom.commutes] at this
  have hGπ : IsTaylorWilesLift F T ρb Q N B (push (π : R.R →+* B.R) r) :=
    isTaylorWilesLift_of_push_eq_conj π 1 hU.1 (fun i j => by simp) (fun g _ => by simp [cj])
  have hGc : IsTaylorWilesLift F T ρb Q N B (push (fc : R.R →+* B.R) r) :=
    isTaylorWilesLift_of_push_eq_conj fc 1 hU.1 (fun i j => by simp) (fun g _ => by simp [cj])
  have htr : ∀ g ∈ Gal F, (push (π : R.R →+* B.R) r g).val.trace =
      (push (fc : R.R →+* B.R) r g).val.trace := by
    intro g hg
    rw [tr_push, tr_push]
    obtain ⟨o, ho⟩ := R.res (r g).val.trace
    have h1 : (r g).val.trace - algebraMap _ _ o ∈ S₀ :=
      sub_mem (Algebra.subset_adjoin ⟨g, hg, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    have e1 := hπ _ h1 ho
    have e2 := hfc _ ho
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at e1 e2
    simp only [RingHom.coe_coe]; rw [e1, e2]
  obtain ⟨-, -, h3⟩ := PolarisedDeformation.D.schur l 2 E (Gal F) ρb B (push (fc : R.R →+* B.R) r) hR.fd two_pos (irrF hR)
    hGc.lift
  obtain ⟨β, hβ, hβr⟩ := h3 _ hGπ.lift htr
  have hβi : One B β⁻¹ := (MI_maximalIdeal_iff_mapMatrix_eq_zero B).2 (by rw [map_sub, (bar_one B hβ).2, map_one, sub_self])
  obtain ⟨f, -, hfu⟩ := hU.2 B _ hGπ
  have e1 : π = f := hfu π ⟨1, fun i j => by simp, fun g _ => by simp [cj]⟩
  have e2 : fc = f := hfu fc ⟨β⁻¹, hβi, fun g hg => by
    simp only [cj]; rw [hβr g hg]; simp only [cj]; group⟩
  intro x hx
  have : π x = 0 := by rw [e1, ← e2]; exact hfc x hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end DerivedPatching.UniversalDeformationRing

theorem DerivedPatching.G.universal_deformation_ring_holds : DerivedPatching.G.Univ := fun _ _ _ _ _ _ _ _ _ hR hQ hC =>
  ⟨DerivedPatching.UniversalDeformationRing.univEx hR hQ hC, fun R _ hU x n => PolarisedDeformation.df2.approx R _ (DerivedPatching.UniversalDeformationRing.maximalIdeal_le_span_traces_sup_sq hR hU) x n⟩

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.th1 TameTaylorWilesSystems.TameRingComponents

namespace DerivedPatching
namespace TraceOneIdempotents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb}
theorem unr_one (hk : FiniteDimensional ℚ F) (hP : P.IsMaximal) {B : CompleteNoetherianLocalAlgebra E} {χ : G → B.Rˣ} {t : B.R}
    (h : IsUnramifiedCharacterWithFrobenius F P B χ t) (ht : t - 1 ∈ maximalIdeal B.R) : ∀ g ∈ loc F P, (χ g : B.R) - 1 ∈ maximalIdeal B.R := by
  intro g hg
  have := nf F
  obtain ⟨φ, hφ⟩ := exists_frob F P
  obtain ⟨N, a, b⟩ := h.cont 1
  obtain ⟨m, σ, u, hσ, hu, hu', rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hk hP hφ N a g hg
  have f1 := LocalLiftingRing.B.frob_loc hk hP hφ
  have f2 := pow_mem f1 m
  have f3 := LocalLiftingRing.B.mem_loc_of_mem_inertia hσ
  rw [h.hom _ (mul_mem f3 f2) _ hu, h.hom _ f3 _ f2, h.hom.pow f1, h.ine _ hσ]
  simp only [one_mul, Units.val_mul, Units.val_pow_eq_pow_val, h.frob φ hφ]
  have e1 := pm ht m
  have e2 : (χ u : B.R) - 1 ∈ maximalIdeal B.R := by simpa using b u hu hu'
  have := Ideal.add_mem _ (Ideal.mul_mem_right (χ u : B.R) _ e1) e2
  convert this using 1; ring
theorem frm1 (hk : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    {ρb : Rep 2 (kl l)} {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 Rv.R} (hv : IsUniv E (loc F P) ρb Rv ρv) {R B : CompleteNoetherianLocalAlgebra E} {r : Rep 2 R.R}
    (hr : IsLift E (Gal F) ρb (maximalIdeal R.R) r) (j : R.R →ₐ[OE E] B.R) (X : Matrix (Fin 2) (Fin 2) B.R)
    (hX : ∀ i j, X i j ∈ maximalIdeal B.R) :
    ∃ (f : Rv.R →ₐ[OE E] B.R) (γ : GL (Fin 2) B.R), γ.val = 1 + X ∧
      ClassifiesUnramifiedTwist F P ρv B (push (j : R.R →+* B.R) r) γ γ.val.det f := by
  have := nf F
  have := hP
  have mX : (rr B).mapMatrix (1 + X) = 1 := by
    rw [map_add, map_one, (df1.MI_maximalIdeal_iff_mapMatrix_eq_zero B).1 hX, add_zero]
  have u : IsUnit (1 + X) := df1.unit_of_map B (by rw [mX]; exact isUnit_one)
  have hγ : One B u.unit := fun i j => by
    change (1 + X - 1) i j ∈ _
    simpa using hX i j
  have ht : (u.unit : GL (Fin 2) B.R).val.det - 1 ∈ maximalIdeal B.R := by
    rw [← ker_residueMap, RingHom.mem_ker, map_sub, map_one, RingHom.map_det, IsUnit.unit_spec, mX]; simp
  obtain ⟨χ, hχ⟩ := unr_ex (F := F) (P := P) ht
  have l1 := PolarisedDeformation.th3.isLift_conjRep (LocalLiftingRing.A.lift_push (PolarisedDeformation.df4.lift_mono hr (inf_le_right : loc F P ≤ Gal F)) j (fun x hx => map_max j hx)) hγ
  obtain ⟨f, hf, -⟩ := hv.2 B _ (tw_lift l1 hχ.hom hχ.cont (unr_one hk hP hχ ht))
  exact ⟨f, u.unit, u.unit_spec, χ, hχ, hf⟩
end TraceOneIdempotents
open TraceOneIdempotents

theorem G.frmExM : G.FrmEx := by
  intro l _ E F hF hE
  have := nf F
  refine ⟨fun P A t hP ht => ?_, fun T ρb Rv ρv R r h₀ e hT hL hr => ?_⟩
  · have := hP
    exact ⟨unr_ex ht, fun χ χ' h h' => unramified_character_unique h h'⟩
  · have : ∀ P : T, ∃ (f : (Rv P).R →ₐ[OE E] (psC R h₀).R) (γ : GL (Fin 2) (psC R h₀).R),
        γ.val = 1 + Matrix.of (fun i j => MvPowerSeries.X (e (P, i, j))) ∧
        ClassifiesUnramifiedTwist F P.1 (ρv P) (psC R h₀) (push (constPowerSeriesAlgHom R h₀ : R.R →+* _) r) γ γ.val.det f := fun P =>
      frm1 hF (hT P.1 P.2) (hL P) hr (constPowerSeriesAlgHom R h₀) _ fun i j => X_max _
    choose f γ h1 h2 using this
    exact ⟨f, fun P => ⟨γ P, h1 P, h2 P⟩⟩

theorem G.taylorWiles_diagonalization : G.DiamondCharactersExist := by
  intro l _ E F P φ ρb α β A r hk hE hP hl hφ hR hU hr
  refine ⟨⟨exists_taylorWiles_characters_of_commute hk hP hφ hR hr, fun ⟨d₁, d₂, h⟩ => commute_of_taylorWiles_characters h⟩, fun d₁ d₂ h => ⟨?_, ?_, ?_,
    fun B f γ σ d₁' d₂' _ hp h' => TWc_characters_map_eq_on_inertia hk hP hφ hR.1 h B f γ σ d₁' d₂' hp h'⟩⟩
  · obtain ⟨e, h1, h2, -, h4, -⟩ := h
    intro g hg n
    have q : (r g ^ n).val = d₁ g ^ n • e + d₂ g ^ n • (1 - e) := by
      rw [Units.val_pow_eq_pow_val, h4 g hg, idempotent_combination_pow h1]
    refine ⟨fun z => ?_, fun ⟨a, b⟩ => Units.ext (by rw [q, a, b]; simp)⟩
    exact coef h1 h2 (q.symm.trans ((congrArg Units.val z).trans (one_f e)))
  · obtain ⟨e, h1, h2, -, h4, -⟩ := h
    intro g hg
    rw [h4 g hg, det_smul_idempotent_add h1 h2]
  · intro τ hτ h1 g hg
    have ile : Ine P ⊓ Gal F ≤ loc F P := fun _ => LocalLiftingRing.B.mem_loc_of_mem_inertia
    exact eq_on_inertia_of_eq_at_tau (α := r) (α' := fun _ => 1) hτ (fun a ha b hb => hr.hom a (ile ha) b (ile hb))
      (fun _ _ _ _ => (mul_one 1).symm) (rep_continuous_mono hr.cont ile)
      (fun N => ⟨Set.univ, Filter.univ_mem, fun g _ _ i j => by simp⟩)
      (fun g hg => ((lift_iff.1 hr).2.2 g (ile hg)).trans (hU g hg)) (fun _ _ => map_one _) h1 g hg
end DerivedPatching
end
