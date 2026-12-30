import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.GluingDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonMatrixCongruence
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section Cong
variable {R : Type} [CommRing R]

theorem mcong_iff (I : Ideal R) (a b : Mat n R) :
    MatrixCongruent I a b ↔ a.map (Ideal.Quotient.mk I) = b.map (Ideal.Quotient.mk I) := by
  constructor
  · intro h; ext i k; simpa [Matrix.map_apply, Ideal.Quotient.eq] using h i k
  · intro h i k
    have := congrFun (congrFun h i) k
    simpa [Matrix.map_apply, Ideal.Quotient.eq] using this

theorem mcong_mono {I J : Ideal R} (h : I ≤ J) {a b : Mat n R} (c : MatrixCongruent I a b) : MatrixCongruent J a b := fun i k => h (c i k)

theorem det_sub_mem {I : Ideal R} {a b : Mat n R} (h : MatrixCongruent I a b) : a.det - b.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  exact congrArg Matrix.det ((mcong_iff I a b).1 h)

theorem map_smul_eq {S : Type} [CommRing S] (g : R →+* S) (c : R) (M : Mat n R) :
    (c • M).map g = g c • M.map g := by ext i k; simp

theorem res1_iff [IsLocalRing R] (M : Mat n R) : IsResiduallyTrivial M ↔ MatrixCongruent (maximalIdeal R) M 1 := by
  simp only [IsResiduallyTrivial, MatrixCongruent, Matrix.sub_apply, mem_maximalIdeal, mem_nonunits_iff]

theorem isUnit_of_sub_one [IsLocalRing R] {a : R} (h : a - 1 ∈ maximalIdeal R) : IsUnit a := by
  by_contra h'
  have : a ∈ maximalIdeal R := (mem_maximalIdeal _).2 h'
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem this h))

theorem isUnit_det_of_res1 [IsLocalRing R] {M : Mat n R} (h : IsResiduallyTrivial M) : IsUnit M.det := by
  apply isUnit_of_sub_one
  simpa using det_sub_mem ((res1_iff M).1 h)

theorem sub_mem_of_mul {I : Ideal R} {a b d d' : R} (hd : IsUnit d) (h1 : a * d - b * d' ∈ I) (h2 : d - d' ∈ I) :
    a - b ∈ I := by
  rw [← Ideal.Quotient.eq] at h1 h2 ⊢
  rw [map_mul, map_mul, ← h2] at h1
  exact (hd.map _).mul_left_injective h1

theorem matrixCongruent_trans {I : Ideal R} {a b c : Mat n R} (h1 : MatrixCongruent I a b) (h2 : MatrixCongruent I b c) : MatrixCongruent I a c :=
  fun i k => by simpa using I.add_mem (h1 i k) (h2 i k)

theorem matrixCongruent_symm {I : Ideal R} {a b : Mat n R} (h : MatrixCongruent I a b) : MatrixCongruent I b a :=
  fun i k => by simpa using I.neg_mem (h i k)

theorem cong_bot {a b : Mat n R} (h : Cong ((⊥ : Ideal R) • (⊤ : Submodule R (Mat n R))) a b) : a = b := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [Submodule.bot_smul, Submodule.mem_bot] at hc
  simp [hc]

theorem matrixCongruent_refl (I : Ideal R) (a : Mat n R) : MatrixCongruent I a a := fun i k => by simp

theorem matrixCongruent_mul {I : Ideal R} {a a' b b' : Mat n R} (h1 : MatrixCongruent I a a') (h2 : MatrixCongruent I b b') : MatrixCongruent I (a * b) (a' * b') := by
  rw [mcong_iff] at *
  rw [Matrix.map_mul, Matrix.map_mul, h1, h2]

theorem matrixCongruent_smul_of_sub_one_mem {I : Ideal R} {c : R} {a b : Mat n R} (hc : c - 1 ∈ I) (h : MatrixCongruent I a b) : MatrixCongruent I (c • a) b := by
  rw [mcong_iff] at *
  have : Ideal.Quotient.mk I c = 1 := by rw [← map_one (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq.2 hc
  rw [map_smul_eq, this, one_smul, h]

theorem matrixCongruent_smul_smul {I : Ideal R} {c c' : R} {a b : Mat n R} (hc : c - c' ∈ I) (h : MatrixCongruent I a b) :
    MatrixCongruent I (c • a) (c' • b) := by
  rw [mcong_iff] at *
  rw [map_smul_eq, map_smul_eq, Ideal.Quotient.eq.2 hc, h]

theorem chart_cong {I : Ideal R} {η : Fin (n + 1) → R} (hη : ∀ i, η i ∈ I) (M : Mat n R) :
    MatrixCongruent I (1 + ∑ i, η i • M ^ i.1) 1 := fun a b => by
  rw [Matrix.add_apply, add_sub_cancel_left, Matrix.sum_apply]
  exact Ideal.sum_mem _ fun i _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ (hη i)

theorem map_chart {S : Type} [CommRing S] (g : R →+* S) (η : Fin (n + 1) → R) (M : Mat n R) :
    (1 + ∑ i, η i • (M - 1) ^ i.1).map g = 1 + ∑ i, g (η i) • (M.map g - 1) ^ i.1 := by
  have h : ∀ A : Mat n R, A.map g = g.mapMatrix A := fun _ => rfl
  rw [h, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h, map_smul_eq, h, map_pow, map_sub, map_one, ← h]

end Cong

section Root
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem isUnit_succ (hp : (p : R) ∈ maximalIdeal R) (hN : ¬ p ∣ n + 1) : IsUnit ((n : R) + 1) := by
  by_contra h
  have hN' : (n : R) + 1 ∈ maximalIdeal R := (mem_maximalIdeal _).2 h
  have cop : Nat.Coprime p (n + 1) := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hN
  have e := Nat.gcd_eq_gcd_ab p (n + 1)
  rw [Nat.Coprime.gcd_eq_one cop] at e
  have e' := congrArg (Int.cast : ℤ → R) e
  push_cast at e'
  apply (maximalIdeal.isMaximal R).ne_top
  rw [Ideal.eq_top_iff_one, e']
  exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hN')

theorem sub_mem_span_pow (hp : (p : R) ∈ maximalIdeal R) (hN : ¬ p ∣ n + 1) {a b : R}
    (ha : a - 1 ∈ maximalIdeal R) (hb : b - 1 ∈ maximalIdeal R) :
    a - b ∈ Ideal.span {a ^ (n + 1) - b ^ (n + 1)} := by
  set s := ∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n + 1 - 1 - i) with hs
  have key : s * (a - b) = a ^ (n + 1) - b ^ (n + 1) := geom_sum₂_mul a b (n + 1)
  have ha' : Ideal.Quotient.mk (maximalIdeal R) a = 1 := by
    rw [← map_one (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq.2 ha
  have hb' : Ideal.Quotient.mk (maximalIdeal R) b = 1 := by
    rw [← map_one (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq.2 hb
  have hs1 : s - ((n : R) + 1) ∈ maximalIdeal R := by
    rw [← Ideal.Quotient.eq]
    simp [hs, map_sum, ha', hb']
  have hsu : IsUnit s := by
    by_contra h
    have hs0 : s ∈ maximalIdeal R := (mem_maximalIdeal _).2 h
    have : (n : R) + 1 ∈ maximalIdeal R := by
      have := sub_mem hs0 hs1; rwa [sub_sub_cancel] at this
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 this)) (isUnit_succ hp hN)
  rw [Ideal.mem_span_singleton]
  exact ⟨↑hsu.unit⁻¹, by rw [← key, mul_comm s, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩

theorem exists_root [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R) (hN : ¬ p ∣ n + 1) {u : R}
    (hu : u - 1 ∈ maximalIdeal R) : ∃ c : R, c ^ (n + 1) = u ∧ c - 1 ∈ maximalIdeal R := by
  have := IsAdicComplete.henselianRing R (maximalIdeal R)
  obtain ⟨c, hc, hc1⟩ := HenselianRing.is_henselian (I := maximalIdeal R) (Polynomial.X ^ (n + 1) - Polynomial.C u)
    (Polynomial.monic_X_pow_sub_C u (Nat.succ_ne_zero n)) 1 (by simpa using neg_mem hu) (by
      have h := (isUnit_succ (R := R) hp hN).map (Ideal.Quotient.mk (maximalIdeal R))
      convert h using 2
      simp)
  refine ⟨c, ?_, hc1⟩
  simpa [sub_eq_zero] using hc

end Root

section CH
variable {R : Type} [CommRing R] [Nontrivial R]

theorem adjoin_eq_sum {M a : Mat n R} (h : a ∈ Algebra.adjoin R {M}) :
    ∃ d : Fin (n + 1) → R, a = ∑ i, d i • (M - 1) ^ i.1 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 h
  set A := M - 1 with hA
  have hg : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : A.charpoly.natDegree = n + 1 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have h1 : Polynomial.aeval M q = Polynomial.aeval A (q.comp (Polynomial.X + 1)) := by
    rw [Polynomial.aeval_comp]; simp [hA]
  set q' := q.comp (Polynomial.X + 1)
  have h2 : Polynomial.aeval A q' = Polynomial.aeval A (q' %ₘ A.charpoly) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div q' A.charpoly]
    simp [Matrix.aeval_self_charpoly]
  have hne : A.charpoly ≠ 1 := by
    intro h1; have := congrArg Polynomial.natDegree h1; simp [hdeg] at this
  have hlt : (q' %ₘ A.charpoly).natDegree < n + 1 := lt_of_lt_of_eq (Polynomial.natDegree_modByMonic_lt q' hg hne) hdeg
  refine ⟨fun i => (q' %ₘ A.charpoly).coeff i.1, ?_⟩
  rw [h1, h2, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range (fun i => (q' %ₘ A.charpoly).coeff i • A ^ i)]

theorem smul_adjoin_eq_sum {J : Ideal R} {M E : Mat n R} (h : E ∈ J • (Algebra.adjoin R {M}).toSubmodule) :
    ∃ c : Fin (n + 1) → R, (∀ i, c i ∈ J) ∧ E = ∑ i, c i • (M - 1) ^ i.1 := by
  refine Submodule.smul_induction_on h (fun a ha m hm => ?_) (fun x y hx hy => ?_)
  · obtain ⟨d, rfl⟩ := adjoin_eq_sum (M := M) hm
    exact ⟨fun i => a * d i, fun i => J.mul_mem_right _ ha, by simp [Finset.smul_sum, smul_smul]⟩
  · obtain ⟨c, hc, ex⟩ := hx
    obtain ⟨c', hc', ey⟩ := hy
    exact ⟨c + c', fun i => J.add_mem (hc i) (hc' i), by rw [ex, ey, ← Finset.sum_add_distrib]; simp [add_smul]⟩

end CH

section PS
variable {E : PField p} [FiniteDimensional ℚ_[p] E] (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B)

theorem e_C (a : IntegerSubring₂ E) : e (PowerSeries.C a) = algebraMap (IntegerSubring₂ E) B a := by rw [← e.commutes a]; rfl

theorem X_mem : e PowerSeries.X ∈ maximalIdeal B := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  have h' : IsUnit (PowerSeries.X : PowerSeries (IntegerSubring₂ E)) := by simpa using h.map e.symm
  rw [PowerSeries.isUnit_iff_constantCoeff] at h'
  simp at h'

theorem p_mem : (p : B) ∈ maximalIdeal B := (mem_maximalIdeal _).2 B.p_nonunit

theorem p_mem' : (p : IntegerSubring₂ E) ∈ maximalIdeal (IntegerSubring₂ E) := (mem_maximalIdeal _).2 (DomainFamilyAlgebra.p_nonunit E)

theorem mem_a_of (P : PowerSeries (IntegerSubring₂ E)) (h0 : PowerSeries.constantCoeff P = 0)
    (hc : ∀ m, PowerSeries.coeff m P ∈ maximalIdeal (IntegerSubring₂ E)) : e P ∈ aIdeal B e := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E)
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hd : ∀ m, ∃ d, PowerSeries.coeff m P = ϖ * d := fun m => by
    have := hc m; rw [hm, Ideal.mem_span_singleton] at this; exact this
  choose d hd using hd
  have hP : P = PowerSeries.C ϖ * PowerSeries.X * PowerSeries.mk (fun m => d (m + 1)) := by
    ext m
    rcases m with _ | m
    · simp [h0]
    · rw [hd, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  rw [hP, map_mul, map_mul, e_C]
  unfold aIdeal
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨ϖ, hϖ.not_isUnit, rfl⟩)

theorem coeff_of_mem_a {b : B} (h : b ∈ aIdeal B e) :
    PowerSeries.constantCoeff (e.symm b) = 0 ∧ ∀ m, PowerSeries.coeff m (e.symm b) ∈ maximalIdeal (IntegerSubring₂ E) := by
  unfold aIdeal at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have : e.symm (algebraMap (IntegerSubring₂ E) B a * e PowerSeries.X) = PowerSeries.C a * PowerSeries.X := by
      rw [← e_C, ← map_mul, AlgEquiv.symm_apply_apply]
    rw [this]
    refine ⟨by simp, fun m => ?_⟩
    rw [PowerSeries.coeff_C_mul]
    exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 ha)
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨by simp [hx.1, hy.1], fun m => ?_⟩
    simpa using Ideal.add_mem _ (hx.2 m) (hy.2 m)
  | smul a x _ hx =>
    refine ⟨by simp [hx.1], fun m => ?_⟩
    rw [smul_eq_mul, map_mul, PowerSeries.coeff_mul]
    exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (hx.2 _)

theorem mem_X_of_const {P : PowerSeries (IntegerSubring₂ E)} (h : PowerSeries.constantCoeff P = 0) :
    e P ∈ Ideal.span {e PowerSeries.X} := by
  obtain ⟨Q, rfl⟩ := PowerSeries.X_dvd_iff.2 h
  rw [map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem a_le_X : aIdeal B e ≤ Ideal.span {e PowerSeries.X} := fun b hb => by
  simpa using mem_X_of_const B e (coeff_of_mem_a B e hb).1

theorem const_of_mem_X {b : B} (h : b ∈ Ideal.span {e PowerSeries.X}) : PowerSeries.constantCoeff (e.symm b) = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  simp

theorem X_le_max : Ideal.span {e PowerSeries.X} ≤ maximalIdeal B := by
  rw [Ideal.span_le, Set.singleton_subset_iff]; exact X_mem B e

def PrimeVariablePowerIdeal (j : ℕ) : Ideal B := Ideal.span {(p : B) ^ j} ⊔ Ideal.span {e PowerSeries.X ^ j}

theorem mem_Q_of {j : ℕ} (P : PowerSeries (IntegerSubring₂ E)) (h : ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff m P) :
    e P ∈ PrimeVariablePowerIdeal B e j := by
  choose d hd using h
  have hP : P = PowerSeries.C ((p : IntegerSubring₂ E) ^ j) * PowerSeries.mk (fun m => if hm : m < j then d m hm else 0)
      + PowerSeries.X ^ j * PowerSeries.mk (fun m => PowerSeries.coeff (m + j) P) := by
    ext m
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    by_cases hm : m < j
    · rw [dif_pos hm, if_neg (by omega), add_zero, ← hd m hm]
    · rw [dif_neg hm, if_pos (by omega), mul_zero, zero_add, PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega)]
  rw [hP, map_add, map_mul, map_mul, e_C, map_pow, map_natCast, map_pow]
  unfold PrimeVariablePowerIdeal
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

theorem coeff_of_mem_Q {j : ℕ} {b : B} (h : b ∈ PrimeVariablePowerIdeal B e j) :
    ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff m (e.symm b) := by
  unfold PrimeVariablePowerIdeal at h
  rw [← Ideal.span_union, Set.singleton_union] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · intro m _
      rw [map_pow, map_natCast, ← map_natCast (PowerSeries.C (R := IntegerSubring₂ E)) p, ← map_pow, PowerSeries.coeff_C]
      split_ifs <;> simp
    · intro m hm
      rw [map_pow, AlgEquiv.symm_apply_apply, PowerSeries.coeff_X_pow, if_neg (by omega)]
      exact dvd_zero _
  | zero => intro m _; simp
  | add x y _ _ hx hy => intro m hm; rw [map_add, map_add]; exact dvd_add (hx m hm) (hy m hm)
  | smul a x _ hx =>
    intro m hm
    rw [smul_eq_mul, map_mul, PowerSeries.coeff_mul]
    exact Finset.dvd_sum fun q hq => Dvd.dvd.mul_left (hx _ (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega)) _

theorem Q_le_max {j : ℕ} (hj : 1 ≤ j) : PrimeVariablePowerIdeal B e j ≤ maximalIdeal B := by
  unfold PrimeVariablePowerIdeal
  refine sup_le ?_ ?_ <;> rw [Ideal.span_le, Set.singleton_subset_iff]
  · exact Ideal.pow_mem_of_mem _ (p_mem B) _ (by omega)
  · exact Ideal.pow_mem_of_mem _ (X_mem B e) _ (by omega)

theorem span_X_pow_le_primeVariablePowerIdeal (j : ℕ) : Ideal.span {e PowerSeries.X ^ j} ≤ PrimeVariablePowerIdeal B e j := le_sup_right

theorem inf_le_I {ν j : ℕ} (hj : 7 * ν + 8 ≤ j) :
    aIdeal B e ⊓ PrimeVariablePowerIdeal B e j ≤
      Ideal.span {(p : B) ^ (7 * ν)} * aIdeal B e ⊔ Ideal.span {e PowerSeries.X ^ 7} * aIdeal B e := by
  rintro b ⟨ha, hq⟩
  obtain ⟨h0, hc⟩ := coeff_of_mem_a B e ha
  have hq' := coeff_of_mem_Q B e hq
  choose d hd using hq'
  set P := e.symm b with hPdef
  let T := PowerSeries.mk fun m => if hm : 0 < m ∧ m < j then (p : IntegerSubring₂ E) ^ (j - 7 * ν) * d m hm.2 else 0
  let U := PowerSeries.mk fun m => if j ≤ m + 7 then PowerSeries.coeff (m + 7) P else 0
  have hP : P = PowerSeries.C ((p : IntegerSubring₂ E) ^ (7 * ν)) * T + PowerSeries.X ^ 7 * U := by
    ext m
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [T, U, PowerSeries.coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp [h0]
    by_cases hmj : m < j
    · rw [dif_pos ⟨Nat.pos_of_ne_zero hm0, hmj⟩, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), ← hd m hmj]
      split_ifs with h7 h8
      · omega
      · rw [add_zero]
      · rw [add_zero]
    · rw [dif_neg (by omega), mul_zero, zero_add, if_pos (by omega), if_pos (by omega), Nat.sub_add_cancel (by omega)]
  have hT : e T ∈ aIdeal B e := by
    refine mem_a_of B e T ?_ fun m => ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [T]
    · simp only [T, PowerSeries.coeff_mk]
      split_ifs
      · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (p_mem' (E := E)) _ (by omega))
      · exact Ideal.zero_mem _
  have hU : e U ∈ aIdeal B e := by
    refine mem_a_of B e U ?_ fun m => ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp only [U, PowerSeries.coeff_mk]; rw [if_neg (by omega)]
    · simp only [U, PowerSeries.coeff_mk]
      split_ifs
      · exact hc _
      · exact Ideal.zero_mem _
  rw [← e.apply_symm_apply b, ← hPdef, hP, map_add, map_mul, map_mul, e_C, map_pow, map_natCast, map_pow]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hT))
    (Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hU))

section F
variable (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p)) (hκ : ∀ a, κ a = 0 ↔ ¬ IsUnit a)
  (f : B →+* PowerSeries (AlgebraicClosure (ZMod p))) (hf : ∀ a, f (e a) = PowerSeries.map κ a)
include hκ hf

theorem f_eq_zero_of_mem_a {b : B} (h : b ∈ aIdeal B e) : f b = 0 := by
  have := (coeff_of_mem_a B e h).2
  rw [← e.apply_symm_apply b, hf]
  ext m
  rw [PowerSeries.coeff_map, map_zero, (hκ _).2 ((mem_maximalIdeal _).1 (this m))]

theorem mem_a_of_X_f {b : B} (hX : b ∈ Ideal.span {e PowerSeries.X}) (hb : f b = 0) : b ∈ aIdeal B e := by
  have h0 := const_of_mem_X B e hX
  rw [← e.apply_symm_apply b] at hb ⊢
  refine mem_a_of B e _ h0 fun m => ?_
  rw [hf] at hb
  have := congrArg (PowerSeries.coeff m) hb
  rw [PowerSeries.coeff_map, map_zero] at this
  exact (mem_maximalIdeal _).2 ((hκ _).1 this)

theorem matCong_sup_of_matCong {ν j : ℕ} (hj : 7 * ν + 8 ≤ j) {a b : Mat n B} (hX : MatrixCongruent (Ideal.span {e PowerSeries.X}) a b)
    (hfm : a.map f = b.map f) (hQ : MatrixCongruent (PrimeVariablePowerIdeal B e j) a b) :
    MatrixCongruent (Ideal.span {(p : B) ^ (7 * ν)} * aIdeal B e ⊔ Ideal.span {e PowerSeries.X ^ 7} * aIdeal B e) a b :=
  fun i k => inf_le_I B e hj ⟨mem_a_of_X_f B e κ hκ f hf (hX i k)
    (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun hfm i) k), hQ i k⟩

end F

def lz (c : PowerSeries (ZMod p)) : PowerSeries (IntegerSubring₂ E) := PowerSeries.mk fun m => ((PowerSeries.coeff m c).val : IntegerSubring₂ E)

omit [FiniteDimensional ℚ_[p] E] in
theorem liftZModSeries_zero : lz (E := E) (0 : PowerSeries (ZMod p)) = 0 := by ext m; simp [lz]

theorem κ_val (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p)) (a : ZMod p) :
    κ ((a.val : ℕ) : IntegerSubring₂ E) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a := by
  rw [map_natCast]; conv_rhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast]

theorem map_liftZModSeries (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p)) (f : B →+* PowerSeries (AlgebraicClosure (ZMod p)))
    (hf : ∀ a, f (e a) = PowerSeries.map κ a) (c : PowerSeries (ZMod p)) :
    f (e (lz c)) = PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) c := by
  rw [hf]; ext m; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, lz, PowerSeries.coeff_mk, κ_val]

theorem liftZModSeries_mem_span_X_pow {j : ℕ} {c : PowerSeries (ZMod p)} (h : c ∈ Ideal.span {PowerSeries.X ^ j}) :
    e (lz c) ∈ Ideal.span {e PowerSeries.X ^ j} := by
  rw [Ideal.mem_span_singleton] at h
  have h' : PowerSeries.X ^ j ∣ lz (E := E) c := PowerSeries.X_pow_dvd_iff.2 fun m hm => by
    simp [lz, PowerSeries.X_pow_dvd_iff.1 h m hm]
  obtain ⟨Q, hQ⟩ := h'
  rw [hQ, map_mul, map_pow]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end PS

section Glue
variable {E : PField p} [FiniteDimensional ℚ_[p] E] (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B)
  (j : ℕ) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (y : Arc p n) (x : 𝔾 p → Mat n (PowerSeries (IntegerSubring₂ E)))

def xt (g : 𝔾 p) : Mat n B := Matrix.of fun i k => e (PowerSeries.mk fun m => if m = 0 then r g i k
  else if m < j then PowerSeries.coeff m (x g i k) else ((PowerSeries.coeff m (y g i k)).val : IntegerSubring₂ E))

def ut (g : 𝔾 p) : B := (rB B r g).det * Ring.inverse (xt B e j r y x g).det

open Classical in
def ct (g : 𝔾 p) : B :=
  if h : ∃ c : B, c ^ (n + 1) = ut B e j r y x g ∧ c - 1 ∈ maximalIdeal B then h.choose else 1

theorem constantMatrix_apply (g : 𝔾 p) (i k : Fin (n + 1)) : rB B r g i k = e (PowerSeries.C (r g i k)) := by rw [e_C]; rfl

theorem xt_congr_rB_mod_X (g : 𝔾 p) : MatrixCongruent (Ideal.span {e PowerSeries.X}) (xt B e j r y x g) (rB B r g) := fun i k => by
  rw [constantMatrix_apply, xt, Matrix.of_apply, ← map_sub]
  refine mem_X_of_const B e ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  simp

theorem xt_congr_map_mod_Qj (g : 𝔾 p) (hl : ∀ i k, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff 0 (x g i k) - r g i k) :
    MatrixCongruent (PrimeVariablePowerIdeal B e j) (xt B e j r y x g) ((x g).map e) := fun i k => by
  rw [xt, Matrix.of_apply, Matrix.map_apply, ← map_sub]
  refine mem_Q_of B e _ fun m hm => ?_
  rw [map_sub, PowerSeries.coeff_mk]
  split_ifs with h0
  · subst h0; rw [← neg_sub]; exact (dvd_neg).2 (hl i k)
  · simp

theorem res1_xt (g : 𝔾 p) (hr1 : IsResiduallyTrivial (r g)) : IsResiduallyTrivial (xt B e j r y x g) := by
  rw [res1_iff]
  refine matrixCongruent_trans (mcong_mono (X_le_max B e) (xt_congr_rB_mod_X B e j r y x g)) ?_
  exact (res1_iff _).1 (DomainFamilyAlgebra.res_map (algebraMap (IntegerSubring₂ E) B) hr1)

theorem isUnit_det_gluingMatrix (g : 𝔾 p) (hr1 : IsResiduallyTrivial (r g)) : IsUnit (xt B e j r y x g).det :=
  isUnit_det_of_res1 (res1_xt B e j r y x g hr1)

theorem unit_mul_det_eq_det (g : 𝔾 p) (hr1 : IsResiduallyTrivial (r g)) : ut B e j r y x g * (xt B e j r y x g).det = (rB B r g).det := by
  rw [ut, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_det_gluingMatrix B e j r y x g hr1), mul_one]

theorem ut_sub_one_eq_det_sub_mul_inverse (g : 𝔾 p) (hr1 : IsResiduallyTrivial (r g)) :
    ut B e j r y x g - 1 = ((rB B r g).det - (xt B e j r y x g).det) * Ring.inverse (xt B e j r y x g).det := by
  rw [sub_mul, Ring.mul_inverse_cancel _ (isUnit_det_gluingMatrix B e j r y x g hr1)]; rfl

theorem ct_pow_eq_and_sub_one_mem (hN : ¬ p ∣ n + 1) (g : 𝔾 p) (hu : ut B e j r y x g - 1 ∈ maximalIdeal B) :
    ct B e j r y x g ^ (n + 1) = ut B e j r y x g ∧ ct B e j r y x g - 1 ∈ maximalIdeal B := by
  have h := exists_root (R := B) (p_mem B) hN hu
  rw [ct, dif_pos h]; exact h.choose_spec

theorem ct_sub_one_mem (hN : ¬ p ∣ n + 1) (g : 𝔾 p) (hu : ut B e j r y x g - 1 ∈ maximalIdeal B) {J : Ideal B}
    (hJ : ut B e j r y x g - 1 ∈ J) : ct B e j r y x g - 1 ∈ J := by
  have h := ct_pow_eq_and_sub_one_mem B e j r y x hN g hu
  have := sub_mem_span_pow (p_mem B) hN h.2 (show (1 : B) - 1 ∈ maximalIdeal B by simp)
  rw [one_pow, h.1] at this
  exact (Ideal.span_singleton_le_iff_mem _).2 hJ this

section F
variable (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p)) (hκ : ∀ a, κ a = 0 ↔ ¬ IsUnit a)
  (f : B →+* PowerSeries (AlgebraicClosure (ZMod p))) (hf : ∀ a, f (e a) = PowerSeries.map κ a)
include hκ hf

theorem κ_one {g : 𝔾 p} (hr1 : IsResiduallyTrivial (r g)) (i k : Fin (n + 1)) : κ (r g i k) = κ ((1 : Mat n (IntegerSubring₂ E)) i k) := by
  have := (hκ _).2 (hr1 i k); rwa [Matrix.sub_apply, map_sub, sub_eq_zero] at this

theorem xt_map_eq_map_algebraMap (g : 𝔾 p) (hr1 : IsResiduallyTrivial (r g)) (hy1 : IsResiduallyTrivial (y g))
    (hright : ∀ i k, ∀ m < j, ¬ IsUnit (PowerSeries.coeff m (x g i k) - ((PowerSeries.coeff m (y g i k)).val : IntegerSubring₂ E))) :
    (xt B e j r y x g).map f = (y g).map (PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) := by
  ext i k m
  rw [Matrix.map_apply, Matrix.map_apply, xt, Matrix.of_apply, hf, PowerSeries.coeff_map, PowerSeries.coeff_map,
    PowerSeries.coeff_mk]
  split_ifs with h0 h1
  · subst h0
    have e2 : PowerSeries.coeff 0 (y g i k) = PowerSeries.coeff 0 ((1 : Mat n (PowerSeries (ZMod p))) i k) := by
      have := hy1 i k
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, Matrix.sub_apply, map_sub,
        sub_eq_zero] at this
      simpa using this
    rw [κ_one B e r κ hκ f hf hr1, e2]
    rcases eq_or_ne i k with rfl | hik <;> simp [Matrix.one_apply_ne, *]
  · have := (hκ _).2 (hright i k m h1); rwa [map_sub, sub_eq_zero, κ_val] at this
  · exact κ_val κ _

theorem rB_map_eq_one (g : 𝔾 p) (hr1 : IsResiduallyTrivial (r g)) : (rB B r g).map f = 1 := by
  ext i k
  rw [Matrix.map_apply, constantMatrix_apply, hf, PowerSeries.map_C, κ_one B e r κ hκ f hf hr1]
  rcases eq_or_ne i k with rfl | hik <;> simp [Matrix.one_apply_ne, *]

theorem ut_sub_one_mem_aIdeal (g : 𝔾 p) (hr1 : IsResiduallyTrivial (r g)) (hy1 : IsResiduallyTrivial (y g))
    (hright : ∀ i k, ∀ m < j, ¬ IsUnit (PowerSeries.coeff m (x g i k) - ((PowerSeries.coeff m (y g i k)).val : IntegerSubring₂ E)))
    (hdet : (y g).det = 1) : ut B e j r y x g - 1 ∈ aIdeal B e := by
  rw [ut_sub_one_eq_det_sub_mul_inverse B e j r y x g hr1]
  refine Ideal.mul_mem_right _ _ (mem_a_of_X_f B e κ hκ f hf ?_ ?_)
  · simpa using (Ideal.span {e PowerSeries.X}).neg_mem (det_sub_mem (xt_congr_rB_mod_X B e j r y x g))
  · rw [map_sub, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      rB_map_eq_one B e r κ hκ f hf g hr1, xt_map_eq_map_algebraMap B e j r y x κ hκ f hf g hr1 hy1 hright, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, hdet]
    simp

end F
end Glue

section Cont
variable {E : PField p} [FiniteDimensional ℚ_[p] E] (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B)
  (j : ℕ) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (y : Arc p n) (x : 𝔾 p → Mat n (PowerSeries (IntegerSubring₂ E)))

theorem coeff_eq_zero_of_mem_maximalIdeal_pow {a : PowerSeries (ZMod p)} {m : ℕ} (h : a ∈ maximalIdeal (PowerSeries (ZMod p)) ^ m) :
    ∀ l < m, PowerSeries.coeff l a = 0 := by
  have hle : maximalIdeal (PowerSeries (ZMod p)) ≤ Ideal.span {PowerSeries.X} := fun b hb => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hb
    exact hb
  have := Ideal.pow_right_mono hle m h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  exact PowerSeries.X_pow_dvd_iff.1 this

theorem alg_mem_pow {m : ℕ} {a : IntegerSubring₂ E} (h : a ∈ maximalIdeal (IntegerSubring₂ E) ^ m) :
    algebraMap (IntegerSubring₂ E) B a ∈ maximalIdeal B ^ m := by
  have := Ideal.mem_map_of_mem (algebraMap (IntegerSubring₂ E) B) h
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono (map_maximalIdeal_le _) m this

theorem e_mem_pow {m : ℕ} (P : PowerSeries (IntegerSubring₂ E)) (h0 : PowerSeries.coeff 0 P ∈ maximalIdeal (IntegerSubring₂ E) ^ m)
    (h : ∀ l, 0 < l → l < m → PowerSeries.coeff l P = 0) : e P ∈ maximalIdeal B ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hP : P = PowerSeries.C (PowerSeries.coeff 0 P) +
      PowerSeries.X ^ m * PowerSeries.mk (fun l => PowerSeries.coeff (l + m) P) := by
    ext l
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    rcases Nat.lt_or_ge l m with hlm | hlm
    · by_cases hl0 : l = 0
      · subst hl0; rw [if_pos rfl, if_neg (by omega), add_zero]
      · rw [h l (by omega) hlm, if_neg hl0, if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos hlm, zero_add, Nat.sub_add_cancel hlm]
  rw [hP, map_add, map_mul, map_pow, e_C]
  exact add_mem (alg_mem_pow B h0) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (X_mem B e) m))

theorem xt_sub_mem_maximalIdeal_pow (m : ℕ) (g g' : 𝔾 p) (hr : ∀ i k, r g' i k - r g i k ∈ maximalIdeal (IntegerSubring₂ E) ^ m)
    (hx : x g' = x g) (hy : ∀ i k, ∀ l < m, PowerSeries.coeff l (y g' i k) = PowerSeries.coeff l (y g i k))
    (i k : Fin (n + 1)) : xt B e j r y x g' i k - xt B e j r y x g i k ∈ maximalIdeal B ^ m := by
  rw [xt, xt, Matrix.of_apply, Matrix.of_apply, ← map_sub]
  refine e_mem_pow B e _ ?_ fun l hl hlm => ?_
  · rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_pos rfl, if_pos rfl]; exact hr i k
  · rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hl0 : l ≠ 0 := by omega
    simp only [hl0, if_false]
    split_ifs
    · rw [hx, sub_self]
    · rw [hy i k l hlm, sub_self]

theorem cont_glue (hN : ¬ p ∣ n + 1) (K : Subgroup (𝔾 p)) (hrc : IsCont (IntegerSubring₂ E) fun g : K => r g)
    (hxc : IsLocallyConstant fun g : K => x g) (hyc : IsCont (PowerSeries (ZMod p)) fun g : K => y g)
    (hres : ∀ g : K, IsResiduallyTrivial (r g)) (hu : ∀ g : K, ut B e j r y x g - 1 ∈ maximalIdeal B) :
    IsCont B fun g : K => ct B e j r y x g • xt B e j r y x g := by
  rw [DomainFamilyAlgebra.isCont_mat]
  intro i k
  rw [isCont_self_iff]
  intro m t
  have h1 : ∀ᶠ t' : K in nhds t, ∀ i k, r t' i k - r t i k ∈ maximalIdeal (IntegerSubring₂ E) ^ m := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro k
    exact isCont_self_iff.1 (DomainFamilyAlgebra.isCont_mat.1 hrc i k) m t
  have h2 := hxc.eventually_eq t
  have h3 : ∀ᶠ t' : K in nhds t, ∀ i k, ∀ l < m, PowerSeries.coeff l (y t' i k) = PowerSeries.coeff l (y t i k) := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro k
    filter_upwards [isCont_self_iff.1 (DomainFamilyAlgebra.isCont_mat.1 hyc i k) m t] with t' ht' l hl
    have := coeff_eq_zero_of_mem_maximalIdeal_pow ht' l hl
    rwa [map_sub, sub_eq_zero] at this
  filter_upwards [h1, h2, h3] with t' a b c
  have hxt : MatrixCongruent (maximalIdeal B ^ m) (xt B e j r y x t') (xt B e j r y x t) :=
    fun i k => xt_sub_mem_maximalIdeal_pow B e j r y x m t t' a b c i k
  have hd := det_sub_mem hxt
  have hrd : (rB B r t').det - (rB B r t).det ∈ maximalIdeal B ^ m := by
    refine det_sub_mem fun i k => ?_
    simp only [rB, Matrix.map_apply, ← map_sub]
    exact alg_mem_pow B (a i k)
  have hut : ut B e j r y x t' - ut B e j r y x t ∈ maximalIdeal B ^ m :=
    sub_mem_of_mul (isUnit_det_gluingMatrix B e j r y x t' (hres t'))
      (by rw [unit_mul_det_eq_det B e j r y x t' (hres t'), unit_mul_det_eq_det B e j r y x t (hres t)]; exact hrd) hd
  have hct : ct B e j r y x t' - ct B e j r y x t ∈ maximalIdeal B ^ m := by
    have hs' := ct_pow_eq_and_sub_one_mem B e j r y x hN t' (hu t')
    have hs := ct_pow_eq_and_sub_one_mem B e j r y x hN t (hu t)
    have := sub_mem_span_pow (p_mem B) hN hs'.2 hs.2
    rw [hs'.1, hs.1] at this
    exact (Ideal.span_singleton_le_iff_mem _).2 hut this
  show (ct B e j r y x t' • xt B e j r y x t') i k - (ct B e j r y x t • xt B e j r y x t) i k ∈ _
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have : ct B e j r y x t' * xt B e j r y x t' i k - ct B e j r y x t * xt B e j r y x t i k =
      ct B e j r y x t' * (xt B e j r y x t' i k - xt B e j r y x t i k) +
        (ct B e j r y x t' - ct B e j r y x t) * xt B e j r y x t i k := by ring
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ (hxt i k)) (Ideal.mul_mem_right _ _ hct)

theorem link_sub {a b : Mat n (PowerSeries (IntegerSubring₂ E))}
    (h : ∀ i k, ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff m ((a - b) i k)) : MatrixCongruent (PrimeVariablePowerIdeal B e j) (a.map e) (b.map e) :=
  fun i k => by
    have := mem_Q_of B e _ (h i k)
    rwa [Matrix.sub_apply, map_sub] at this

theorem link_one {a : Mat n (PowerSeries (IntegerSubring₂ E))}
    (h : ∀ i k, ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff m ((a - 1) i k)) : MatrixCongruent (PrimeVariablePowerIdeal B e j) (a.map e) 1 := by
  have := link_sub B e j h
  have e1 : (1 : Mat n (PowerSeries (IntegerSubring₂ E))).map e = 1 := by
    change (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix 1 = 1; rw [map_one]
  rwa [e1] at this

theorem link_mul {a b c : Mat n (PowerSeries (IntegerSubring₂ E))}
    (h : ∀ i k, ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff m ((c - a * b) i k)) :
    MatrixCongruent (PrimeVariablePowerIdeal B e j) (c.map e) (a.map e * b.map e) := by
  have := link_sub B e j h
  have e1 : (a * b).map e = a.map e * b.map e := by
    change (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix _ = (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix a *
      (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix b
    rw [map_mul]
  rwa [e1] at this

theorem link_frame {a E' : Mat n (PowerSeries (IntegerSubring₂ E))} {b : Mat n (IntegerSubring₂ E)}
    (h : ∀ i k, ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣
      PowerSeries.coeff m ((a * (1 + E') - (1 + E') * b.map PowerSeries.C) i k)) :
    MatrixCongruent (PrimeVariablePowerIdeal B e j) (a.map e * (1 + E'.map e)) ((1 + E'.map e) * b.map (algebraMap (IntegerSubring₂ E) B)) := by
  have := link_sub B e j h
  have e1 : (a * (1 + E')).map e = a.map e * (1 + E'.map e) := by
    change (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix _ = (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix a *
      (1 + (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix E')
    rw [map_mul, map_add, map_one]
  have e2 : ((1 + E') * b.map PowerSeries.C).map e = (1 + E'.map e) * b.map (algebraMap (IntegerSubring₂ E) B) := by
    change (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix _ = (1 + (e : PowerSeries (IntegerSubring₂ E) →+* B).mapMatrix E') * _
    rw [map_mul, map_add, map_one]
    congr 1
    ext i k
    simp [e_C]
  rwa [e1, e2] at this

end Cont

open Classical in
def arcChartCoeff (j : ℕ) (y : Arc p n) (τ φ : 𝔾 p) : Fin (n + 1) → PowerSeries (ZMod p) :=
  if h : y τ ≠ 1 ∧ ∃ c : Fin (n + 1) → PowerSeries (ZMod p), (∀ i, c i ∈ Ideal.span {PowerSeries.X ^ j}) ∧
    y τ = 1 + ∑ i, c i • (y φ - 1) ^ i.1 then h.2.choose else 0

theorem congruenceCoefficients_spec (j : ℕ) (y : Arc p n) (τ φ : 𝔾 p) (h : y τ ≠ 1 → ∃ c : Fin (n + 1) → PowerSeries (ZMod p),
    (∀ i, c i ∈ Ideal.span {PowerSeries.X ^ j}) ∧ y τ = 1 + ∑ i, c i • (y φ - 1) ^ i.1) :
    (∀ i, arcChartCoeff j y τ φ i ∈ Ideal.span {PowerSeries.X ^ j}) ∧ y τ = 1 + ∑ i, arcChartCoeff j y τ φ i • (y φ - 1) ^ i.1 ∧
      (y τ = 1 → arcChartCoeff j y τ φ = 0) := by
  by_cases hτ : y τ = 1
  · have : arcChartCoeff j y τ φ = 0 := by rw [arcChartCoeff, dif_neg (fun h => h.1 hτ)]
    rw [this]
    exact ⟨fun i => Ideal.zero_mem _, by simp [hτ], fun _ => rfl⟩
  · obtain ⟨c, hc⟩ := h hτ
    have hh : y τ ≠ 1 ∧ ∃ c : Fin (n + 1) → PowerSeries (ZMod p), (∀ i, c i ∈ Ideal.span {PowerSeries.X ^ j}) ∧
        y τ = 1 + ∑ i, c i • (y φ - 1) ^ i.1 := ⟨hτ, c, hc⟩
    rw [arcChartCoeff, dif_pos hh]
    exact ⟨hh.2.choose_spec.1, hh.2.choose_spec.2, fun h' => absurd h' hτ⟩

end ArtinAllFieldsProofs.NewtonMatrixCongruence
