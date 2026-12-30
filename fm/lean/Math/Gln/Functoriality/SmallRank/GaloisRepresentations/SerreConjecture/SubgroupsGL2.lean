import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open Matrix
open TotallyRealModularity.Kb
noncomputable section
namespace TotallyRealModularity.H.x
variable {k : Type} [Field k] {l p : ℕ} [Fact l.Prime] [CharP k l]

lemma p_ne (c : l.Coprime p) : (p : k) ≠ 0 := fun e =>
  (Fact.out : l.Prime).coprime_iff_not_dvd.1 c ((CharP.cast_eq_zero_iff k l p).1 e)
lemma n_ne (hl : 5 ≤ l) {n : ℕ} (a : 0 < n) (b : n < 5) : (n : k) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd a ((CharP.cast_eq_zero_iff k l n).1 e)) (by omega)

lemma pUk {j : ℕ} (c : l.Coprime p) {x : k} (h : Up 1 1 x ^ p ^ j = 1) : x = 0 := by
  rw [U_pow] at h
  have := congrArg (fun u => u.val 0 1) h
  have p0 := p_ne (k := k) c
  simpa [p0] using this

lemma upperTriangular_pow (a : kˣ) (y : k) (n : ℕ) : Up a a (a * y) ^ n = Up (a ^ n) (a ^ n) (n * (a ^ n : kˣ) * y) := by
  induction n with
  | zero => simp [Up_one]
  | succ n ih =>
    rw [pow_succ, ih, Up_mul, pow_succ a n]; congr 1
    push_cast; ring

def IsScalarMatrixGLTwo (q : GL (Fin 2) k) : Prop := q.val 0 1 = 0 ∧ q.val 1 0 = 0 ∧ q.val 0 0 = q.val 1 1

lemma IsScalarMatrixGLTwo.comm {q : GL (Fin 2) k} (h : IsScalarMatrixGLTwo q) (x : GL (Fin 2) k) : q * x = x * q := by
  obtain ⟨a, b, c⟩ := h
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, mul_comm]
lemma IsScalarMatrixGLTwo.cj {t : GL (Fin 2) k} (h : IsScalarMatrixGLTwo t) (c : GL (Fin 2) k) : c * t * c⁻¹ = t := by
  rw [← h.comm c]; simp

lemma det_val_ne_zero₃ (g : GL (Fin 2) k) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma comm_conj (t2 : (2 : k) ≠ 0) {q : GL (Fin 2) k} {c : k} (c0 : c ≠ 0)
    (h : q * (Up 1 1 c * q * (Up 1 1 c)⁻¹) = (Up 1 1 c * q * (Up 1 1 c)⁻¹) * q) :
    q.val 1 0 = 0 ∧ q.val 0 0 = q.val 1 1 := by
  set r := Up 1 1 c * q * (Up 1 1 c)⁻¹ with hr
  have e : r * Up 1 1 c = Up 1 1 c * q := by simp [hr]
  have E := fun i j => congrArg (fun u : GL (Fin 2) k => u.val i j) e
  have H := fun i j => congrArg (fun u : GL (Fin 2) k => u.val i j) h
  have e00 := E 0 0
  have e01 := E 0 1
  have e10 := E 1 0
  have e11 := E 1 1
  have h10 := H 1 0
  have h01 := H 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11 h10 h01
  have a : r.val 0 0 = q.val 0 0 + c * q.val 1 0 := e00
  have d : r.val 1 1 = q.val 1 1 - c * q.val 1 0 := by rw [e10] at e11; linear_combination e11
  have y : q.val 1 0 = 0 := by
    have : 2 * c * q.val 1 0 ^ 2 = 0 := by
      rw [e10, a, d] at h10
      linear_combination h10
    simpa [t2, c0] using this
  refine ⟨y, ?_⟩
  have b : r.val 0 1 = q.val 0 1 + c * q.val 1 1 - q.val 0 0 * c := by rw [a, y] at e01; linear_combination e01
  have : c * (q.val 0 0 - q.val 1 1) ^ 2 = 0 := by
    rw [a, b, d, y] at h01
    linear_combination -h01
  have := (mul_eq_zero.1 this).resolve_left c0
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)

lemma tri_sc {j : ℕ} (c : l.Coprime p) {q : GL (Fin 2) k} (h : q ^ p ^ j = 1) (a : q.val 1 0 = 0)
    (b : q.val 0 0 = q.val 1 1) : IsScalarMatrixGLTwo q := by
  have d := det_val_ne_zero₃ q
  rw [Matrix.det_fin_two, a, mul_zero, sub_zero, b] at d
  have n : q.val 1 1 ≠ 0 := left_ne_zero_of_mul d
  have e : q = Up (Units.mk0 _ n) (Units.mk0 _ n) (Units.mk0 _ n * ((q.val 1 1)⁻¹ * q.val 0 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, n]
  rw [e, upperTriangular_pow] at h
  have := congrArg (fun u => u.val 0 1) h
  simp [p_ne (k := k) c, n] at this
  exact ⟨by first | exact this | exact this.symm, a, b⟩

lemma comm2 {x m : Matrix (Fin 2) (Fin 2) k} (h : x * m = m * x) (hx : ¬ (x 0 1 = 0 ∧ x 1 0 = 0 ∧ x 0 0 = x 1 1)) :
    ∃ α β : k, m = α • 1 + β • x := by
  have H := fun i j => congrFun (congrFun h i) j
  have h00 := H 0 0
  have h01 := H 0 1
  have h10 := H 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  have fin : ∀ α β : k, m 0 0 = α + β * x 0 0 → m 0 1 = β * x 0 1 → m 1 0 = β * x 1 0 → m 1 1 = α + β * x 1 1 →
      m = α • 1 + β • x := fun α β a b c d => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
  by_cases a : x 0 1 = 0
  · by_cases b : x 1 0 = 0
    · have c : x 0 0 - x 1 1 ≠ 0 := fun e => hx ⟨a, b, sub_eq_zero.1 e⟩
      obtain ⟨β, e⟩ : ∃ β, m 0 0 - m 1 1 = β * (x 0 0 - x 1 1) := ⟨(m 0 0 - m 1 1) / (x 0 0 - x 1 1), by field_simp⟩
      refine ⟨_, β, fin (m 0 0 - β * x 0 0) β (by ring) ?_ ?_ (by linear_combination -e)⟩
      · rw [a, mul_zero]
        exact (mul_eq_zero.1 (show (x 0 0 - x 1 1) * m 0 1 = 0 by linear_combination h01 - (m 1 1 - m 0 0) * a)).resolve_left c
      · rw [b, mul_zero]
        exact (mul_eq_zero.1 (show (x 0 0 - x 1 1) * m 1 0 = 0 by linear_combination -h10 + (m 0 0 - m 1 1) * b)).resolve_left c
    · obtain ⟨β, e⟩ : ∃ β, m 1 0 = β * x 1 0 := ⟨m 1 0 / x 1 0, by field_simp⟩
      refine ⟨_, β, fin (m 0 0 - β * x 0 0) β (by ring) ?_ e (mul_left_cancel₀ b ?_)⟩
      · rw [a, mul_zero]
        exact (mul_eq_zero.1 (show x 1 0 * m 0 1 = 0 by linear_combination -h00 + m 1 0 * a)).resolve_left b
      · linear_combination -h10 - (x 0 0 - x 1 1) * e
  · obtain ⟨β, e⟩ : ∃ β, m 0 1 = β * x 0 1 := ⟨m 0 1 / x 0 1, by field_simp⟩
    refine ⟨_, β, fin (m 0 0 - β * x 0 0) β (by ring) e (mul_left_cancel₀ a ?_) (mul_left_cancel₀ a ?_)⟩
    · linear_combination h00 + x 1 0 * e
    · linear_combination h01 - (x 0 0 - x 1 1) * e

lemma no_four (t2 : (2 : k) ≠ 0) {A B C D : Matrix (Fin 2) (Fin 2) k} (hAB : A * B = -(B * A)) (hAC : A * C = -(C * A))
    (hAD : A * D = -(D * A)) (hBC : B * C = -(C * B)) (hBD : B * D = -(D * B)) (hCD : C * D = -(D * C))
    (dA : A.det ≠ 0) (dB : B.det ≠ 0) (dC : C.det ≠ 0) (dD : D.det ≠ 0) : False := by
  have m1 : A * (C * D) = (C * D) * A := by
    rw [← mul_assoc, hAC, neg_mul, mul_assoc, hAD, mul_neg, neg_neg, mul_assoc]
  have m2 : B * (C * D) = (C * D) * B := by
    rw [← mul_assoc, hBC, neg_mul, mul_assoc, hBD, mul_neg, neg_neg, mul_assoc]
  have nsc : ¬ (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1) := by
    rintro ⟨a, b, c⟩
    have e : A = A 1 1 • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c]
    have : (2 * A 1 1) • B = 0 := by
      rw [e] at hAB
      simp at hAB
      rw [mul_smul, two_smul]
      simpa using eq_neg_iff_add_eq_zero.1 hAB
    have z : A 1 1 ≠ 0 := fun z => dA (by rw [e, z]; simp)
    have := congrArg Matrix.det this
    simp [Matrix.det_smul, t2, z, dB] at this
  obtain ⟨α, β, e⟩ := comm2 m1 nsc
  have b0 : β = 0 := by
    rw [e] at m2
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at m2
    have e0 : β • (B * A) = β • (A * B) := add_left_cancel m2
    rw [hAB, smul_neg] at e0
    have e1 : (2 * β) • (B * A) = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [e0]
      simp
    have := congrArg Matrix.det e1
    simp [Matrix.det_smul, Matrix.det_mul, t2, dA, dB] at this
    exact this
  rw [b0, zero_smul, add_zero] at e
  have a0 : α = 0 := by
    have e2 : C * (D * C) = α • C := by rw [← mul_assoc, e]; simp
    have e3 : (2 * α) • C = 0 := by
      rw [mul_smul, two_smul]
      have e4 : D * C = -(α • 1) := by rw [← e, hCD, neg_neg]
      rw [e4] at e2
      simp only [mul_neg, Matrix.mul_smul, mul_one] at e2
      nth_rw 1 [← e2]
      simp
    by_contra z
    have := congrArg Matrix.det e3
    simp [Matrix.det_smul, t2, z, dC] at this
  rw [a0, zero_smul] at e
  have := congrArg Matrix.det e
  simp [Matrix.det_mul, dC, dD] at this
end TotallyRealModularity.H.x
end
end
section
open Matrix
open TotallyRealModularity.Kb
noncomputable section
namespace TotallyRealModularity.H.x
variable {k : Type} [Field k] {l p : ℕ} [Fact l.Prime] [CharP k l]

lemma two_ne (hl : 5 ≤ l) : (2 : k) ≠ 0 := by exact_mod_cast n_ne (k := k) hl (n := 2) (by omega) (by omega)

omit [Fact l.Prime] [CharP k l] in
lemma scalar_eq_one_or_neg_one_of_det_eq_one {t : GL (Fin 2) k} (h : IsScalarMatrixGLTwo t) (d : t.val.det = 1) : t = 1 ∨ t.val = -1 := by
  obtain ⟨a, b, c⟩ := h
  rw [Matrix.det_fin_two, a, b, c] at d
  have : (t.val 1 1 - 1) * (t.val 1 1 + 1) = 0 := by linear_combination d
  rcases mul_eq_zero.1 this with e | e
  · left
    have e : t.val 1 1 = 1 := sub_eq_zero.1 e
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, e]
  · right
    have e : t.val 1 1 = -1 := by linear_combination e
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, e]

omit [Fact l.Prime] [CharP k l] in
lemma det_cm (a b : GL (Fin 2) k) : (a * b * a⁻¹ * b⁻¹).val.det = 1 := by
  have : Matrix.GeneralLinearGroup.det (a * b * a⁻¹ * b⁻¹) = 1 := by
    rw [← commutatorElement_def, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  exact congrArg Units.val this

omit [Fact l.Prime] [CharP k l] in
lemma anticommute_conj (c q X : GL (Fin 2) k) (h : q.val * X.val = -(X.val * q.val)) :
    (c * q * c⁻¹).val * (c * X * c⁻¹).val = -((c * X * c⁻¹).val * (c * q * c⁻¹).val) := by
  have e1 : (c * q * c⁻¹) * (c * X * c⁻¹) = c * (q * X) * c⁻¹ := by group
  have e2 : (c * X * c⁻¹) * (c * q * c⁻¹) = c * (X * q) * c⁻¹ := by group
  rw [← Units.val_mul, ← Units.val_mul, e1, e2]
  simp only [Units.val_mul]
  rw [h]
  simp [mul_neg, neg_mul]

theorem scal (hl : 5 ≤ l) (hp : p.Prime) (c : l.Coprime p) (Q : Subgroup (GL (Fin 2) k)) [Finite Q]
    (pg : ∀ q ∈ Q, ∃ j, q ^ p ^ j = 1) {b : k} (b0 : b ≠ 0)
    (nr : ∀ q ∈ Q, Up 1 1 b * q * (Up 1 1 b)⁻¹ ∈ Q) : ∀ q ∈ Q, IsScalarMatrixGLTwo q := by
  have t2 := two_ne (k := k) hl
  have nrp : ∀ (i : ℕ), ∀ q ∈ Q, Up 1 1 b ^ i * q * (Up 1 1 b ^ i)⁻¹ ∈ Q := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro q hq
      have := nr _ (ih q hq)
      rwa [show Up 1 1 b * (Up 1 1 b ^ i * q * (Up 1 1 b ^ i)⁻¹) * (Up 1 1 b)⁻¹ =
        Up 1 1 b ^ (i + 1) * q * (Up 1 1 b ^ (i + 1))⁻¹ by rw [pow_succ']; group] at this
  have A : ∀ d : ℕ, (d : k) ≠ 0 → ∀ q ∈ Q, q * (Up 1 1 b ^ d * q * (Up 1 1 b ^ d)⁻¹) =
      (Up 1 1 b ^ d * q * (Up 1 1 b ^ d)⁻¹) * q → IsScalarMatrixGLTwo q := fun d d0 q hq h => by
    rw [U_pow] at h
    obtain ⟨a, e⟩ := comm_conj t2 (mul_ne_zero d0 b0) h
    obtain ⟨j, hj⟩ := pg q hq
    exact tri_sc c hj a e
  have Z : ∀ q ∈ Q, (∀ y ∈ Q, q * y = y * q) → IsScalarMatrixGLTwo q := fun q hq h =>
    A 1 (by simp) q hq (h _ (nrp 1 q hq))
  by_contra hn
  push Not at hn
  obtain ⟨q₀, hq₀, n₀⟩ := hn
  have : Fact p.Prime := ⟨hp⟩
  have pgQ : IsPGroup p Q := fun q => (pg q q.2).imp fun j h => Subtype.ext (by simpa using h)
  have cen : ∀ q : Q, q ∈ Subgroup.center Q → IsScalarMatrixGLTwo q.1 := fun q h => Z _ q.2 fun y hy =>
    congrArg Subtype.val ((Subgroup.mem_center_iff.1 h ⟨y, hy⟩).symm)
  have ntr : Nontrivial (Q ⧸ Subgroup.center Q) := by
    exact ⟨(⟨q₀, hq₀⟩ : Q), 1, fun e => n₀ (cen ⟨q₀, hq₀⟩ ((QuotientGroup.eq_one_iff _).1 e))⟩
  have := (pgQ.to_quotient (Subgroup.center Q)).center_nontrivial
  obtain ⟨⟨x, hx⟩, x1⟩ := exists_ne (1 : Subgroup.center (Q ⧸ Subgroup.center Q))
  obtain ⟨q', rfl⟩ := QuotientGroup.mk_surjective x
  have Pq : ∀ y ∈ Q, IsScalarMatrixGLTwo (q'.1 * y * q'.1⁻¹ * y⁻¹) := fun y hy => by
    have e' : ((⟨y, hy⟩ : Q) : Q ⧸ Subgroup.center Q) * (q' : Q ⧸ Subgroup.center Q) = (q' : Q ⧸ Subgroup.center Q) * (⟨y, hy⟩ : Q) :=
      Subgroup.mem_center_iff.1 hx _
    have := (QuotientGroup.eq_one_iff (N := Subgroup.center Q) (q' * ⟨y, hy⟩ * q'⁻¹ * (⟨y, hy⟩ : Q)⁻¹)).1 (by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [← e']; group)
    exact cen _ this
  have nq : ¬ IsScalarMatrixGLTwo q'.1 := fun s => x1 (Subtype.ext ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun y =>
    Subtype.ext (s.comm y.1).symm)))
  have D : ∀ d : ℕ, (d : k) ≠ 0 → ∀ X : GL (Fin 2) k, X = Up 1 1 b ^ d * q'.1 * (Up 1 1 b ^ d)⁻¹ →
      q'.1.val * X.val = -(X.val * q'.1.val) := fun d d0 X hX => by
    have mX : X ∈ Q := hX ▸ nrp d _ q'.2
    have e : q'.1 * X = (q'.1 * X * q'.1⁻¹ * X⁻¹) * (X * q'.1) := by group
    rcases scalar_eq_one_or_neg_one_of_det_eq_one (Pq X mX) (det_cm _ _) with t | t
    · rw [t, one_mul] at e
      exact absurd (A d d0 _ q'.2 (hX ▸ e)) nq
    · rw [← Units.val_mul, e, Units.val_mul, t, ← Units.val_mul]
      simp
  have W : ∀ i d : ℕ, (d : k) ≠ 0 → (Up 1 1 b ^ i * q'.1 * (Up 1 1 b ^ i)⁻¹).val * (Up 1 1 b ^ (i + d) * q'.1 * (Up 1 1 b ^ (i + d))⁻¹).val =
      -((Up 1 1 b ^ (i + d) * q'.1 * (Up 1 1 b ^ (i + d))⁻¹).val * (Up 1 1 b ^ i * q'.1 * (Up 1 1 b ^ i)⁻¹).val) := fun i d d0 => by
    have e : Up 1 1 b ^ (i + d) * q'.1 * (Up 1 1 b ^ (i + d))⁻¹ =
        Up 1 1 b ^ i * (Up 1 1 b ^ d * q'.1 * (Up 1 1 b ^ d)⁻¹) * (Up 1 1 b ^ i)⁻¹ := by rw [pow_add]; group
    rw [e]
    exact anticommute_conj _ _ _ (D d d0 _ rfl)
  have n1 : ((1 : ℕ) : k) ≠ 0 := n_ne hl (by omega) (by omega)
  have n2 : ((2 : ℕ) : k) ≠ 0 := n_ne hl (by omega) (by omega)
  have n3 : ((3 : ℕ) : k) ≠ 0 := n_ne hl (by omega) (by omega)
  exact no_four t2 (W 0 1 n1) (W 0 2 n2) (W 0 3 n3) (W 1 1 n1) (W 1 2 n2) (W 2 1 n1) (det_val_ne_zero₃ _) (det_val_ne_zero₃ _) (det_val_ne_zero₃ _) (det_val_ne_zero₃ _)

theorem upperTriangular_diag_eq_of_unipotent_mem (hl : 5 ≤ l) (hp : p.Prime) (c : l.Coprime p) (H Q : Subgroup (GL (Fin 2) k)) [Finite Q]
    (nrm : ∀ h ∈ H, ∀ q ∈ Q, h * q * h⁻¹ ∈ Q) (pg : ∀ q ∈ Q, ∃ j, q ^ p ^ j = 1)
    (com : ∀ g ∈ H, ∀ h ∈ H, g * h * g⁻¹ * h⁻¹ ∈ Q) {b : k} (b0 : b ≠ 0) (hb : Up 1 1 b ∈ H) :
    ∀ h ∈ H, h.val 1 0 = 0 ∧ h.val 0 0 = h.val 1 1 := by
  have S := scal hl hp c Q pg b0 (nrm _ hb)
  have t2 := two_ne (k := k) hl
  intro h hh
  have e : h * Up 1 1 b = (h * Up 1 1 b * h⁻¹ * (Up 1 1 b)⁻¹) * (Up 1 1 b * h) := by group
  rcases scalar_eq_one_or_neg_one_of_det_eq_one (S _ (com h hh _ hb)) (det_cm _ _) with t | t
  · rw [t, one_mul] at e
    have E := fun i j => congrArg (fun u : GL (Fin 2) k => u.val i j) e
    have e0 := E 0 0
    have e1 := E 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
    have z : h.val 1 0 = 0 := by simpa [b0] using e0
    refine ⟨z, mul_left_cancel₀ b0 ?_⟩
    linear_combination e1
  · exfalso
    have e' : (h * Up 1 1 b).val = -(Up 1 1 b * h).val := by
      rw [e, Units.val_mul, t]; simp
    have E : ∀ i j, (h * Up 1 1 b).val i j = -((Up 1 1 b * h).val i j) := fun i j => by rw [e']; rfl
    have e0 := E 1 0
    have e1 := E 0 0
    have e2 := E 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1 e2
    have z : h.val 1 0 = 0 := by
      have : 2 * h.val 1 0 = 0 := by linear_combination e0
      simpa [t2] using this
    have z1 : h.val 0 0 = 0 := by
      have : 2 * h.val 0 0 = 0 := by rw [z] at e1; linear_combination e1
      simpa [t2] using this
    exact det_val_ne_zero₃ h (by rw [Matrix.det_fin_two, z, z1]; ring)

lemma upperTriangular_of_conj_unipotent {h : GL (Fin 2) k} {b : k} (b0 : b ≠ 0) (z : (h * Up 1 1 b * h⁻¹).val 1 0 = 0) :
    h.val 1 0 = 0 := by
  have e := congrArg (fun u => u.val 1 1) (inv_mul_cancel_right (h * Up 1 1 b) h)
  have e' := congrArg (fun u => u.val 1 0) (inv_mul_cancel_right (h * Up 1 1 b) h)
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, z] at e e'
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e e'
  by_contra c
  rw [mul_left_eq_self₀, or_iff_left c] at e'
  simp [e', c, b0] at e

lemma exists_conj_unipotent_of_pow_eq_one {u : GL (Fin 2) k} (h : u ^ l = 1) (h1 : u ≠ 1) :
    ∃ (X : GL (Fin 2) k) (b : k), b ≠ 0 ∧ X * u * X⁻¹ = Up 1 1 b := by
  have nil : IsNilpotent (u.val - 1) := ⟨l, by
    rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← Units.val_pow_eq_pow_val, h]; simp⟩
  have tr := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have dt : (u.val - 1).det = 0 := by
    obtain ⟨k, hk⟩ := nil
    have := congrArg Matrix.det hk
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact eq_zero_of_pow_eq_zero this
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply] at tr dt
  simp at tr dt
  by_cases c : u.val 1 0 = 0
  · have a : u.val 0 0 = 1 := by
      have : (u.val 0 0 - 1) ^ 2 = 0 := by rw [c] at dt; linear_combination (u.val 0 0 - 1) * tr - dt
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
    have d : u.val 1 1 = 1 := by rw [a] at tr; linear_combination tr
    have e : u = Up 1 1 (u.val 0 1) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a, c, d]
    exact ⟨1, u.val 0 1, fun z => h1 (by rw [e, z, Up_one]), by simpa using e⟩
  · let Y := Matrix.GeneralLinearGroup.mkOfDetNeZero !![u.val 0 0 - 1, 1; u.val 1 0, 0] (by simpa using c)
    refine ⟨Y⁻¹, 1, one_ne_zero, ?_⟩
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (u.val 0 0 - 1) * tr - dt
    · linear_combination (u.val 1 0) * tr
end TotallyRealModularity.H.x
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.r (zk natCast_val_eq_zmodEmbedding)
noncomputable section
namespace TotallyRealModularity.H.x
variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb}

lemma fin_img {Q : Type} [Group Q] {H : Subgroup G} {s : G → Q} (hs : IsOpenKernelHom H s) : (s '' H).Finite := by
  classical
  obtain ⟨h, N, fN, hN⟩ := hs
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  let c : G ⧸ Gal N → Q := fun x => if e : ∃ g ∈ H, (g : G ⧸ Gal N) = x then s e.choose else 1
  refine (Set.finite_range c).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨(g : G ⧸ Gal N), ?_⟩
  have e : ∃ g' ∈ H, (g' : G ⧸ Gal N) = (g : G ⧸ Gal N) := ⟨g, hg, rfl⟩
  simp only [c, dif_pos e]
  obtain ⟨a, b⟩ := e.choose_spec
  have m := QuotientGroup.eq.1 b
  have m1 : e.choose⁻¹ * g ∈ H := mul_mem (inv_mem a) hg
  have := hN _ ⟨m1, m⟩
  have e2 := h _ a _ m1
  rw [this, mul_one, mul_inv_cancel_left] at e2
  exact e2.symm

lemma exists_normal_wildInertia (K : TameTaylorWilesSystems.Away l F P) (N : Fld) (fN : FiniteDimensional ℚ N) : ∃ (p : ℕ) (W : Subgroup G), p.Prime ∧ l.Coprime p ∧
    W ≤ Ine P ⊓ Gal F ∧ (∀ a ∈ Ine P ⊓ Gal F, ∀ w ∈ W, a * w * a⁻¹ ∈ W) ∧ (∀ w ∈ W, ∃ b : ℕ, w ^ p ^ b ∈ Gal N) ∧
    ∀ a ∈ Ine P ⊓ Gal F, ∀ b ∈ Ine P ⊓ Gal F, a * b * a⁻¹ * b⁻¹ ∈ W := by
  have hP := K.2.1
  have := K.2.1
  obtain ⟨p, hp, h⟩ := exists_prime_under P
  obtain ⟨e, he, Hw⟩ := LocalLiftingRing.B.wild hP hp h N
  have e0 := cop_pos hp he
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) e0
  have z0 := root_ne hp e0 hz
  have e2 : ∀ g ∈ Ine P, ∀ φ : G, g (φ z) = g z / z * φ z := fun g hg φ => by
    have e1 : φ z = φ z / z * z := by field_simp
    rw [e1, map_mul, inertia_fixes_rootOfUnity₃ hP hp h he (ratio_pow hp hz) hg]; field_simp
  have inv : ∀ w : G, w z = z → w⁻¹ z = z := fun w hw => by
    conv_lhs => rw [← hw]
    exact w.symm_apply_apply z
  have ai : ∀ a : G, a (a⁻¹ z) = z := fun a => a.apply_symm_apply z
  let W : Subgroup G :=
    { carrier := {w | w ∈ Ine P ⊓ Gal F ∧ w z = z}
      mul_mem' := fun {a b} x y => ⟨mul_mem x.1 y.1, by rw [AlgEquiv.mul_apply, y.2, x.2]⟩
      one_mem' := ⟨one_mem _, rfl⟩
      inv_mem' := fun {a} x => ⟨inv_mem x.1, inv a x.2⟩ }
  refine ⟨p, W, hp, cop_l K.2.2 hp h, fun w x => x.1, fun a ha w hw => ⟨cI (ile ha) hw.1, ?_⟩,
    fun w hw => Hw z hz w hw.1.1 hw.2, fun a ha b hb => ⟨?_, ?_⟩⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2 w hw.1.1, hw.2, div_self z0, one_mul, ai]
  · exact mul_mem (cI (ile ha) hb) (inv_mem hb)
  · have i1 : a⁻¹ ∈ Ine P := inv_mem ha.1
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2 _ i1, map_mul,
      inertia_fixes_rootOfUnity₃ hP hp h he (ratio_pow hp hz) hb.1, ai b, div_mul_cancel₀ _ z0, ai]

variable {s : Rep 2 (kl l)}

lemma triangular_cyclotomic_of_unipotent_inertia (hl : 5 ≤ l) (K : TameTaylorWilesSystems.Away l F P) (hs : IsOpenKernelHom (loc F P) s) {τ : G} (hτ : τ ∈ Ine P ⊓ Gal F) {b : kl l}
    (b0 : b ≠ 0) (hb : s τ = Up 1 1 b) : ∀ g ∈ loc F P,
      (s g).val 1 0 = 0 ∧ ek l g * (s g).val 1 1 = (s g).val 0 0 := by
  have := K.2.1
  have := K.1
  classical
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨h, N, fN, hN⟩ := id hs
  have rel : ∀ g ∈ loc F P, ∀ a : ℕ, (∀ x : Zb, g • x - x ^ a ∈ P) → ∀ σ ∈ Ine P ⊓ Gal F,
      ∃ j, (s g * s σ * (s g)⁻¹ * (s σ ^ a)⁻¹) ^ p ^ j = 1 := fun g hg a ha σ hσ => by
    obtain ⟨j, hj⟩ := (tm p P N hp K.2.1 hpP fN).1 g a hg.1 ha σ hσ.1
    have m0 := ile hσ
    have m1 := mul_mem (mul_mem hg m0) (inv_mem hg)
    have m2 := inv_mem (pow_mem m0 a)
    have := hN _ ⟨pow_mem (mul_mem m1 m2) _, hj⟩
    rw [h.pow (mul_mem m1 m2), h _ m1 _ m2, AutomorphyLiftingStatement.IsHom.inv h (pow_mem m0 a), h.pow m0,
      h _ (mul_mem hg m0) _ (inv_mem hg), h _ hg _ m0, AutomorphyLiftingStatement.IsHom.inv h hg] at this
    exact ⟨j, this⟩
  let H : Subgroup (GL (Fin 2) (kl l)) :=
    { carrier := s '' (Ine P ⊓ Gal F : Subgroup G)
      mul_mem' := by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, mul_mem x y, h _ (ile x) _ (ile y)⟩
      one_mem' := ⟨1, one_mem _, AutomorphyLiftingStatement.IsHom.one h⟩
      inv_mem' := by rintro _ ⟨a, x, rfl⟩; exact ⟨_, inv_mem x, AutomorphyLiftingStatement.IsHom.inv h (ile x)⟩ }
  obtain ⟨p', W, hp', c', WI, Wn, Wp, Wc⟩ := exists_normal_wildInertia K N fN
  let Q : Subgroup (GL (Fin 2) (kl l)) :=
    { carrier := s '' (W : Subgroup G)
      mul_mem' := by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, mul_mem x y, h _ (ile (WI x)) _ (ile (WI y))⟩
      one_mem' := ⟨1, one_mem _, AutomorphyLiftingStatement.IsHom.one h⟩
      inv_mem' := by rintro _ ⟨a, x, rfl⟩; exact ⟨_, inv_mem x, AutomorphyLiftingStatement.IsHom.inv h (ile (WI x))⟩ }
  have fQ : Finite Q := ((fin_img hs).subset (Set.image_mono fun g x => ile (WI x))).to_subtype
  have hc : ∀ x ∈ loc F P, ∀ y ∈ loc F P, s x * s y * (s x)⁻¹ * (s y)⁻¹ = s (x * y * x⁻¹ * y⁻¹) := fun x hx y hy => by
    rw [h _ (mul_mem (mul_mem hx hy) (inv_mem hx)) _ (inv_mem hy), h _ (mul_mem hx hy) _ (inv_mem hx), h _ hx _ hy,
      AutomorphyLiftingStatement.IsHom.inv h hx, AutomorphyLiftingStatement.IsHom.inv h hy]
  have G1 := upperTriangular_diag_eq_of_unipotent_mem hl hp' c' H Q (by
      rintro _ ⟨a, x, rfl⟩ _ ⟨w, y, rfl⟩
      refine ⟨_, Wn a x w y, ?_⟩
      have m := ile (WI y)
      rw [h _ (mul_mem (ile x) m) _ (inv_mem (ile x)), h _ (ile x) _ m, AutomorphyLiftingStatement.IsHom.inv h (ile x)])
    (by rintro _ ⟨w, y, rfl⟩
        obtain ⟨j, hj⟩ := Wp w y
        have m := ile (WI y)
        exact ⟨j, by rw [← h.pow m]; exact hN _ ⟨pow_mem m _, hj⟩⟩)
    (by rintro _ ⟨a, x, rfl⟩ _ ⟨b, y, rfl⟩
        exact ⟨_, Wc a x b y, (hc a (ile x) b (ile y)).symm⟩) b0 ⟨τ, hτ, hb⟩
  have c := cop_l K.2.2 hp hpP
  have tri : ∀ g ∈ loc F P, (s g).val 1 0 = 0 := fun g hg => by
    have := (G1 _ ⟨_, cI hg hτ, rfl⟩).1
    rw [h _ (mul_mem hg (ile hτ)) _ (inv_mem hg), h _ hg _ (ile hτ), AutomorphyLiftingStatement.IsHom.inv h hg, hb] at this
    exact upperTriangular_of_conj_unipotent b0 this
  have dd : ∀ g ∈ loc F P, (s g).val 0 0 * (s g).val 1 1 ≠ 0 := fun g hg => by
    have := det_val_ne_zero₃ (s g)
    rwa [Matrix.det_fin_two, tri g hg, mul_zero, sub_zero] at this
  have n0 : ∀ g ∈ loc F P, (s g).val 0 0 ≠ 0 := fun g hg => left_ne_zero_of_mul (dd g hg)
  have n1 : ∀ g ∈ loc F P, (s g).val 1 1 ≠ 0 := fun g hg => right_ne_zero_of_mul (dd g hg)
  have m0 : IsHom (loc F P) fun g => (s g).val 0 0 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri y hy]
  have m1 : IsHom (loc F P) fun g => (s g).val 1 1 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri x hx]
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have f1 := B.frob_loc K.1 K.2.1 hφ
  let f : G → (kl l)ˣ := fun g => if z : g ∈ loc F P then Units.mk0 _ (n0 g z) else 1
  let f' : G → (kl l)ˣ := fun g => if z : g ∈ loc F P then Units.map (zk l).toMonoidHom (modCyclotomicCharacter l g) * Units.mk0 _ (n1 g z) else 1
  have fc := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have e := det_eq K.1 K.2.1 hφ (f := f) (f' := f')
    (fun x hx y hy => Units.ext (by simp [f, hx, hy, mul_mem hx hy, m0 x hx y hy]))
    (fun x hx y hy => Units.ext (by
      simp [f', hx, hy, mul_mem hx hy, m1 x hx y hy]; ring))
    ⟨N, fN, fun g a b => Units.ext (by simp [f, a, hN g ⟨a, b⟩])⟩
    ⟨N ⊔ cyc l, fd_sup fN fc, fun g a b => Units.ext (by
      have b' := mem_Gal_sup.1 b
      have := TotallyRealModularity.SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc (l := l) b'.2
      simp only [f', a, dif_pos]
      simp [hN g ⟨a, b'.1⟩, ← TotallyRealModularity.SLTwoPerfect.eb_eq_modCyclotomicCharacter, this])⟩ (Units.ext ?_)
    (fun σ a => Units.ext (by
      have a' := ile a
      simp only [f, f', a', dif_pos]
      simp [← TotallyRealModularity.SLTwoPerfect.eb_eq_modCyclotomicCharacter, eb_eq_one_of_Away_of_mem_Ine K a, (G1 _ ⟨σ, a, rfl⟩).2]))
  · intro g hg
    have := congrArg Units.val (e g hg)
    simp only [f, f', hg, dif_pos] at this
    refine ⟨tri g hg, ?_⟩
    rw [ek, natCast_val_eq_zmodEmbedding]
    simpa [← TotallyRealModularity.SLTwoPerfect.eb_eq_modCyclotomicCharacter] using this.symm
  · obtain ⟨j, hj⟩ := rel φ f1 _ hφ.2 τ hτ
    have a1 := n1 φ f1
    rw [hb, upperTriangular_conj_scalarUnipotent (tri φ f1) (y := (s φ).val 0 0 * b * ((s φ).val 1 1)⁻¹) (by field_simp), U_pow, U_div] at hj
    have e1 := pUk c hj
    have e3 : eb l φ = (GaloisComparison.qq F P : ZMod l) := by rw [eb_eq_toZMod_epsH, WeilDeligneTheory.padicCyclotomicCharacter_frobenius₂ K.2.2 hφ]; simp
    simp only [f, f', f1, dif_pos]
    simp only [Units.val_mk0, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, ← TotallyRealModularity.SLTwoPerfect.eb_eq_modCyclotomicCharacter, e3, map_natCast, GaloisComparison.qq]
    field_simp at e1
    exact mul_left_cancel₀ b0 (by linear_combination e1)

def StK (F : Fld) (P : Ideal Zb) (s : Rep 2 (kl l)) : Prop := ∃ X : GL (Fin 2) (kl l),
  (∀ g ∈ loc F P, (X * s g * X⁻¹).val 1 0 = 0 ∧ ek l g * (X * s g * X⁻¹).val 1 1 = (X * s g * X⁻¹).val 0 0) ∧
  ∃ g ∈ Ine P ⊓ Gal F, (X * s g * X⁻¹).val 0 0 = 1 ∧ (X * s g * X⁻¹).val 0 1 ≠ 0

theorem inertia_prime_to_l_or_steinberg (hl : 5 ≤ l) (K : TameTaylorWilesSystems.Away l F P) (hs : IsOpenKernelHom (loc F P) s) :
    (∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, s g ^ e = 1) ∨ StK F P s := by
  classical
  have fi := fin_img hs
  by_cases c : ∀ g ∈ Ine P ⊓ Gal F, ¬ l ∣ orderOf (s g)
  · refine .inl ⟨∏ x ∈ fi.toFinset with ¬ l ∣ orderOf x, orderOf x, ?_, fun g hg => ?_⟩
    · rw [(Fact.out : l.Prime).prime.dvd_finsetProd_iff]; simp
    · exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (by
        simpa using ⟨⟨g, ile hg, rfl⟩, c g hg⟩))
  push Not at c
  obtain ⟨g, hg, n, hn⟩ := c
  obtain ⟨D, D0, hD⟩ := exists_pow_eq_one_of_smooth (smooth_of_openKernel hs) hs.1 (ile hg)
  have o0 : 0 < orderOf (s g) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨D, D0, hD⟩)
  have n0 : n ≠ 0 := by rintro rfl; rw [mul_zero] at hn; omega
  obtain ⟨X, b, b0, hb⟩ := exists_conj_unipotent_of_pow_eq_one (u := s g ^ n) (by rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one])
    (pow_ne_one_of_lt_orderOf n0 (by rw [hn]; nlinarith [Nat.pos_of_ne_zero n0, (Fact.out : l.Prime).two_le]))
  rw [← hs.1.pow (ile hg)] at hb
  have e := triangular_cyclotomic_of_unipotent_inertia (s := cj X s) hl K (NebentypusAwayFromL.openKernel_conj X hs) (pow_mem hg n) b0 hb
  exact .inr ⟨X, e, _, pow_mem hg n, by
    have : X * s (g ^ n) * X⁻¹ = Up 1 1 b := hb
    rw [this]; simp, by
    have : X * s (g ^ n) * X⁻¹ = Up 1 1 b := hb
    rw [this]; simpa using b0⟩
end TotallyRealModularity.H.x
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.r (zk natCast_val_eq_zmodEmbedding)
noncomputable section
namespace TotallyRealModularity.H.x
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb} {s : Rep 2 (kl l)} {φ τ : G}

lemma ek_eq_one_of_Away_of_mem_Ine (K : TameTaylorWilesSystems.Away l F P) {g : G} (h : g ∈ Ine P ⊓ Gal F) : ek l g = 1 := by
  rw [ek, natCast_val_eq_zmodEmbedding, eb_eq_one_of_Away_of_mem_Ine K h, map_one]

lemma exists_triangular_lift (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (ov : Over E (loc F P) s)
    (e : ∀ g ∈ loc F P, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1 ∧ ek l g * (s g).val 1 1 = 1)
    (A : CompleteNoetherianLocalAlgebra E) (c b : A.R) (hc : rr A c = (s τ).val 0 1) (hb : rr A b = (s φ).val 0 1) :
    ∃ r, IsLift E (loc F P) s (maximalIdeal A.R) r ∧ KhareWintenbergerLifts.Det E (loc F P) r ∧
      (∃ a a', r φ = Up a a' b) ∧ (∃ a a', r τ = Up a a' c) ∧
      (∀ g ∈ Ine P ⊓ Gal F, ∃ x, r g = Up 1 1 x) ∧
      ((s τ).val 0 1 = 0 → ∀ g ∈ Ine P ⊓ Gal F, (s g).val 0 1 = 0) := by
  obtain ⟨t, T, t1⟩ := tch K hτ
  have f1 := B.frob_loc K.1 K.2.1 hφ
  have d2 : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 1 = 1 := fun g hg => by
    have := (e g (ile hg)).2.2
    rwa [ek_eq_one_of_Away_of_mem_Ine K hg, one_mul] at this
  let J : ℤ_[l] →+* kl l := (zk l).comp PadicInt.toZMod
  obtain ⟨m1, m2, m3⟩ := T.mq J (n := 1) (by simp) ((s τ).val 0 1) _ fun _ => rfl
  have key := eq_on_inertia_of_eq_at_generator hτ (f := fun g => Multiplicative.ofAdd ((s g).val 0 1))
    (fun x hx y hy => by
      simp only [← ofAdd_add, ov.1 x (ile hx) y (ile hy), Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_two, (e x (ile hx)).2.1, d2 y hy]
      congr 1
      ring)
    m1 (ov.2.1.imp fun N h => ⟨h.1, fun g x y => by simp [h.2 g (ile x) y]⟩) m2
    (fun g _ => ⟨1, by rw [← ofAdd_nsmul]; simp⟩) m3 (by simp [t1])
  replace key : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 0 1 = (s τ).val 0 1 * J (t g) := fun g hg =>
    Multiplicative.ofAdd.injective (key g hg)
  have hJ : ∀ z, rr A (jA A z) = J z := fun z => residue_padicIntMap A (zk l) z
  let α : Rep 2 A.R := fun g => Up 1 1 (c * jA A (t g))
  let q : A.Rˣ := Units.map (jA A).toMonoidHom (WeilDeligneTheory.padicCyclotomicCharacter₃ l φ)
  have hq : (q : A.R) = jA A (WeilDeligneTheory.padicCyclotomicCharacter₃ l φ).val := rfl
  obtain ⟨r, a1, a2, a3⟩ := ext_lift K hφ ov A (α := α) (Φ := Up 1 q⁻¹ b)
    (fun x hx y hy => by
      simp only [α, Up_mul, T.add x hx y hy, map_add]
      congr 1 <;> simp; ring)
    (continuous_iff_smooth_mod_pow.2 fun n => by
      obtain ⟨N, a, b⟩ := T.sm n
      refine ⟨N, a, fun g x y => ?_⟩
      obtain ⟨w, hw⟩ := b g x y
      exact map_Up _ (by simp) (by simp [hw, natCast_pow_quotient_eq_zero]) (by simp) (by simp))
    (fun σ x => by
      simp only [α, T.conj φ f1 σ x, map_mul, ← hq]
      refine (upperTriangular_conj_scalarUnipotent (by simp) ?_).symm
      simp only [Up_val]
      simp
      linear_combination (-(c * jA A (t σ))) * q.mul_inv)
    (fun σ x => map_Up _ (by simp [(e σ (ile x)).2.1]) (by simp [key σ x, hc, hJ])
      (by simp [(e σ (ile x)).1]) (by simp [d2 σ x]))
    (map_Up _ (by simp [(e φ f1).2.1]) (by simp [hb]) (by simp [(e φ f1).1]) (by
      have h1 := (e φ f1).2.2
      have h2 := congrArg (rr A) q.mul_inv
      have h3 : rr A (q : A.R) = ek l φ := by
        rw [hq, hJ, ek, natCast_val_eq_zmodEmbedding]; rfl
      rw [map_mul, map_one, h3] at h2
      show rr A (q⁻¹ : A.Rˣ) = _
      linear_combination (-rr A (q⁻¹ : A.Rˣ)) * h1 + (s φ).val 1 1 * h2))
  refine ⟨r, a1, det_of K hφ A a1.1 a1.2 ?_ fun g x => ?_, ⟨_, _, a2⟩, ⟨1, 1, (a3 τ hτ.1).trans ?_⟩,
    fun g x => ⟨_, a3 g x⟩, fun z g x => by simp [key g x, z]⟩
  · rw [a2, ← hq, Matrix.det_fin_two]; simp
  · rw [a3 g x, Matrix.det_fin_two]; simp [α]
  · simp only [α, t1, map_one, mul_one]

theorem exists_unipotent_inertia_component (K : TameTaylorWilesSystems.Away l F P) (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R}
    (Y : GL (Fin 2) (OE E)) (ov : Over E (loc F P) (cj (map (rs E) Y) s))
    (e : ∀ g ∈ loc F P, (cj (map (rs E) Y) s g).val 1 0 = 0 ∧ (cj (map (rs E) Y) s g).val 0 0 = 1 ∧
      ek l g * (cj (map (rs E) Y) s g).val 1 1 = 1) {g₀ : G} (m₀ : g₀ ∈ Ine P ⊓ Gal F)
    (n₀ : (cj (map (rs E) Y) s g₀).val 0 1 ≠ 0) (U : IsUniv E (loc F P) s R ρ) :
    ∃ Z : Set (PolarisedDeformation.Pt R), PolarisedDeformation.IsGeometricallyIrreducibleSet R Z ∧ (4 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R Z) ∧ KhareWintenbergerLifts.dI (loc F P) R ρ ≤ PolarisedDeformation.van R Z ∧
      ∀ y ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, ((ρ g).val.map y - 1) ^ 2 = 0 := by
  have := K.1
  have := K.2.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  obtain ⟨τ, hτ⟩ := exists_inertia_generator K
  have f1 := B.frob_loc K.1 K.2.1 hφ
  let S := mvPowerSeriesCompleteLocal fd (Fin 3)
  let x : Fin 3 → S.R := fun k => MvPowerSeries.X k
  have x0 : ∀ k, rr S (x k) = 0 := fun k => by
    rw [← RingHom.mem_ker, ker_residueMap]; exact X_max fd k
  obtain ⟨n, hn⟩ := ov.2.2 τ (ile hτ.1) 0 1
  obtain ⟨b, hb⟩ := ov.2.2 φ f1 0 1
  have hc : rr S (algebraMap _ S.R n + x 0) = (cj (map (rs E) Y) s τ).val 0 1 := by
    rw [map_add, x0, add_zero, residueMap_algebraMap₃, hn]
  obtain ⟨r, a1, a2, ⟨u, u', a3⟩, ⟨v, v', a4⟩, a5, a6⟩ := exists_triangular_lift K hφ hτ ov e S (algebraMap _ S.R n + x 0)
    (algebraMap _ S.R b + x 1) hc (by rw [map_add, x0, add_zero, residueMap_algebraMap₃, hb])
  have cu : IsUnit (algebraMap _ S.R n + x 0) := by
    by_contra c
    have h : algebraMap _ S.R n + x 0 ∈ RingHom.ker (rr S) := by rwa [ker_residueMap]
    rw [RingHom.mem_ker, hc] at h
    exact n₀ (a6 h g₀ m₀)
  have hX : map (rr S) (map (algebraMap _ S.R) Y) = map (rs E) Y := by
    ext a b; exact residueMap_algebraMap₃ S _
  let W := (map (algebraMap _ S.R) Y)⁻¹ * Lo (x 2)
  obtain ⟨f, hf, -⟩ := U.2 S (cj W r) (isLift_conj a1 W fun g => by
    simp only [W, map_mul, map_inv, hX, map_Lo _ (x0 2), cj]; group)
  have M : ∀ g ∈ loc F P, ∀ a b, f ((cj (map (algebraMap _ R.R) Y) ρ g).val a b) = (Lo (x 2) * r g * (Lo (x 2))⁻¹).val a b :=
    fun g hg a b => by
      have h1 : map (f : R.R →+* S.R) (map (algebraMap _ R.R) Y) = map (algebraMap _ S.R) Y := by
        ext a b : 2; exact f.commutes _
      have h2 := hf g hg
      have : map (f : R.R →+* S.R) (cj (map (algebraMap _ R.R) Y) ρ g) = Lo (x 2) * r g * (Lo (x 2))⁻¹ := by
        simp only [push, cj, W] at h2
        simp only [cj, map_mul, map_inv, h1, h2]; group
      exact congrArg (fun u => u.val a b) this
  refine ⟨(fun y : PolarisedDeformation.Pt S => y.comp f) '' Set.univ, PolarisedDeformation.ca1.girr_image_comp f (PolarisedDeformation.ca2.ps_irr fd _), ?_, ?_, ?_⟩
  · refine (by simp : (4 : ℕ) = Nat.card (Fin 3) + 1) ▸ card_add_one_le_krullDim fd R f (fun a ha => by_contra fun c => ?_)
      fun Q hQ le h => xx_le_iff_X_mem.2 ?_
    · obtain ⟨y, hy⟩ := PolarisedDeformation.ca2.ps_pt fd (Fin 3) (s := f a) c
      exact hy (PolarisedDeformation.ca2.mem_van.1 ha _ ⟨y, trivial, rfl⟩)
    have k : ∀ a (w y : S.R) k, IsUnit w → f a = w * x k → x k ∈ Q := fun a w _ k hw e =>
      (Q.unit_mul_mem_iff_mem hw).1 (e ▸ h a (e ▸ Ideal.mul_mem_left _ _ (X_mem_variablesIdeal₂ k)))
    obtain ⟨p, hp⟩ := a5 τ hτ.1
    have t1 := M τ (ile hτ.1)
    intro j; fin_cases j
    · exact k (_ - algebraMap _ R.R n) 1 0 0 isUnit_one (by rw [map_sub, t1, a4, (Lo_conj ..).2, f.commutes]; simp)
    · exact k (_ - algebraMap _ R.R b) 1 0 1 isUnit_one (by rw [map_sub, M φ f1, a3, (Lo_conj ..).2, f.commutes]; simp)
    · have : (v : S.R) = 1 := congrArg (fun u => u.val 0 0) (a4.symm.trans hp)
      exact k (1 - _) _ 0 2 cu (by rw [map_sub, t1, a4, (Lo_conj ..).1, this]; simp)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine PolarisedDeformation.ca2.mem_van.2 ?_
    rintro _ ⟨y, -, rfl⟩
    have h1 : f (ρ g).val.det = (r g).val.det := by
      rw [← Matrix.det_units_conj W, AlgHom.map_det]
      exact congrArg (fun u => u.val.det) (hf g hg)
    rw [AlgHom.comp_apply, map_sub, map_mul, h1, f.commutes, a2 g hg, map_one, sub_self, map_zero]
  · rintro _ ⟨y, -, rfl⟩ g hg
    obtain ⟨p, hp⟩ := a5 g hg
    have h3 := congrArg (y : S.R →+* Ql l).mapMatrix (unip_sq W p)
    rw [← hp, map_pow, map_sub, map_one, map_zero, ← cj, ← hf g (ile hg)] at h3
    exact h3
end TotallyRealModularity.H.x
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.NebentypusAwayFromL (sc sc_comm sc_map)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.v (eq_one_of_pow_eq_one_of_residue_eq_one)
noncomputable section
namespace TotallyRealModularity.H.x
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def sA (A : CompleteNoetherianLocalAlgebra E) : (OE E)ˣ →* GL (Fin 2) A.R := sc.comp (Units.map (algebraMap (OE E) A.R).toMonoidHom)
lemma sA_comm (A : CompleteNoetherianLocalAlgebra E) (u : (OE E)ˣ) (x : GL (Fin 2) A.R) : sA A u * x = x * sA A u := sc_comm _ _
lemma sA_push {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) (u : (OE E)ˣ) :
    map (f : R.R →+* A.R) (sA R u) = sA A u := by
  simp only [sA, MonoidHom.comp_apply, sc_map]
  congr 1
  exact Units.ext (f.commutes _)
lemma map_residue_scalar (A : CompleteNoetherianLocalAlgebra E) (u : (OE E)ˣ) : map (rr A) (sA A u) = sc (Units.map (rs E).toMonoidHom u) := by
  simp only [sA, MonoidHom.comp_apply, sc_map]
  congr 1
  exact Units.ext (residueMap_algebraMap₃ A _)

def tw (A : CompleteNoetherianLocalAlgebra E) (c : G → (OE E)ˣ) (r : Rep 2 A.R) : Rep 2 A.R := fun g => sA A (c g) * r g

section
variable {H : Subgroup G} {c : G → (OE E)ˣ} {ρb ρb' : Rep 2 (kl l)}

lemma tw_lift {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsLift E H ρb (maximalIdeal A.R) r) (hc : IsHom H c) (sm : Sm H c)
    (e : ∀ g ∈ H, map (rr A) (sA A (c g)) * ρb g = ρb' g) : IsLift E H ρb' (maximalIdeal A.R) (tw A c r) := by
  obtain ⟨a, b, d⟩ := lift_iff.1 h
  refine lift_iff.2 ⟨fun x hx y hy => ?_, continuous_iff_smooth_mod_pow.2 fun n => ?_, fun g hg => ?_⟩
  · simp only [tw]
    rw [hc x hx y hy, a x hx y hy, map_mul]
    simp only [mul_assoc]; rw [← mul_assoc (sA A (c y)), sA_comm A (c y)]; simp only [mul_assoc]
  · obtain ⟨N, fN, hN⟩ := continuous_iff_smooth_mod_pow.1 b n
    obtain ⟨M, fM, hM⟩ := sm
    refine ⟨N ⊔ M, fd_sup fN fM, fun g hg hm => ?_⟩
    have := mem_Gal_sup.1 hm
    have e1 := hN g hg this.1
    simp only [push] at e1
    simp only [push, tw, map_mul, e1, hM g hg this.2, map_one, mul_one]
  · rw [tw, map_mul, d g hg, e g hg]

lemma univ_tw {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} (U : IsUniv E H ρb R ρ) (hc : IsHom H c) (sm : Sm H c)
    (e : ∀ (A : CompleteNoetherianLocalAlgebra E), ∀ g ∈ H, map (rr A) (sA A (c g)) * ρb g = ρb' g) : IsUniv E H ρb' R (tw R c ρ) := by
  refine ⟨tw_lift U.1 hc sm (e R), fun A σ hσ => ?_⟩
  have l2 : IsLift E H ρb (maximalIdeal A.R) (tw A (fun g => (c g)⁻¹) σ) := by
    refine tw_lift hσ (fun x hx y hy => by rw [hc x hx y hy]; simp [mul_comm]) ?_ fun g hg => ?_
    · obtain ⟨M, fM, hM⟩ := sm
      exact ⟨M, fM, fun g a b => by simp [hM g a b]⟩
    · rw [← e A g hg, map_inv, map_inv, inv_mul_cancel_left]
  obtain ⟨f, hf, u⟩ := U.2 A _ l2
  refine ⟨f, fun g hg => ?_, fun f' hf' => u f' fun g hg => ?_⟩
  · have := hf g hg
    simp only [tw, push, map_inv] at this
    simp only [tw, push, map_mul, sA_push, this, mul_inv_cancel_left]
  · have := hf' g hg
    simp only [tw, push, map_mul, sA_push] at this
    simp only [tw, push, map_inv, ← this, inv_mul_cancel_left]
end

lemma exists_coefficientField_residual_entries {H : Subgroup G} {r : Rep 2 (kl l)} (hr : IsOpenKernelHom H r) {T₀ : Set (Ol l)} (fT : T₀.Finite) :
    ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ (∀ x ∈ T₀, ((x : Ol l) : Ql l) ∈ E₀) ∧
      ∀ E : Cf l, E₀ ≤ E → ∀ g ∈ H, ∀ a b, (r g).val a b ∈ (rs E).range := by
  choose sec hsec using fun x : kl l => residue_surjective (R := Ol l) x
  let T₃ : Set (Ol l) := Set.image2 (fun (m : GL (Fin 2) (kl l)) (ab : Fin 2 × Fin 2) => sec (m.val ab.1 ab.2))
    (r '' H) Set.univ
  have f3 : T₃.Finite := (fin_img hr).image2 _ Set.finite_univ
  let S : Set (Ql l) := (fun x : Ol l => (x : Ql l)) '' (T₀ ∪ T₃)
  have fS : S.Finite := (fT.union f3).image _
  have := fS.to_subtype
  refine ⟨IntermediateField.adjoin ℚ_[l] S, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun x hx => IntermediateField.subset_adjoin _ _ ⟨x, .inl hx, rfl⟩,
    fun E le g hg a b => ?_⟩
  have m : ((sec ((r g).val a b) : Ol l) : Ql l) ∈ E := le (IntermediateField.subset_adjoin _ _
    ⟨_, .inr ⟨_, ⟨g, hg, rfl⟩, (a, b), trivial, rfl⟩, rfl⟩)
  exact ⟨⟨_, mem_coefficientRing_iff.2 ⟨m, mem_padicClosureIntegers_iff_norm_le_one₂.1 (sec _).2⟩⟩, hsec _⟩

lemma gl_dn (Y : GL (Fin 2) (Ol l)) (h : ∀ a b, ((Y.val a b : Ol l) : Ql l) ∈ E)
    (h' : ∀ a b, (((Y⁻¹).val a b : Ol l) : Ql l) ∈ E) :
    ∃ Y' : GL (Fin 2) (OE E), map (rs E) Y' = map (residue (Ol l)) Y := by
  let ι : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
  have inj : Function.Injective ι := fun a b e => Subtype.ext (congrArg (fun x : Ol l => (x : Ql l)) e)
  let M : Matrix (Fin 2) (Fin 2) (OE E) := Matrix.of fun a b => ⟨_, mem_coefficientRing_iff.2 ⟨h a b, mem_padicClosureIntegers_iff_norm_le_one₂.1 (Y.val a b).2⟩⟩
  let M' : Matrix (Fin 2) (Fin 2) (OE E) := Matrix.of fun a b => ⟨_, mem_coefficientRing_iff.2 ⟨h' a b, mem_padicClosureIntegers_iff_norm_le_one₂.1 ((Y⁻¹).val a b).2⟩⟩
  have e1 : M.map ι = Y.val := by ext a b; rfl
  have e2 : M'.map ι = (Y⁻¹).val := by ext a b; rfl
  have mul : M * M' = 1 := Matrix.map_injective inj (by
    show (M * M').map ι = (1 : Matrix (Fin 2) (Fin 2) (OE E)).map ι
    rw [Matrix.map_mul, e1, e2, Units.mul_inv, Matrix.map_one _ (map_zero ι) (map_one ι)])
  exact ⟨⟨M, M', mul, mul_eq_one_comm.1 mul⟩, Units.ext (by ext a b; rfl)⟩

lemma coe_mul_coe_inv (u : (Ol l)ˣ) : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
  rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl

def uE (u : (Ol l)ˣ) (h : ((u : Ol l) : Ql l) ∈ E) : (OE E)ˣ :=
  have h' : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) ∈ E := by
    have : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ :=
      eq_inv_of_mul_eq_one_right (coe_mul_coe_inv u)
    rw [this]; exact inv_mem h
  ⟨⟨_, mem_coefficientRing_iff.2 ⟨h, mem_padicClosureIntegers_iff_norm_le_one₂.1 (u : Ol l).2⟩⟩, ⟨_, mem_coefficientRing_iff.2 ⟨h', mem_padicClosureIntegers_iff_norm_le_one₂.1 ((u⁻¹ : (Ol l)ˣ) : Ol l).2⟩⟩,
    Subtype.ext (coe_mul_coe_inv u), Subtype.ext ((mul_comm _ _).trans (coe_mul_coe_inv u))⟩

variable {w : G → (Ol l)ˣ} {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)}

theorem local_point_of_inertia_prime_to_l (h : TotallyRealModularity.Q.TeichmullerResidualLocalData w F P ρb) (hP : (l : Zb) ∉ P) {σ₀ : Rep 2 (Ol l)} (hr : σ₀ ∈ Lifts (loc F P) ρb)
    {e : ℕ} (e0 : 0 < e) (he : ∀ g ∈ Ine P ⊓ Gal F, σ₀ g ^ e = 1) (hn : ¬ l ∣ e) : TotallyRealModularity.Q.IsTeichmullerDetLocalLift w F P ρb σ₀ := by
  have hA : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  have lp : l.Prime := Fact.out
  obtain ⟨m, hm, hw⟩ := h.tch.ord
  refine ⟨hr, fun g hg => ?_, fun c => absurd c hP, fun _ => ⟨e, e0, he⟩⟩
  have hI := ile hg
  have wm : (w g : Ol l) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hw g hI]; simp
  have dm : (σ₀ g).val.det ^ e = 1 := by rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val, he g hg]; simp
  have rd : residue (Ol l) (σ₀ g).val.det = (ρb g).val.det := by
    rw [← hr.2 g hI]; exact (residue (Ol l)).map_det _
  have hx : (w g : Ol l) * (σ₀ g).val.det = 1 := by
    refine eq_one_of_pow_eq_one_of_residue_eq_one (n := m * e) (fun c => (lp.dvd_mul.1 c).elim hm hn) ?_ ?_
    · rw [mul_pow, pow_mul, wm, one_pow, one_mul, mul_comm, pow_mul, dm, one_pow]
    · have e2 := h.det g hI
      rw [TotallyRealModularity.Q.eK, ek_eq_one_of_Away_of_mem_Ine hA hg, one_mul] at e2
      rw [map_mul, rd]; exact e2
  have e3 := congrArg (fun x : Ol l => (x : Ql l)) hx
  have e4 : (gen σ₀ g).val.det = (((σ₀ g).val.det : Ol l) : Ql l) := ((algebraMap (Ol l) (Ql l)).map_det _).symm
  rw [e4, TotallyRealModularity.Q.eQ, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia h.max hP hg.1, one_mul]
  exact e3

theorem caseA (hMin : TotallyRealModularity.KhareWintenbergerLifts.T.MinEx) (h : TotallyRealModularity.Q.TeichmullerResidualLocalData w F P ρb) (hP : (l : Zb) ∉ P) {e : ℕ} (hle : ¬ l ∣ e)
    (he : ∀ g ∈ Ine P ⊓ Gal F, ρb g ^ e = 1) : ∃ σ, TotallyRealModularity.Q.IsTeichmullerDetLocalLift w F P ρb σ := by
  have hA : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  have e0 : 0 < e := Nat.pos_of_ne_zero fun z => hle (z ▸ dvd_zero l)
  obtain ⟨E, fd, -, a⟩ := exists_coefficientField_residual_entries h.fz (T₀ := ∅) Set.finite_empty
  have hov : Over E (loc F P) ρb := ⟨h.fz.1, smooth_of_openKernel h.fz, a E le_rfl⟩
  obtain ⟨σ, hσ, hσe⟩ := hMin l 2 e E F P _ (alg.self E fd) hA fd hle hov he
  let j : (alg.self E fd).R →ₐ[OE E] Ql l := Algebra.ofId (OE E) (Ql l)
  obtain ⟨⟨σ₀, hp⟩, hL⟩ := (alg.ptInt l E (alg.self E fd) j fd).2.2 2 (loc F P) _ σ hσ
  have hm := hL σ₀ hp
  refine ⟨σ₀, local_point_of_inertia_prime_to_l h hP hm e0 (fun g hg => ?_) hle⟩
  have e1 : map (algebraMap (Ol l) (Ql l)) (σ₀ g ^ e) = 1 := by
    rw [map_pow]
    have e2 : map (algebraMap (Ol l) (Ql l)) (σ₀ g) = gen σ₀ g := rfl
    rw [e2, ← hp g (ile hg), push, ← map_pow, hσe g hg, map_one]
  refine Units.ext ?_
  ext a b
  have e3 := congrArg (fun u : GL (Fin 2) (Ql l) => u.val a b) e1
  have e4 : (1 : GL (Fin 2) (Ql l)).val a b = (((1 : GL (Fin 2) (Ol l)).val a b : Ol l) : Ql l) := by
    by_cases c : a = b <;> simp [c]
  exact e3.trans e4
end TotallyRealModularity.H.x
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.NebentypusAwayFromL (sc sc_val sc_det conj_scalar_mul₂ openKernel_conj fz_tw)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.v (lift_GL)
noncomputable section
namespace TotallyRealModularity.H.x
variable {l : ℕ} [Fact l.Prime] {w : G → (Ol l)ˣ} {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)}

theorem stein (h : TotallyRealModularity.Q.TeichmullerResidualLocalData w F P ρb) (K : TameTaylorWilesSystems.Away l F P) (St : StK F P ρb) :
    ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
      ∀ (R : CompleteNoetherianLocalAlgebra E) ρ, IsUniv E (loc F P) ρb R ρ → ∃ Z : Set (PolarisedDeformation.Pt R), PolarisedDeformation.IsGeometricallyIrreducibleSet R Z ∧ (4 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R Z) ∧
        TotallyRealModularity.Q.dI w (loc F P) R ρ ≤ PolarisedDeformation.van R Z ∧ ∀ y ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1 → ((ρ g).val.map y - 1) ^ 2 = 0 := by
  classical
  obtain ⟨X, e, g₀, m₀, n₁, n₂⟩ := St
  have lp : l.Prime := Fact.out
  obtain ⟨hh, N, fN, hN⟩ := id (openKernel_conj X h.fz)
  have tri : ∀ g ∈ loc F P, (cj X ρb g).val 1 0 = 0 := fun g hg => (e g hg).1
  have dd : ∀ g ∈ loc F P, (cj X ρb g).val 0 0 * (cj X ρb g).val 1 1 ≠ 0 := fun g hg => by
    have := det_val_ne_zero₃ (cj X ρb g)
    rwa [Matrix.det_fin_two, tri g hg, mul_zero, sub_zero] at this
  have n0 : ∀ g ∈ loc F P, (cj X ρb g).val 0 0 ≠ 0 := fun g hg => left_ne_zero_of_mul (dd g hg)
  have m0 : IsHom (loc F P) fun g => (cj X ρb g).val 0 0 := fun x hx y hy => by
    simp [hh x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri y hy]
  let δ : G → (kl l)ˣ := fun g => if z : g ∈ loc F P then (Units.mk0 _ (n0 g z))⁻¹ else 1
  have δv : ∀ g ∈ loc F P, (δ g : kl l) * (cj X ρb g).val 0 0 = 1 := fun g hg => by
    simp [δ, hg, n0 g hg]
  have δ1 : ∀ g ∈ loc F P, cj X ρb g = 1 → δ g = 1 := fun g hg z => Units.ext (by
    simpa [z] using δv g hg)
  have hδ : IsOpenKernelHom (loc F P) δ := ⟨fun x hx y hy => Units.ext (by
      have a := δv x hx
      have b := δv y hy
      have c := δv _ (mul_mem hx hy)
      have m := m0 x hx y hy
      dsimp only at m
      rw [m] at c
      rw [Units.val_mul]
      have n := mul_ne_zero (n0 x hx) (n0 y hy)
      refine mul_right_cancel₀ n ?_
      linear_combination c - (δ y : kl l) * (cj X ρb y).val 0 0 * a - b),
    N, fN, fun g hg => δ1 g hg.1 (hN g hg)⟩
  obtain ⟨μ, hμ, tμ⟩ := TotallyRealModularity.H.r.teich (D := loc F P) (α := fun g => (δ g : kl l)) (fun g _ => (δ g).ne_zero)
    ⟨fun x hx y hy => by simp only [hδ.1 x hx y hy, Units.val_mul], N, fN, fun g hg => by simp [δ1 g hg.1 (hN g hg)]⟩
  let s₁ : Rep 2 (kl l) := fun g => sc (δ g) * ρb g
  have hs₁ : IsOpenKernelHom (loc F P) s₁ := fz_tw hδ h.fz
  have hz₁ := openKernel_conj X hs₁
  have cs : ∀ g, cj X s₁ g = sc (δ g) * cj X ρb g := fun g => conj_scalar_mul₂ X _ _
  have e₁ : ∀ g ∈ loc F P, (cj X s₁ g).val 1 0 = 0 ∧ (cj X s₁ g).val 0 0 = 1 ∧ ek l g * (cj X s₁ g).val 1 1 = 1 := fun g hg => by
    have b := (e g hg).2
    change ek l g * (cj X ρb g).val 1 1 = (cj X ρb g).val 0 0 at b
    rw [cs, sc_val, sc_val, sc_val, tri g hg, mul_zero, δv g hg]
    refine ⟨rfl, rfl, ?_⟩
    linear_combination (δ g : kl l) * b + δv g hg
  obtain ⟨Y₀, hY₀⟩ := lift_GL X
  let T₀ : Set (Ol l) := (Set.range fun ab : Fin 2 × Fin 2 => Y₀.val ab.1 ab.2) ∪
    (Set.range fun ab : Fin 2 × Fin 2 => (Y₀⁻¹).val ab.1 ab.2) ∪ ((fun u : (Ol l)ˣ => (u : Ol l)) '' (μ '' (loc F P)))
  have fT : T₀.Finite := ((Set.finite_range _).union (Set.finite_range _)).union ((fin_img hμ).image _)
  obtain ⟨E₀, fd₀, a1, a2⟩ := exists_coefficientField_residual_entries hz₁ fT
  refine ⟨E₀, fd₀, fun E le fE R ρ U => ?_⟩
  have mμ : ∀ g ∈ loc F P, ((μ g : Ol l) : Ql l) ∈ E := fun g hg => le (a1 _ (.inr ⟨_, ⟨g, hg, rfl⟩, rfl⟩))
  obtain ⟨Y, hY⟩ := gl_dn (E := E) Y₀ (fun a b => le (a1 _ (.inl (.inl ⟨(a, b), rfl⟩))))
    (fun a b => le (a1 _ (.inl (.inr ⟨(a, b), rfl⟩))))
  have hY' : map (rs E) Y = X := hY.trans hY₀
  let c : G → (OE E)ˣ := fun g => if z : ((μ g : Ol l) : Ql l) ∈ E then uE (μ g) z else 1
  have cv : ∀ g ∈ loc F P, ((c g : OE E) : Ql l) = ((μ g : Ol l) : Ql l) := fun g hg => by
    simp only [c, dif_pos (mμ g hg)]; rfl
  have hc : IsHom (loc F P) c := fun x hx y hy => Units.ext (Subtype.ext (by
    show ((c (x * y) : OE E) : Ql l) = ((c x : OE E) : Ql l) * ((c y : OE E) : Ql l)
    rw [cv _ (mul_mem hx hy), cv x hx, cv y hy, hμ.1 x hx y hy]; rfl))
  have smc : Sm (loc F P) c := by
    obtain ⟨M, fM, hM⟩ := hμ.2
    exact ⟨M, fM, fun g a b => Units.ext (Subtype.ext (by rw [cv g a, hM g ⟨a, b⟩]; rfl))⟩
  have rsc : ∀ g ∈ loc F P, rs E (c g : OE E) = δ g := fun g hg => by
    have e1 : Subring.inclusion (T := (Ol l).toSubring) inf_le_right (c g : OE E) = (μ g : Ol l) := Subtype.ext (cv g hg)
    show residue (Ol l) (Subring.inclusion (T := (Ol l).toSubring) inf_le_right (c g : OE E)) = _
    rw [e1]
    exact (tμ g hg).2
  have U₁ : IsUniv E (loc F P) s₁ R (tw R c ρ) := univ_tw U hc smc fun A g hg => by
    rw [map_residue_scalar]
    show TotallyRealModularity.NebentypusAwayFromL.sc _ * _ = TotallyRealModularity.NebentypusAwayFromL.sc _ * _
    congr 2
    exact Units.ext (rsc g hg)
  have ov : Over E (loc F P) (cj (map (rs E) Y) s₁) := by
    rw [hY']; exact ⟨hz₁.1, smooth_of_openKernel hz₁, a2 E le⟩
  have d0 : δ g₀ = 1 := Units.ext (by
    have a := δv g₀ (ile m₀)
    have n₁' : (cj X ρb g₀).val 0 0 = 1 := n₁
    rw [n₁', mul_one] at a
    exact a)
  obtain ⟨Z, gz, kz, dz, pz⟩ := exists_unipotent_inertia_component K fE Y ov (by rw [hY']; exact e₁) m₀
    (by rw [hY', cs, sc_val, d0, Units.val_one, one_mul]; exact n₂) U₁
  have cw : ∀ g ∈ loc F P, w g = μ g ^ 2 := fun g hg => by
    obtain ⟨m, hm, hw⟩ := h.tch.ord
    refine TotallyRealModularity.H.r.teichmuller_eq_of_residue_eq ⟨m, ((Nat.Prime.coprime_iff_not_dvd lp).2 hm).symm, ?_⟩ ?_ ?_
    · have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hw g hg)
      simpa using this
    · have := TotallyRealModularity.H.r.teichmuller_mul₃ (tμ g hg).1 (tμ g hg).1
      simpa [pow_two] using this
    · have hd := h.det g hg
      have dt : (ρb g).val.det = (cj X ρb g).val 0 0 * (cj X ρb g).val 1 1 := by
        have : (ρb g).val.det = (cj X ρb g).val.det := (Matrix.det_units_conj X _).symm
        rw [this, Matrix.det_fin_two, tri g hg, mul_zero, sub_zero]
      rw [TotallyRealModularity.Q.eK, dt] at hd
      have b := (e g hg).2
      change ek l g * (cj X ρb g).val 1 1 = (cj X ρb g).val 0 0 at b
      have a := δv g hg
      rw [Units.val_pow_eq_pow_val, map_pow, (tμ g hg).2]
      generalize residue (Ol l) (w g : Ol l) = W at hd ⊢
      generalize (δ g : kl l) = D at a ⊢
      linear_combination D ^ 2 * hd - D ^ 2 * W * (cj X ρb g).val 0 0 * b - W * (D * (cj X ρb g).val 0 0 + 1) * a
  refine ⟨Z, gz, kz, le_trans (Ideal.span_le.2 ?_) dz, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine Ideal.subset_span ⟨g, hg, ?_⟩
    have mw : ((w g : Ol l) : Ql l) ∈ E := by
      rw [cw g hg, Units.val_pow_eq_pow_val]
      simpa using pow_mem (mμ g hg) 2
    have w2 : TotallyRealModularity.Q.wE w E g = (c g : OE E) ^ 2 := Subtype.ext (by
      simp only [TotallyRealModularity.Q.wE, dif_pos mw]
      show ((w g : Ol l) : Ql l) = ((c g : OE E) : Ql l) ^ 2
      rw [cv g hg, cw g hg]; simp)
    have e2 : (tw R c ρ g).val.det = ((Units.map (algebraMap (OE E) R.R).toMonoidHom (c g) : R.Rˣ) : R.R) ^ 2 * (ρ g).val.det :=
      sc_det _ _
    rw [e2, TotallyRealModularity.Q.eO, map_mul, w2, map_pow]
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
    ring
  · rintro y hy g hg h1
    have b := δ1 g (ile hg) (by simp [cj, h1])
    have μ1 : μ g = 1 := TotallyRealModularity.H.r.teichmuller_eq_of_residue_eq (tμ g (ile hg)).1 TotallyRealModularity.H.r.teichmuller_one (by rw [(tμ g (ile hg)).2, b]; simp)
    have c1 : c g = 1 := Units.ext (Subtype.ext (by rw [cv g (ile hg), μ1]; rfl))
    have e2 : tw R c ρ g = ρ g := by simp [tw, c1]
    have := pz y hy g hg
    rwa [e2] at this
end TotallyRealModularity.H.x

namespace TotallyRealModularity.Q
theorem finiteInertiaPointOrSteinbergFamily_holds (m : TotallyRealModularity.KhareWintenbergerLifts.T.MinEx) : FiniteInertiaPointOrSteinbergFamily := by
  intro l _ w F P ρb h hP
  have K : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  rcases TotallyRealModularity.H.x.inertia_prime_to_l_or_steinberg h.five K h.fz with ⟨e, hle, he⟩ | c
  · exact .inl (TotallyRealModularity.H.x.caseA m h hP hle he)
  · exact .inr (TotallyRealModularity.H.x.stein h K c)
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
noncomputable section
namespace TotallyRealModularity.H.qf
variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ τ : G} {s : Rep 2 (kl l)}

lemma up_form {x : GL (Fin 2) (kl l)} (a : x.val 1 0 = 0) (b : x.val 0 0 = 1) (c : x.val 1 1 = 1) :
    x = Up 1 1 (x.val 0 1) := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c])

lemma lineI (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hs : IsOpenKernelHom (loc F P) s)
    (h0 : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1 ∧ (s g).val 1 1 = 1) :
    ∀ g ∈ Ine P ⊓ Gal F, ∃ n : ℕ, (s g).val 0 1 = n * (s τ).val 0 1 := by
  intro g hg
  have form : ∀ g ∈ Ine P ⊓ Gal F, s g = Up 1 1 ((s g).val 0 1) := fun g hg =>
    up_form (h0 g hg).1 (h0 g hg).2.1 (h0 g hg).2.2
  have pl : ∀ g ∈ Ine P ⊓ Gal F, s g ^ l = 1 := fun g hg => by
    rw [form g hg, U_pow]
    simp [Up_one]
  have hI : IsHom (Ine P ⊓ Gal F) s := fun x hx y hy => hs.1 x (ile hx) y (ile hy)
  obtain ⟨N, fN, hN⟩ := hs.2
  have m := hτ.2 _ s hI ⟨N, fN, fun g hg h => hN g ⟨ile hg, h⟩⟩
    (fun g hg => ⟨1, by simpa using pl g hg⟩) g hg
  have fo : IsOfFinOrder (s τ) := isOfFinOrder_iff_pow_eq_one.2 ⟨l, (Fact.out : l.Prime).pos, pl τ hτ.1⟩
  obtain ⟨n, hn⟩ := fo.mem_powers_iff_mem_zpowers.2 m
  refine ⟨n, ?_⟩
  have e : s g = Up 1 1 ((n : kl l) * (s τ).val 0 1) := by
    rw [← U_pow, ← form τ hτ.1]; exact hn.symm
  rw [e]; simp

lemma mul_entries_upperTriangular {x y : GL (Fin 2) (kl l)} (_ : y.val 1 0 = 0) (b : x.val 0 0 = 1) (c : x.val 1 0 = 0) :
    (x * y).val 0 1 = y.val 0 1 + x.val 0 1 * y.val 1 1 ∧ (x * y).val 1 1 = x.val 1 1 * y.val 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, b, c]

lemma line (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hs : IsOpenKernelHom (loc F P) s)
    (h0 : ∀ g ∈ loc F P, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1)
    (hd : ∀ g ∈ loc F P, (s g).val 1 1 = 1 ∨ (s g).val 1 1 = -1)
    (hi : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 1 = 1) (hf : (s φ).val 0 1 = 0) :
    ∀ g ∈ loc F P, ∃ b : ZMod l, (s g).val 0 1 = zmodCastToCharField l b * (s τ).val 0 1 := by
  intro g hg
  obtain ⟨N, fN, hN⟩ := hs.2
  have hφm := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  obtain ⟨a, σ, u, h1, h2, h3, rfl⟩ := exists_eq_inertia_mul_pow_mul K.1 K.2.1 hφ N fN g hg
  have e1 : s u = 1 := hN u ⟨h2, h3⟩
  have pw : ∀ a : ℕ, (s (φ ^ a)).val 0 1 = 0 := fun a => by
    induction a with
    | zero =>
      have : s (φ ^ 0) = 1 := by rw [pow_zero]; exact AutomorphyLiftingStatement.IsHom.one hs.1
      rw [this]; simp
    | succ a ih =>
      rw [pow_succ, hs.1 _ (pow_mem hφm a) _ hφm, (mul_entries_upperTriangular (h0 φ hφm).1 (h0 _ (pow_mem hφm a)).2 (h0 _ (pow_mem hφm a)).1).1, ih, hf]
      simp
  have mφ := pow_mem hφm a
  obtain ⟨n, hn⟩ := lineI hτ hs (fun g hg => ⟨(h0 g (ile hg)).1, (h0 g (ile hg)).2, hi g hg⟩) σ h1
  rw [hs.1 _ (mul_mem (ile h1) mφ) _ h2, e1, mul_one, hs.1 _ (ile h1) _ mφ,
    (mul_entries_upperTriangular (h0 _ mφ).1 (h0 _ (ile h1)).2 (h0 _ (ile h1)).1).1, pw, hn, zero_add]
  rcases hd _ mφ with e | e
  · exact ⟨n, by rw [e, map_natCast, mul_one]⟩
  · exact ⟨-n, by rw [e, map_neg, map_natCast]; ring⟩

lemma res_iff {A B : Matrix (Fin 2) (Fin 2) (Ol l)} : (residue (Ol l)).mapMatrix A = (residue (Ol l)).mapMatrix B ↔
    ∀ i j, ‖((Ol l).subtype.mapMatrix A - (Ol l).subtype.mapMatrix B) i j‖ < 1 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  refine Iff.trans ?_ (LocalLiftingRing.res_eq_zero (x := A i j - B i j))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [map_sub, sub_eq_zero]

lemma one_of {ω : Rep 2 (Ol l)} {g : G} (h : (gen ω g).val = 1) : ω g = 1 :=
  gen_ext (ρ' := fun _ => 1) (g' := g) (by simpa [gen] using h)

lemma unipotent_matrix_pow (ν : kl l) (n : ℕ) : (!![1, ν; 0, 1] : Matrix (Fin 2) (Fin 2) (kl l)) ^ n = !![1, n * ν; 0, 1] := by
  have := congrArg Units.val (U_pow ν n)
  simpa using this

lemma le1 (A : Matrix (Fin 2) (Fin 2) (Ol l)) : EntrywiseNormLe 1 ((Ol l).subtype.mapMatrix A) := fun i j => by
  simpa using nle (A i j)

lemma mkM (T : GL (Fin 2) (Ol l)) (hT : (map (residue (Ol l)) T).val = !![1, 1; 0, 1]) (ν : kl l) :
    ∃ M : Matrix (Fin 2) (Fin 2) (Ol l), Commute M T.val ∧ (residue (Ol l)).mapMatrix M = !![1, ν; 0, 1] ∧ (ν = 0 → M = 1) := by
  obtain ⟨y, hy, hy0⟩ : ∃ y : Ol l, residue (Ol l) y = ν ∧ (ν = 0 → y = 0) := by
    by_cases c : ν = 0
    · exact ⟨0, by simp [c], fun _ => rfl⟩
    · obtain ⟨y, hy⟩ := residue_surjective ν
      exact ⟨y, hy, fun h => absurd h c⟩
  refine ⟨1 + y • (T.val - 1), ?_, ?_, fun h => by simp [hy0 h]⟩
  · have : Commute T.val (T.val - 1) := (Commute.refl _).sub_right (Commute.one_right _)
    exact (Commute.one_left _).add_left (this.symm.smul_left y)
  · have hT' : (residue (Ol l)).mapMatrix T.val = !![1, 1; 0, 1] := hT
    have a00 := congrFun (congrFun hT' 0) 0
    have a01 := congrFun (congrFun hT' 0) 1
    have a10 := congrFun (congrFun hT' 1) 0
    have a11 := congrFun (congrFun hT' 1) 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at a00 a01 a10 a11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hy, a00, a01, a10, a11]

theorem unM (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (T : GL (Fin 2) (Ol l))
    (hT : (map (residue (Ol l)) T).val = !![1, 1; 0, 1]) (ν : kl l) :
    ∃ (ω : Rep 2 (Ol l)) (u : G → kl l), IsRep (loc F P) ω ∧ (∀ g ∈ Ine P ⊓ Gal F, ω g = 1) ∧
      (∀ g ∈ loc F P, ω g * T = T * ω g) ∧ u φ = ν ∧ (∀ g ∈ loc F P, red ω g = Up 1 1 (u g)) ∧
      (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc F P ⊓ Gal N, red ω g = 1) ∧ (ν = 0 → ∀ g ∈ loc F P, ω g = 1) := by
  have hk := K.1
  have hP := K.2.1
  have lp : l.Prime := Fact.out
  obtain ⟨M, cMT, rM, M1⟩ := mkM T hT ν
  obtain ⟨Mq, hMq⟩ : ∃ Mq : Mx l 2, Mq = (Ol l).subtype.mapMatrix M := ⟨_, rfl⟩
  obtain ⟨Tq, hTq⟩ : ∃ Tq : Mx l 2, Tq = (Ol l).subtype.mapMatrix T.val := ⟨_, rfl⟩
  have cq : ∀ n : ℕ, Mq ^ n * Tq = Tq * Mq ^ n := fun n => by
    have := (cMT.pow_left n).eq
    have e := congrArg (Ol l).subtype.mapMatrix this
    rwa [map_mul, map_mul, map_pow, ← hMq, ← hTq] at e
  have hM1 : EntrywiseNormLe 1 Mq := hMq ▸ le1 M
  have hT1 : EntrywiseNormLe 1 Tq := hTq ▸ le1 T.val
  have hlt : ∀ i j, ‖(Mq ^ l - 1) i j‖ < 1 := fun i j => by
    have := (res_iff (A := M ^ l) (B := 1)).1 (by
      rw [map_pow, rM, unipotent_matrix_pow, map_one, CharP.cast_eq_zero (kl l) l, zero_mul, Matrix.one_fin_two]) i j
    rwa [map_pow, map_one, ← hMq] at this
  obtain ⟨c₁, a0, a1, a2⟩ := exists_lt hlt
  obtain ⟨W, w1, w2, w3, w4⟩ := unrFam K.1 K.2.1 hφ (fun _ => Mq) (fun _ => hM1) lp.pos (le_max_left ‖(l : Ql l)‖ c₁)
    (max_lt norm_p a1) (fun _ => a2.mono (le_max_right _ _))
  have l0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 p_ne
  obtain ⟨ω, r1, r2⟩ := mkRep (W 0) (w1 0) (w3 0 1 (one_mem _)) (fun g hg => by
    obtain ⟨d, K', x, y, z⟩ := w4 1 one_pos
    simpa using (y g hg 0).add (hM1.pow (d g)))
  have eqi : ∀ ε > 0, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ loc F P → EntrywiseNormLe ε (W 0 g - 1) := fun ε he => by
    obtain ⟨d, K', x, y, z⟩ := w4 ε he
    exact ⟨_, Gal_nhds K' x, fun g a b => by simpa [z g b a] using y g b 0⟩
  have hrep : IsRep (loc F P) ω := ⟨r1, contOn_of r1.gen fun ε e0 => by
    obtain ⟨U, a, b⟩ := eqi (ε / 2) (by positivity)
    exact ⟨U, a, fun g x y i j => by rw [r2 g y]; exact (b g x y i j).trans_lt (by linarith)⟩⟩
  have r3 : ∀ g ∈ loc F P, (Ol l).subtype.mapMatrix (ω g).val = W 0 g := fun g hg => by
    rw [← r2 g hg]; ext i j; rfl
  obtain ⟨dd, N, fN, y1, z1⟩ := w4 _ l0
  have form : ∀ g ∈ loc F P, red ω g = Up 1 1 ((dd g : kl l) * ν) := fun g hg => by
    refine Units.ext ?_
    have e := (res_iff (A := (ω g).val) (B := M ^ dd g)).2 fun i j => by
      rw [r3 g hg, map_pow, ← hMq]
      exact (y1 g hg 0 i j).trans_lt norm_p
    have e2 : (red ω g).val = (residue (Ol l)).mapMatrix (ω g).val := rfl
    rw [e2, e, map_pow, rM, unipotent_matrix_pow]
    simp
  have inj : Function.Injective ((Ol l).subtype.mapMatrix : Matrix (Fin 2) (Fin 2) (Ol l) →+* Mx l 2) := fun A B h => by
    ext i j
    exact congrFun (congrFun h i) j
  have eφ : (red ω φ).val = !![1, ν; 0, 1] := by
    have e3 : (ω φ).val = M := inj (by rw [r3 φ (LocalLiftingRing.frob_loc hk hP hφ), w2, hMq])
    show (residue (Ol l)).mapMatrix (ω φ).val = _
    rw [e3, rM]
  refine ⟨ω, fun g => (red ω g).val 0 1, hrep, fun g hg => one_of ?_, fun g hg => ?_, by simp [eφ], fun g hg => ?_,
    ⟨N, fN, fun g hg => ?_⟩, fun h0 g hg => one_of ?_⟩
  · rw [r2 g (ile hg), w3 0 g hg]
  · have e : W 0 g * Tq - Tq * W 0 g = 0 := by
      refine EntrywiseNormLe.eq fun ε he => ?_
      obtain ⟨d, K', x, y, z⟩ := w4 ε he
      have y' := y g hg 0
      have e : W 0 g * Tq - Tq * W 0 g - 0 = (W 0 g - Mq ^ d g) * Tq - Tq * (W 0 g - Mq ^ d g) := by
        rw [sub_mul, mul_sub, cq]; abel
      rw [e]
      exact (y'.mul_r hT1).sub (hT1.mul_l y')
    refine Units.ext (inj ?_)
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, r3 g hg, ← hTq]
    exact sub_eq_zero.1 e
  · rw [form g hg]; simp [form g hg]
  · rw [form g hg.1, z1 g hg.1 hg.2]
    simp [Up_one]
  · have hM : Mq = 1 := by rw [hMq, M1 h0, map_one]
    rw [r2 g hg]
    refine EntrywiseNormLe.eq fun ε he => ?_
    obtain ⟨d, K', x, y, z⟩ := w4 ε he
    simpa [hM] using y g hg 0

end TotallyRealModularity.H.qf
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
open TotallyRealModularity.H.v (CosetRepresentative₃ OneOrElement PowZModVal Ps_mul res_Ps rep_of)
noncomputable section
namespace TotallyRealModularity.H.qf
section gen
variable {k : Type} [Field k]

lemma up_inj {x y : k} (h : (Up 1 1 x : GL (Fin 2) k) = Up 1 1 y) : x = y := by
  simpa using congrArg (fun u : GL (Fin 2) k => u.val 0 1) h

lemma up_add (x y : k) : (Up 1 1 x : GL (Fin 2) k) * Up 1 1 y = Up 1 1 (x + y) := by
  rw [Up_mul]; simp [add_comm]

lemma tw_e {x : GL (Fin 2) k} (a : x.val 1 0 = 0) (b : x.val 0 0 = 1) (y : k) :
    (x * Up 1 1 (-y)).val 1 0 = 0 ∧ (x * Up 1 1 (-y)).val 0 0 = 1 ∧ (x * Up 1 1 (-y)).val 0 1 = x.val 0 1 - y ∧
      (x * Up 1 1 (-y)).val 1 1 = x.val 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
  ring

lemma up_comm {x : GL (Fin 2) k} (a : x.val 1 0 = 0) (b : x.val 0 0 = 1) (c : x.val 1 1 = 1) (y : k) :
    Up 1 1 y * x = x * Up 1 1 y := by
  have e : x = Up 1 1 (x.val 0 1) := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c])
  rw [e, up_add, up_add, add_comm]

lemma tw_fz {D : Subgroup G} {s r : Rep 2 k} {u : G → k} (hs : IsOpenKernelHom D s) (hr : ∀ g ∈ D, r g = Up 1 1 (u g)) (hh : IsHom D r)
    (hn : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D ⊓ Gal N, r g = 1)
    (cm : ∀ x ∈ D, ∀ y ∈ D, (Up 1 1 (-u x) : GL (Fin 2) k) * s y = s y * Up 1 1 (-u x)) :
    IsOpenKernelHom D fun g => s g * Up 1 1 (-u g) := by
  have uh : ∀ x ∈ D, ∀ y ∈ D, u (x * y) = u x + u y := fun x hx y hy => up_inj (by
    rw [← up_add, ← hr _ (mul_mem hx hy), ← hr x hx, ← hr y hy, hh x hx y hy])
  obtain ⟨N, fN, hN⟩ := hs.2
  obtain ⟨N₁, f₁, hn⟩ := hn
  refine ⟨fun x hx y hy => ?_, N ⊔ N₁, fd_sup fN f₁, fun g hg => ?_⟩
  · show s (x * y) * Up 1 1 (-u (x * y)) = s x * Up 1 1 (-u x) * (s y * Up 1 1 (-u y))
    rw [hs.1 x hx y hy, uh x hx y hy, neg_add, ← up_add, mul_assoc, mul_assoc, ← mul_assoc (Up 1 1 (-u x)), cm x hx y hy]
    simp only [mul_assoc]
  · have m := mem_Gal_sup.1 hg.2
    have e1 : u g = 0 := up_inj (by rw [← hr g hg.1, hn g ⟨hg.1, m.2⟩, Up_one])
    show s g * Up 1 1 (-u g) = 1
    rw [hN g ⟨hg.1, m.1⟩, e1, neg_zero, Up_one, one_mul]
end gen

variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ τ : G} {s : Rep 2 (kl l)}

lemma rep_mul {D : Subgroup G} {p ω : Rep 2 (Ol l)} (hp : IsRep D p) (hω : IsRep D ω)
    (c : ∀ x ∈ D, ∀ y ∈ D, ω x * p y = p y * ω x) : IsRep D fun g => p g * ω g := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · show p (x * y) * ω (x * y) = p x * ω x * (p y * ω y)
    rw [hp.1 x hx y hy, hω.1 x hx y hy, mul_assoc, mul_assoc, ← mul_assoc (ω x), c x hx y hy, mul_assoc]
  · refine (hp.2.mul hω.2).congr fun g _ => ?_
    simp only [gen, map_mul, Units.val_mul, Pi.mul_apply]

lemma ps_rep {D : Subgroup G} {T Wd : GL (Fin 2) (Ol l)} (h2' : (1 : ZMod l) ≠ -1) (Tl : T ^ l = 1) (WW : Wd * Wd = 1)
    (WT : Wd * T * Wd = T⁻¹) {b e : G → ZMod l} (pm : ∀ g, e g = 1 ∨ e g = -1)
    (mu : ∀ x ∈ D, ∀ y ∈ D, b (x * y) = b y + b x * e y ∧ e (x * y) = e x * e y)
    (hn : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D ⊓ Gal N, b g = 0 ∧ e g = 1) :
    IsRep D fun g => CosetRepresentative₃ T Wd (b g) (e g) := by
  obtain ⟨N, fN, hN⟩ := hn
  refine rep_of ⟨fun x hx y hy => ?_, N, fN, fun g hg => ?_⟩
  · show CosetRepresentative₃ T Wd (b (x * y)) (e (x * y)) = CosetRepresentative₃ T Wd (b x) (e x) * CosetRepresentative₃ T Wd (b y) (e y)
    rw [Ps_mul h2' Tl WW WT (pm x) (pm y), (mu x hx y hy).1, (mu x hx y hy).2]
  · show CosetRepresentative₃ T Wd (b g) (e g) = 1
    rw [(hN g hg).1, (hN g hg).2]
    simp [CosetRepresentative₃, OneOrElement, TotallyRealModularity.H.v.powZModVal_zero]

lemma ps_one {T Wd : GL (Fin 2) (Ol l)} (b : ZMod l) : CosetRepresentative₃ T Wd b 1 = T ^ b.val := by
  simp [CosetRepresentative₃, OneOrElement, PowZModVal]

lemma ps_form {x : GL (Fin 2) (kl l)} {b e : ZMod l} (a : x.val 1 0 = 0) (a' : x.val 0 0 = 1) (c : x.val 0 1 = zmodCastToCharField l b)
    (d : x.val 1 1 = zmodCastToCharField l e) {y : GL (Fin 2) (kl l)} (hy : y.val = !![1, zmodCastToCharField l b; 0, zmodCastToCharField l e]) : y = x := Units.ext (by
  rw [hy]
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, a', c, d])

section
variable (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hs : IsOpenKernelHom (loc F P) s)
  (h0 : ∀ g ∈ loc F P, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1)
  (hd : ∀ g ∈ loc F P, (s g).val 1 1 = 1 ∨ (s g).val 1 1 = -1)
  (hi : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 1 = 1)
include K hφ hτ hs h0 hd hi

omit hs in
lemma coef {u : G → kl l} (hz : IsOpenKernelHom (loc F P) fun g => s g * Up 1 1 (-u g)) (h1 : (s τ).val 0 1 = 1)
    (uI : ∀ g ∈ Ine P ⊓ Gal F, u g = 0) (uφ : u φ = (s φ).val 0 1) :
    ∃ b e : G → ZMod l, (∀ g, e g = 1 ∨ e g = -1) ∧ (∀ g, (s g).val 1 1 = 1 → e g = 1) ∧
      (∀ g ∈ loc F P, (s g * Up 1 1 (-u g)).val 0 1 = zmodCastToCharField l (b g) ∧ (s g * Up 1 1 (-u g)).val 1 1 = zmodCastToCharField l (e g)) ∧
      (∀ x ∈ loc F P, ∀ y ∈ loc F P, b (x * y) = b y + b x * e y ∧ e (x * y) = e x * e y) ∧
      ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc F P ⊓ Gal N, b g = 0 ∧ e g = 1 := by
  have hφm := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  have E := fun g (hg : g ∈ loc F P) => tw_e (h0 g hg).1 (h0 g hg).2 (u g)
  have L := line K hφ hτ hz (fun g hg => ⟨(E g hg).1, (E g hg).2.1⟩)
    (fun g hg => by rw [(E g hg).2.2.2]; exact hd g hg)
    (fun g hg => by rw [(E g (ile hg)).2.2.2]; exact hi g hg)
    (by rw [(E φ hφm).2.2.1, uφ, sub_self])
  have τ1 : (s τ * Up 1 1 (-u τ)).val 0 1 = 1 := by rw [(E τ (ile hτ.1)).2.2.1, h1, uI τ hτ.1, sub_zero]
  have ex : ∀ g, ∃ b : ZMod l, g ∈ loc F P → (s g * Up 1 1 (-u g)).val 0 1 = zmodCastToCharField l b := fun g => by
    by_cases c : g ∈ loc F P
    · obtain ⟨b, hb⟩ := L g c
      refine ⟨b, fun _ => ?_⟩
      rw [hb, τ1, mul_one]
    · exact ⟨0, fun c' => absurd c' c⟩
  choose b hb using ex
  obtain ⟨e, he⟩ : ∃ e : G → ZMod l, ∀ g, e g = if (s g).val 1 1 = 1 then 1 else -1 := ⟨_, fun _ => rfl⟩
  have pm : ∀ g, e g = 1 ∨ e g = -1 := fun g => by rw [he]; split_ifs <;> simp
  have je : ∀ g ∈ loc F P, (s g).val 1 1 = zmodCastToCharField l (e g) := fun g hg => by
    rw [he]
    rcases hd g hg with c | c
    · rw [if_pos c, map_one, c]
    · by_cases z : (-1 : kl l) = 1
      · rw [c, z, if_pos rfl, map_one]
      · rw [c, if_neg z, map_neg, map_one]
  have ji := (zmodCastToCharField l).injective
  have hE : ∀ g ∈ loc F P, (s g * Up 1 1 (-u g)).val 1 1 = zmodCastToCharField l (e g) := fun g hg => by rw [(E g hg).2.2.2, je g hg]
  refine ⟨b, e, pm, fun g h => by rw [he, if_pos h], fun g hg => ⟨hb g hg, hE g hg⟩, fun x hx y hy => ?_, ?_⟩
  · have a := mul_entries_upperTriangular (E y hy).1 (E x hx).2.1 (E x hx).1
    have hm := hz.1 x hx y hy
    simp only at hm
    rw [← hm, hb _ (mul_mem hx hy), hb x hx, hb y hy, hE y hy, hE _ (mul_mem hx hy), hE x hx] at a
    exact ⟨ji (by rw [map_add, map_mul]; exact a.1), ji (by rw [map_mul]; exact a.2)⟩
  · obtain ⟨N, fN, hN⟩ := hz.2
    refine ⟨N, fN, fun g hg => ?_⟩
    have e0 := hN g hg
    simp only at e0
    refine ⟨ji ?_, ji ?_⟩
    · rw [map_zero, ← hb g hg.1, e0]; simp
    · rw [map_one, ← hE g hg.1, e0]; simp

theorem exists_lift_inertia_pow_eq_one (h2 : l ≠ 2) (h1 : (s τ).val 0 1 = 1)
    (hc : (s φ).val 0 1 = 0 ∨ ∀ g ∈ loc F P, (s g).val 1 1 = 1) :
    ∃ σ : Rep 2 (Ol l), IsRep (loc F P) σ ∧ (∀ g ∈ loc F P, red σ g = s g) ∧
      ∀ g ∈ Ine P ⊓ Gal F, σ g ^ l = 1 ∧ (σ g).val.det = 1 := by
  have lp : l.Prime := Fact.out
  have h2' : (1 : ZMod l) ≠ -1 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 (by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination e))
  obtain ⟨T, Wd, Tl, WW, WT, dT, vW, rT⟩ := TotallyRealModularity.H.v.ex_T (l := l) h2
  obtain ⟨ω, u, o1, o2, o3, o4, o5, o6, o7⟩ := unM K hφ T rT ((s φ).val 0 1)
  have u0 : ∀ g ∈ loc F P, red ω g = 1 → u g = 0 := fun g hg e =>
    up_inj (by rw [← o5 g hg, e, Up_one])
  have rone : ∀ g, ω g = 1 → red ω g = 1 := fun g e => by
    show map (residue (Ol l)) (ω g) = 1
    rw [e, map_one]
  have uI : ∀ g ∈ Ine P ⊓ Gal F, u g = 0 := fun g hg => u0 g (ile hg) (rone g (o2 g hg))
  have rh : IsHom (loc F P) (red ω) := fun x hx y hy => by
    show map (residue (Ol l)) (ω (x * y)) = map (residue (Ol l)) (ω x) * map (residue (Ol l)) (ω y)
    rw [o1.1 x hx y hy, map_mul]
  have cm : ∀ x ∈ loc F P, ∀ y ∈ loc F P, (Up 1 1 (-u x) : GL (Fin 2) (kl l)) * s y = s y * Up 1 1 (-u x) := fun x hx y hy => by
    rcases hc with c | c
    · rw [u0 x hx (rone x (o7 c x hx)), neg_zero, Up_one, one_mul, mul_one]
    · exact up_comm (h0 y hy).1 (h0 y hy).2 (c y hy) _
  have hz := tw_fz hs o5 rh o6 cm
  obtain ⟨b, e, pm, e1, bv, mu, hn⟩ := coef K hφ hτ h0 hd hi hz h1 uI o4
  have hpr := ps_rep h2' Tl WW WT pm mu hn
  have cp : ∀ x ∈ loc F P, ∀ y ∈ loc F P, ω x * CosetRepresentative₃ T Wd (b y) (e y) = CosetRepresentative₃ T Wd (b y) (e y) * ω x := fun x hx y hy => by
    rcases hc with c | c
    · rw [o7 c x hx, one_mul, mul_one]
    · rw [e1 y (c y hy), ps_one]
      exact ((show Commute (ω x) T from o3 x hx).pow_right _).eq
  refine ⟨fun g => CosetRepresentative₃ T Wd (b g) (e g) * ω g, rep_mul hpr o1 cp, fun g hg => ?_, fun g hg => ?_⟩
  · have r1 : (map (residue (Ol l)) (CosetRepresentative₃ T Wd (b g) (e g))).val = !![1, zmodCastToCharField l (b g); 0, zmodCastToCharField l (e g)] :=
      res_Ps rT vW h2' (b g) (pm g)
    have E := tw_e (h0 g hg).1 (h0 g hg).2 (u g)
    have r2 := ps_form E.1 E.2.1 (bv g hg).1 (bv g hg).2 r1
    show map (residue (Ol l)) (CosetRepresentative₃ T Wd (b g) (e g) * ω g) = s g
    have r3 : map (residue (Ol l)) (ω g) = Up 1 1 (u g) := o5 g hg
    rw [map_mul, r2, r3, mul_assoc, up_add, neg_add_cancel, Up_one, mul_one]
  · have e2 : CosetRepresentative₃ T Wd (b g) (e g) * ω g = T ^ (b g).val := by
      rw [e1 g (hi g hg), o2 g hg, mul_one, ps_one]
    show (CosetRepresentative₃ T Wd (b g) (e g) * ω g) ^ l = 1 ∧ (CosetRepresentative₃ T Wd (b g) (e g) * ω g).val.det = 1
    rw [e2]
    refine ⟨by rw [← pow_mul, mul_comm, pow_mul, Tl, one_pow], ?_⟩
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, dT, one_pow]
end

end TotallyRealModularity.H.qf
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
open TotallyRealModularity.NebentypusAwayFromL (sc sc_val sc_det conj_scalar_mul₂ sc_comm sc_map openKernel_conj fz_tw)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.v (lift_GL eq_one_of_pow_eq_one_of_residue_eq_one rep_of)
open TotallyRealModularity.H.x (StK ek_eq_one_of_Away_of_mem_Ine)
noncomputable section
namespace TotallyRealModularity.H.qf

lemma cj2 {k : Type} [Field k] {c : k} (c0 : c ≠ 0) (y : k) : ∃ X : GL (Fin 2) k, ∀ x : GL (Fin 2) k, x.val 1 0 = 0 → x.val 0 0 = 1 →
    (X * x * X⁻¹).val 1 0 = 0 ∧ (X * x * X⁻¹).val 0 0 = 1 ∧ (X * x * X⁻¹).val 0 1 = c⁻¹ * (x.val 0 1 + y * (x.val 1 1 - 1)) ∧
      (X * x * X⁻¹).val 1 1 = x.val 1 1 := by
  let X : GL (Fin 2) k := ⟨!![c⁻¹, c⁻¹ * y; 0, 1], !![c, -y; 0, 1], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [c0], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [c0]⟩
  refine ⟨X, fun x a b => ?_⟩
  have e : (X * x * X⁻¹).val = !![c⁻¹, c⁻¹ * y; 0, 1] * x.val * !![c, -y; 0, 1] := rfl
  have ex : x.val = !![1, x.val 0 1; 0, x.val 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
  generalize x.val 0 1 = p at ex ⊢
  generalize x.val 1 1 = q at ex ⊢
  rw [e, ex, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [c0]
  field_simp
  ring

variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ τ : G} {A : Rep 2 (kl l)}

theorem exists_lift_conj_twist_inertia_pow_eq_one (K : TameTaylorWilesSystems.Away l F P) (h5 : 5 ≤ l) (hφ : IsFrob F P φ) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hA : IsOpenKernelHom (loc F P) A)
    (hq : ∀ g ∈ loc F P, ek l g ^ 2 = 1)
    (tri : ∀ g ∈ loc F P, (A g).val 1 0 = 0 ∧ ek l g * (A g).val 1 1 = (A g).val 0 0) {g₀ : G} (m₀ : g₀ ∈ Ine P ⊓ Gal F)
    (n₁ : (A g₀).val 0 0 = 1) (n₂ : (A g₀).val 0 1 ≠ 0) :
    ∃ (δ : G → (kl l)ˣ) (Y : GL (Fin 2) (kl l)) (σ : Rep 2 (Ol l)), IsOpenKernelHom (loc F P) δ ∧ (∀ g ∈ loc F P, (δ g : kl l) * (A g).val 0 0 = 1) ∧
      IsRep (loc F P) σ ∧ (∀ g ∈ loc F P, red σ g = Y * (sc (δ g) * A g) * Y⁻¹) ∧
      ∀ g ∈ Ine P ⊓ Gal F, σ g ^ l = 1 ∧ (σ g).val.det = 1 := by
  classical
  obtain ⟨hh, N, fN, hN⟩ := id hA
  have dd : ∀ g ∈ loc F P, (A g).val 0 0 * (A g).val 1 1 ≠ 0 := fun g hg => by
    have := TotallyRealModularity.H.x.det_val_ne_zero₃ (A g)
    rwa [Matrix.det_fin_two, (tri g hg).1, mul_zero, sub_zero] at this
  have n0 : ∀ g ∈ loc F P, (A g).val 0 0 ≠ 0 := fun g hg => left_ne_zero_of_mul (dd g hg)
  have m0 : ∀ x ∈ loc F P, ∀ y ∈ loc F P, (A (x * y)).val 0 0 = (A x).val 0 0 * (A y).val 0 0 := fun x hx y hy => by
    simp [hh x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, (tri y hy).1]
  let δ : G → (kl l)ˣ := fun g => if z : g ∈ loc F P then (Units.mk0 _ (n0 g z))⁻¹ else 1
  have δv : ∀ g ∈ loc F P, (δ g : kl l) * (A g).val 0 0 = 1 := fun g hg => by
    simp [δ, hg, n0 g hg]
  have δ1 : ∀ g ∈ loc F P, A g = 1 → δ g = 1 := fun g hg z => Units.ext (by
    simpa [z] using δv g hg)
  have hδ : IsOpenKernelHom (loc F P) δ := ⟨fun x hx y hy => Units.ext (by
      have a := δv x hx
      have b := δv y hy
      have c := δv _ (mul_mem hx hy)
      rw [m0 x hx y hy] at c
      rw [Units.val_mul]
      have n := mul_ne_zero (n0 x hx) (n0 y hy)
      refine mul_right_cancel₀ n ?_
      linear_combination c - (δ y : kl l) * (A y).val 0 0 * a - b),
    N, fN, fun g hg => δ1 g hg.1 (hN g hg)⟩
  obtain ⟨s, hsd⟩ : ∃ s : Rep 2 (kl l), ∀ g, s g = sc (δ g) * A g := ⟨_, fun _ => rfl⟩
  have hs : IsOpenKernelHom (loc F P) s := by
    have := fz_tw hδ hA
    rwa [show (fun g => sc (δ g) * A g) = s from funext fun g => (hsd g).symm] at this
  have E : ∀ g ∈ loc F P, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1 ∧ ek l g * (s g).val 1 1 = 1 := fun g hg => by
    rw [hsd, sc_val, sc_val, sc_val, (tri g hg).1, mul_zero, δv g hg]
    refine ⟨rfl, rfl, ?_⟩
    linear_combination (δ g : kl l) * (tri g hg).2 + δv g hg
  have hd : ∀ g ∈ loc F P, (s g).val 1 1 = 1 ∨ (s g).val 1 1 = -1 := fun g hg => by
    refine mul_self_eq_one_iff.1 ?_
    have a := (E g hg).2.2
    have q := hq g hg
    linear_combination (-((s g).val 1 1 ^ 2)) * q + (ek l g * (s g).val 1 1 + 1) * a
  have hI : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 1 = 1 := fun g hg => by
    have := (E g (ile hg)).2.2
    rwa [ek_eq_one_of_Away_of_mem_Ine K hg, one_mul] at this
  have δg : δ g₀ = 1 := Units.ext (by
    have a := δv g₀ (ile m₀)
    rw [n₁, mul_one] at a
    exact a)
  have c0 : (s τ).val 0 1 ≠ 0 := fun z => by
    obtain ⟨n, hn⟩ := lineI hτ hs (fun g hg => ⟨(E g (ile hg)).1, (E g (ile hg)).2.1, hI g hg⟩) g₀ m₀
    rw [z, mul_zero, hsd, sc_val, δg, Units.val_one, one_mul] at hn
    exact n₂ hn
  have two : (2 : kl l) ≠ 0 := TotallyRealModularity.H.x.two_ne h5
  obtain ⟨Y, hY⟩ := cj2 c0 (if (s φ).val 1 1 = 1 then 0 else (s φ).val 0 1 / 2)
  obtain ⟨s₂, h₂⟩ : ∃ s₂ : Rep 2 (kl l), ∀ g, s₂ g = Y * s g * Y⁻¹ := ⟨_, fun _ => rfl⟩
  have hz₂ : IsOpenKernelHom (loc F P) s₂ := by
    have := openKernel_conj Y hs
    rwa [show cj Y s = s₂ from funext fun g => (h₂ g).symm] at this
  have F₂ := fun g (hg : g ∈ loc F P) => h₂ g ▸ hY (s g) (E g hg).1 (E g hg).2.1
  have hφm := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  have m11 : ∀ x ∈ loc F P, ∀ y ∈ loc F P, (s (x * y)).val 1 1 = (s x).val 1 1 * (s y).val 1 1 := fun x hx y hy => by
    rw [hs.1 x hx y hy]
    exact (mul_entries_upperTriangular (E y hy).1 (E x hx).2.1 (E x hx).1).2
  have hc : (s₂ φ).val 0 1 = 0 ∨ ∀ g ∈ loc F P, (s₂ g).val 1 1 = 1 := by
    by_cases cd : (s φ).val 1 1 = 1
    · refine .inr fun g hg => ?_
      rw [(F₂ g hg).2.2.2]
      obtain ⟨N₂, f₂, hN₂⟩ := hs.2
      obtain ⟨a, σ, u, h1, h2, h3, rfl⟩ := exists_eq_inertia_mul_pow_mul K.1 K.2.1 hφ N₂ f₂ g hg
      have pw : ∀ a : ℕ, (s (φ ^ a)).val 1 1 = 1 := fun a => by
        induction a with
        | zero =>
          rw [pow_zero, AutomorphyLiftingStatement.IsHom.one hs.1]; simp
        | succ a ih => rw [pow_succ, m11 _ (pow_mem hφm a) _ hφm, ih, cd, one_mul]
      rw [m11 _ (mul_mem (ile h1) (pow_mem hφm a)) _ h2, m11 _ (ile h1) _ (pow_mem hφm a), hI σ h1, pw, hN₂ u ⟨h2, h3⟩]
      simp
    · refine .inl ?_
      have e := (hd φ hφm).resolve_left cd
      rw [(F₂ φ hφm).2.2.1, if_neg cd, e]
      field_simp
      ring
  obtain ⟨σ, r1, r2, r3⟩ := exists_lift_inertia_pow_eq_one K hφ hτ hz₂ (fun g hg => ⟨(F₂ g hg).1, (F₂ g hg).2.1⟩)
    (fun g hg => by rw [(F₂ g hg).2.2.2]; exact hd g hg) (fun g hg => by rw [(F₂ g (ile hg)).2.2.2]; exact hI g hg)
    (by omega) (by rw [(F₂ τ (ile hτ.1)).2.2.1, hI τ hτ.1, sub_self, mul_zero, add_zero, inv_mul_cancel₀ c0]) hc
  exact ⟨δ, Y, σ, hδ, δv, r1, fun g hg => by rw [r2 g hg, h₂, hsd], r3⟩

variable {w : G → (Ol l)ˣ} {ρb : Rep 2 (kl l)}

theorem exists_localLift_of_steinberg (h : TotallyRealModularity.Q.TeichmullerResidualLocalData w F P ρb) (hP : (l : Zb) ∉ P) (hq : ∀ g ∈ loc F P, ek l g ^ 2 = 1) (St : StK F P ρb) :
    ∃ σ, TotallyRealModularity.Q.IsTeichmullerDetLocalLift w F P ρb σ := by
  classical
  have K : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  have lp : l.Prime := Fact.out
  have := h.fF
  have := h.max
  obtain ⟨X, e, g₀, m₀, n₁, n₂⟩ := St
  obtain ⟨τ, hτ⟩ := exists_inertia_generator K
  have := nf F
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hA : IsOpenKernelHom (loc F P) (cj X ρb) := openKernel_conj X h.fz
  obtain ⟨δ, Y, σ₂, hδ, δv, r1, r2, r3⟩ := exists_lift_conj_twist_inertia_pow_eq_one K h.five hφ hτ hA hq e m₀ n₁ n₂
  obtain ⟨N, fN, hN⟩ := hδ.2
  obtain ⟨μ, hμ, tμ⟩ := TotallyRealModularity.H.r.teich (D := loc F P) (α := fun g => (((δ g)⁻¹ : (kl l)ˣ) : kl l)) (fun g _ => Units.ne_zero _)
    ⟨fun x hx y hy => by
      show (((δ (x * y))⁻¹ : (kl l)ˣ) : kl l) = (((δ x)⁻¹ : (kl l)ˣ) : kl l) * (((δ y)⁻¹ : (kl l)ˣ) : kl l)
      rw [hδ.1 x hx y hy, mul_inv, Units.val_mul], N, fN, fun g hg => by
      show (((δ g)⁻¹ : (kl l)ˣ) : kl l) = 1
      rw [hN g hg, inv_one, Units.val_one]⟩
  obtain ⟨C, hC⟩ := lift_GL (Y * X)⁻¹
  obtain ⟨N', fN', hN'⟩ := hμ.2
  have hp : IsRep (loc F P) fun g => sc (μ g) := rep_of ⟨fun x hx y hy => by
      show sc (μ (x * y)) = sc (μ x) * sc (μ y)
      rw [hμ.1 x hx y hy, map_mul], N', fN', fun g hg => by
      show sc (μ g) = 1
      rw [hN' g hg, map_one]⟩
  have hr := rep_mul hp r1 fun x _ y _ => (sc_comm (μ y) (σ₂ x)).symm
  obtain ⟨m, hm, hw⟩ := h.tch.ord
  have hx : ∀ g ∈ Ine P ⊓ Gal F, w g * μ g ^ 2 = 1 := fun g hg => by
    have hI := ile hg
    obtain ⟨n, cn, pn⟩ := (tμ g hI).1
    have wm : (w g : Ol l) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hw g hI]; simp
    have μn : (μ g : Ol l) ^ n = 1 := Subtype.ext (by simpa using pn)
    have ln : ¬ l ∣ n := fun d => by
      have := Nat.Coprime.eq_one_of_dvd cn.symm d
      exact lp.one_lt.ne' this
    refine Units.ext (eq_one_of_pow_eq_one_of_residue_eq_one (n := m * n) (fun c => (lp.dvd_mul.1 c).elim hm ln) ?_ ?_)
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, pow_mul, wm, one_pow, one_mul, ← pow_mul, mul_comm 2, mul_comm m,
        mul_assoc, pow_mul, μn, one_pow]
    · have hd := h.det g hI
      have tri : (cj X ρb g).val 1 0 = 0 ∧ ek l g * (cj X ρb g).val 1 1 = (cj X ρb g).val 0 0 := e g hI
      have dt : (ρb g).val.det = (cj X ρb g).val 0 0 * (cj X ρb g).val 1 1 := by
        have : (ρb g).val.det = (cj X ρb g).val.det := (Matrix.det_units_conj X _).symm
        rw [this, Matrix.det_fin_two, tri.1, mul_zero, sub_zero]
      have b := tri.2
      rw [ek_eq_one_of_Away_of_mem_Ine K hg, one_mul] at b
      rw [TotallyRealModularity.Q.eK, ek_eq_one_of_Away_of_mem_Ine K hg, one_mul, dt, b] at hd
      have a := δv g hI
      have t := (tμ g hI).2
      rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, t]
      have u1 : (((δ g)⁻¹ : (kl l)ˣ) : kl l) = (cj X ρb g).val 0 0 := by
        refine Units.inv_eq_of_mul_eq_one_right a
      rw [u1]
      linear_combination hd
  have hdet : ∀ g, (cj C (fun g => sc (μ g) * σ₂ g) g).val.det = (sc (μ g) * σ₂ g).val.det := fun g =>
    Matrix.det_units_conj C _
  refine ⟨cj C fun g => sc (μ g) * σ₂ g, ⟨isRep_conjRep₂ hr C, fun g hg => ?_⟩, fun g hg => ?_, fun c => absurd c hP,
    fun _ => ⟨2 * m * l, ?_, fun g hg => ?_⟩⟩
  · have u : Units.map (residue (Ol l)).toMonoidHom (μ g) * δ g = 1 := Units.ext (by
      rw [Units.val_mul, Units.coe_map]
      show residue (Ol l) (μ g : Ol l) * _ = _
      rw [(tμ g hg).2]
      simp)
    have a : map (residue (Ol l)) (sc (μ g)) * sc (δ g) = 1 := by
      rw [sc_map, ← map_mul, u, map_one]
    have r4 : red (fun g => sc (μ g) * σ₂ g) g = map (residue (Ol l)) (sc (μ g)) * (Y * (sc (δ g) * cj X ρb g) * Y⁻¹) := by
      show map (residue (Ol l)) (sc (μ g) * σ₂ g) = _
      rw [map_mul]
      congr 1
      exact r2 g hg
    rw [TotallyRealModularity.H.v.reduction_conj₂, hC, r4, conj_scalar_mul₂, ← mul_assoc (map (residue (Ol l)) (sc (μ g))), a, one_mul]
    show (Y * X)⁻¹ * (Y * (X * ρb g * X⁻¹) * Y⁻¹) * ((Y * X)⁻¹)⁻¹ = ρb g
    group
  · have e4 : (gen (cj C fun g => sc (μ g) * σ₂ g) g).val.det =
        (((cj C (fun g => sc (μ g) * σ₂ g) g).val.det : Ol l) : Ql l) := ((algebraMap (Ol l) (Ql l)).map_det _).symm
    rw [e4, hdet, sc_det, (r3 g hg).2, mul_one, TotallyRealModularity.Q.eQ, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia h.max hP hg.1, one_mul]
    have e3 := congrArg (fun x : (Ol l)ˣ => ((x : Ol l) : Ql l)) (hx g hg)
    simpa using e3
  · have := lp.pos
    have : 0 < m := Nat.pos_of_ne_zero fun z => hm (z ▸ dvd_zero l)
    positivity
  · show (C * (sc (μ g) * σ₂ g) * C⁻¹) ^ (2 * m * l) = 1
    have c : Commute (sc (μ g)) (σ₂ g) := sc_comm _ _
    have e1 : μ g ^ (2 * m) = 1 := by
      have a : w g ^ m * (μ g ^ 2) ^ m = 1 := by rw [← mul_pow, hx g hg, one_pow]
      rwa [hw g (ile hg), one_mul, ← pow_mul] at a
    rw [_root_.conj_pow, c.mul_pow, ← map_pow, pow_mul (μ g), e1, one_pow, map_one, one_mul, mul_comm (2 * m), pow_mul, (r3 g hg).1,
      one_pow]
    simp

end TotallyRealModularity.H.qf

namespace TotallyRealModularity.Q
theorem localPointsFiniteInertiaImplication_holds : LocalPointsFiniteInertiaImplication := by
  intro hMin l _ w F P ρb h hP hT
  have K : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  rcases hT with ⟨e, hle, he⟩ | hq
  · exact TotallyRealModularity.H.x.caseA hMin h hP hle he
  rcases TotallyRealModularity.H.x.inertia_prime_to_l_or_steinberg h.five K h.fz with ⟨e, hle, he⟩ | c
  · exact TotallyRealModularity.H.x.caseA hMin h hP hle he
  · refine TotallyRealModularity.H.qf.exists_localLift_of_steinberg h hP (fun g hg => ?_) c
    have := TotallyRealModularity.H.v.eb_sq_eq_one_of_Away K hq g hg
    rw [TotallyRealModularity.G.ek, TotallyRealModularity.H.r.natCast_val_eq_zmodEmbedding, ← map_pow, this, map_one]
end TotallyRealModularity.Q

namespace TotallyRealModularity.H
theorem localPointsFiniteInertia_implication : TotallyRealModularity.Q.LocalPointsFiniteInertiaImplication := TotallyRealModularity.Q.localPointsFiniteInertiaImplication_holds
end TotallyRealModularity.H
end
end
