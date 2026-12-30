import Mathlib
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
abbrev Z : Type := integralClosure ℤ ℂ
variable {p : ℕ} {k : Type} [Field k] [CharP k p]
def IsRootOfUnity (x : k) : Prop := ∃ n, 0 < n ∧ x ^ n = 1
def IsPrimeToPRootOfUnity (p : ℕ) (z : Z) : Prop := ∃ m, 0 < m ∧ ¬ p ∣ m ∧ z ^ m = 1

lemma IsPrimeToPRootOfUnity.mul (hp : p.Prime) {z w : Z} (hz : IsPrimeToPRootOfUnity p z) (hw : IsPrimeToPRootOfUnity p w) : IsPrimeToPRootOfUnity p (z * w) := by
  obtain ⟨m, h0, h1, h2⟩ := hz
  obtain ⟨m', h0', h1', h2'⟩ := hw
  refine ⟨m * m', Nat.mul_pos h0 h0', fun h => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact h1 h
    · exact h1' h
  · rw [mul_pow, pow_mul, h2, one_pow, one_mul, mul_comm, pow_mul, h2', one_pow]

lemma primeToP_rootOfUnity_reduction_inj (hp : p.Prime) (red : Z →+* k) {z w : Z} (hz : IsPrimeToPRootOfUnity p z) (hw : IsPrimeToPRootOfUnity p w) (h : red z = red w) : z = w := by
  obtain ⟨m, h0, h1, h2⟩ := hz
  obtain ⟨m', h0', h1', h2'⟩ := hw
  by_contra hne
  have hM : ¬ p ∣ m * m' := fun h => by
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact h1 h
    · exact h1' h
  have hM0 : 0 < m * m' := Nat.mul_pos h0 h0'
  have e1 : z ^ (m * m') = 1 := by rw [pow_mul, h2, one_pow]
  have e2 : w ^ (m * m') = 1 := by rw [mul_comm, pow_mul, h2', one_pow]
  have key := geom_sum₂_mul z w (m * m')
  rw [e1, e2, sub_self] at key
  have hs : (∑ i ∈ Finset.range (m * m'), z ^ i * w ^ (m * m' - 1 - i)) = 0 :=
    (mul_eq_zero.1 key).resolve_right (sub_ne_zero.2 hne)
  have hr := congrArg red hs
  simp only [map_sum, map_mul, map_pow, map_zero, h] at hr
  have hc : ∀ i ∈ Finset.range (m * m'), red w ^ i * red w ^ (m * m' - 1 - i) = red w ^ (m * m' - 1) := by
    intro i hi
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hi
    omega
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hr
  have hw0 : red w ≠ 0 := by
    intro h0
    have : red w ^ (m * m') = 1 := by rw [← map_pow, e2, map_one]
    rw [h0, zero_pow hM0.ne'] at this
    exact zero_ne_one this
  rcases mul_eq_zero.1 hr with h3 | h3
  · exact hM ((CharP.cast_eq_zero_iff k p _).1 h3)
  · exact pow_ne_zero _ hw0 h3

lemma rootOfUnity_exists_order_not_dvd (hp : p.Prime) {x : k} (hx : IsRootOfUnity x) : ∃ m, 0 < m ∧ ¬ p ∣ m ∧ x ^ m = 1 := by
  obtain ⟨n, h0, h1⟩ := hx
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0.ne' p hp.ne_one
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨m, Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero p)), hm, ?_⟩
  have e : (x ^ m - 1) ^ (p ^ a) = 0 := by
    rw [sub_pow_char_pow, ← pow_mul, mul_comm, h1, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 e)

lemma rootOfUnity_exists_teichmuller_lift (hp : p.Prime) (red : Z →+* k) {x : k} (hx : IsRootOfUnity x) : ∃ w : Z, IsPrimeToPRootOfUnity p w ∧ red w = x := by
  obtain ⟨m, h0, h1, h2⟩ := rootOfUnity_exists_order_not_dvd hp hx
  have hz := Complex.isPrimitiveRoot_exp m h0.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m) with hζ
  have hi : IsIntegral ℤ ζ := IsIntegral.of_pow h0 (by rw [hz.pow_eq_one]; exact isIntegral_one)
  let z : Z := ⟨ζ, hi⟩
  have hzm : z ^ m = 1 := Subtype.ext (by simpa [z] using hz.pow_eq_one)
  have hpr : ∀ i, IsPrimeToPRootOfUnity p (z ^ i) := fun i => ⟨m, h0, h1, by rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]⟩
  have hprim : IsPrimitiveRoot (red z) m := by
    refine ⟨by rw [← map_pow, hzm, map_one], fun l hl => ?_⟩
    have : z ^ l = 1 := primeToP_rootOfUnity_reduction_inj hp red (hpr l) ⟨1, one_pos, fun h => hp.one_lt.ne' (Nat.dvd_one.1 h), pow_one _⟩ (by rw [map_pow, hl, map_one])
    have h3 : ζ ^ l = 1 := by simpa [z] using congrArg Subtype.val this
    exact hz.dvd_of_pow_eq_one l h3
  have : NeZero m := ⟨h0.ne'⟩
  obtain ⟨i, -, hi'⟩ := hprim.eq_pow_of_pow_eq_one h2
  exact ⟨z ^ i, hpr i, by rw [map_pow, hi']⟩

theorem teich (hp : p.Prime) (red : Z →+* k) : ∃ T : k → Z, (∀ x, IsRootOfUnity x → IsPrimeToPRootOfUnity p (T x) ∧ red (T x) = x) ∧
    ∀ x y, IsRootOfUnity x → IsRootOfUnity y → T (x * y) = T x * T y := by
  classical
  let T : k → Z := fun x => if h : IsRootOfUnity x then (rootOfUnity_exists_teichmuller_lift hp red h).choose else 0
  have hT : ∀ x, IsRootOfUnity x → IsPrimeToPRootOfUnity p (T x) ∧ red (T x) = x := by
    intro x hx
    simp only [T, dif_pos hx]
    exact (rootOfUnity_exists_teichmuller_lift hp red hx).choose_spec
  refine ⟨T, hT, fun x y hx hy => ?_⟩
  have hxy : IsRootOfUnity (x * y) := by
    obtain ⟨n, h0, h1⟩ := hx
    obtain ⟨m, h0', h1'⟩ := hy
    exact ⟨n * m, Nat.mul_pos h0 h0', by rw [mul_pow, pow_mul, h1, one_pow, one_mul, mul_comm, pow_mul, h1', one_pow]⟩
  exact primeToP_rootOfUnity_reduction_inj hp red (hT _ hxy).1 ((hT _ hx).1.mul hp (hT _ hy).1) (by rw [(hT _ hxy).2, map_mul, (hT _ hx).2, (hT _ hy).2])

lemma trace_int (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (hn : 0 < n) (h : A ^ n = 1) : IsIntegral ℤ A.trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ hμ => ?_
  have h1 : μ ∈ spectrum ℂ A := Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hμ)
  have h2 := spectrum.pow_mem_pow A n h1
  rw [h, spectrum.one_eq, Set.mem_singleton_iff] at h2
  exact IsIntegral.of_pow hn (by rw [h2]; exact isIntegral_one)
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
open scoped commutatorElement
noncomputable section
namespace SolubleTowers.TeichmullerLifts
abbrev M2 (R : Type) [CommRing R] : Type := Matrix (Fin 2) (Fin 2) R
abbrev G2 (R : Type) [CommRing R] : Type := GL (Fin 2) R

lemma exN {Γ : Type} [Group Γ] (hs : Group.IsSolvable Γ) (Y : Subgroup Γ) (h : ¬ (⊤ : Subgroup Γ) ≤ Y) :
    ∃ N : Subgroup Γ, N.Normal ∧ ¬ N ≤ Y ∧ ∀ a ∈ N, ∀ b ∈ N, a * b * a⁻¹ * b⁻¹ ∈ Y := by
  classical
  have hex : ∃ n, derivedSeries Γ n ≤ Y := by
    obtain ⟨n, hn⟩ := hs.solvable
    exact ⟨n, by rw [hn]; exact bot_le⟩
  have hm := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (H := hex) (m := m)
  rcases hn : Nat.find hex with _ | m
  · rw [hn] at hm
    exact absurd (by simpa using hm) h
  · refine ⟨derivedSeries Γ m, derivedSeries_normal Γ m, hmin m (by omega), fun a ha b hb => ?_⟩
    rw [hn] at hm
    exact hm (Subgroup.commutator_mem_commutator ha hb)

variable {k : Type} [Field k]

lemma gl2_inv_val_eq_adjugate (w : G2 k) : (w⁻¹ : G2 k).val = (w.val.det)⁻¹ • !![w.val 1 1, -w.val 0 1; -w.val 1 0, w.val 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']

lemma det_ne (w : G2 k) : w.val.det ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det _).1 w.isUnit
  exact this.ne_zero

def cj (P : G2 k) : G2 k →* G2 k := (MulAut.conj P⁻¹).toMonoidHom
lemma gl2_conj_val (P w : G2 k) : (cj P w).val = (P⁻¹ : G2 k).val * w.val * P.val := by
  simp [cj, Units.val_mul]
lemma gl2_conj_trace (P w : G2 k) : (cj P w).val.trace = w.val.trace := by
  rw [gl2_conj_val, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
lemma gl2_conj_det (P w : G2 k) : (cj P w).val.det = w.val.det := by
  rw [gl2_conj_val, Matrix.det_mul, Matrix.det_mul, mul_comm (det _), mul_assoc, ← Matrix.det_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.det_one, mul_one]
lemma gl2_conj_eq_one_iff (P w : G2 k) : cj P w = 1 ↔ w = 1 := by
  simp only [cj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · intro h
    have e : w = P * (P⁻¹ * w * P) * P⁻¹ := by group
    rw [e, h]; group
  · rintro rfl; group

lemma exCol (v : Fin 2 → k) (hv : v ≠ 0) : ∃ P : G2 k, P.val *ᵥ ![1, 0] = v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h => hv (funext fun i => by fin_cases i <;> simp [h0, h])
    refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0, 1; v 1, 0] (by simp [Matrix.det_fin_two, h1]), funext fun i => ?_⟩
    fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0, 0; v 1, 1] (by simp [Matrix.det_fin_two, h0]), funext fun i => ?_⟩
    fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma exEig [IsAlgClosed k] (t : M2 k) : ∃ (a : k) (v : Fin 2 → k), v ≠ 0 ∧ t *ᵥ v = a • v := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root t.charpoly (by
    rw [Matrix.charpoly_degree_eq_dim]; simp)
  have hd : (a • (1 : M2 k) - t).det = 0 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at ha
    rw [← ha]; congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ⟨a, v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact (sub_eq_zero.1 h).symm

lemma tri [IsAlgClosed k] (t : G2 k) : ∃ (P : G2 k) (a b d : k), (cj P t).val = !![a, b; 0, d] ∧ (a = d ∨ b = 0) := by
  obtain ⟨a, v, hv, he⟩ := exEig t.val
  obtain ⟨P, hP⟩ := exCol v hv
  have hc : (cj P t).val *ᵥ ![1, 0] = a • ![1, 0] := by
    rw [gl2_conj_val, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, he, Matrix.mulVec_smul, ← hP, Matrix.mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have h0 : (cj P t).val 0 0 = a := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
  have h1 : (cj P t).val 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
  set b := (cj P t).val 0 1 with hb
  set d := (cj P t).val 1 1 with hd
  have hM : (cj P t).val = !![a, b; 0, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hb, hd]
  by_cases hab : a = d ∨ b = 0
  · exact ⟨P, a, b, d, hM, hab⟩
  · push Not at hab
    have hda : d - a ≠ 0 := sub_ne_zero.2 hab.1.symm
    let U : G2 k := GeneralLinearGroup.mkOfDetNeZero !![1, b / (d - a); 0, 1] (by simp [Matrix.det_fin_two])
    have hU : (U⁻¹ : G2 k).val = !![1, -(b / (d - a)); 0, 1] := by
      rw [gl2_inv_val_eq_adjugate]; simp [U, GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
    refine ⟨P * U, a, 0, d, ?_, Or.inr rfl⟩
    have e : cj (P * U) t = cj U (cj P t) := by simp [cj, mul_assoc]
    rw [e, gl2_conj_val, hM, hU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
section ring
variable {R S : Type} [CommRing R] [CommRing S]
def qi (ι : R) : M2 R := !![ι, 0; 0, -ι]
def qj : M2 R := !![0, -1; 1, 0]
def qk (ι : R) : M2 R := !![0, -ι; -ι, 0]
def QuaternionGroupMatrices (ι : R) : Set (M2 R) := {m | m = 1 ∨ m = -1 ∨ m = qi ι ∨ m = -qi ι ∨ m = qj ∨ m = -qj ∨ m = qk ι ∨ m = -qk ι}

section rel
variable {ι : R} (h : ι * ι = -1)
include h
lemma ii : qi ι * qi ι = -1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi, Matrix.mul_apply, Fin.sum_univ_two, h]
lemma jj : (qj : M2 R) * qj = -1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qj, Matrix.mul_apply, Fin.sum_univ_two]
lemma kk : qk ι * qk ι = -1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qk, Matrix.mul_apply, Fin.sum_univ_two, h]
lemma ij : qi ι * qj = qk ι := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi, qj, qk, Matrix.mul_apply, Fin.sum_univ_two]
lemma ji : qj * qi ι = -qk ι := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi, qj, qk, Matrix.mul_apply, Fin.sum_univ_two]
lemma ik : qi ι * qk ι = -qj := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi, qj, qk, Matrix.mul_apply, Fin.sum_univ_two, h]
lemma ki : qk ι * qi ι = qj := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi, qj, qk, Matrix.mul_apply, Fin.sum_univ_two, h]
lemma jk : qj * qk ι = qi ι := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi, qj, qk, Matrix.mul_apply, Fin.sum_univ_two]
lemma kj : qk ι * qj = -qi ι := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi, qj, qk, Matrix.mul_apply, Fin.sum_univ_two]

lemma EQ_mul {a b : M2 R} (ha : a ∈ QuaternionGroupMatrices ι) (hb : b ∈ QuaternionGroupMatrices ι) : a * b ∈ QuaternionGroupMatrices ι := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [QuaternionGroupMatrices, ii h, jj h, kk h, ij h, ji h, ik h, ki h, jk h, kj h]

lemma EQ_inv {a : M2 R} (ha : a ∈ QuaternionGroupMatrices ι) : ∃ b ∈ QuaternionGroupMatrices ι, a * b = 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [QuaternionGroupMatrices], by simp⟩
  · exact ⟨-1, by simp [QuaternionGroupMatrices], by simp⟩
  · exact ⟨-qi ι, by simp [QuaternionGroupMatrices], by simp [ii h]⟩
  · exact ⟨qi ι, by simp [QuaternionGroupMatrices], by simp [ii h]⟩
  · exact ⟨-qj, by simp [QuaternionGroupMatrices], by simp [jj h]⟩
  · exact ⟨qj, by simp [QuaternionGroupMatrices], by simp [jj h]⟩
  · exact ⟨-qk ι, by simp [QuaternionGroupMatrices], by simp [kk h]⟩
  · exact ⟨qk ι, by simp [QuaternionGroupMatrices], by simp [kk h]⟩
end rel

lemma mapMatrix_quaternionI (f : R →+* S) (ι : R) : f.mapMatrix (qi ι) = qi (f ι) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qi]
lemma mapMatrix_quaternionJ (f : R →+* S) : f.mapMatrix (qj : M2 R) = qj := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qj]
lemma mapMatrix_quaternionK (f : R →+* S) (ι : R) : f.mapMatrix (qk ι) = qk (f ι) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [qk]

lemma EQ_lift (f : R →+* S) (ι : R) {m : M2 S} (hm : m ∈ QuaternionGroupMatrices (f ι)) : ∃ a ∈ QuaternionGroupMatrices ι, f.mapMatrix a = m := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [QuaternionGroupMatrices], by simp⟩
  · exact ⟨-1, by simp [QuaternionGroupMatrices], by rw [map_neg, map_one]⟩
  · exact ⟨qi ι, by simp [QuaternionGroupMatrices], mapMatrix_quaternionI f ι⟩
  · exact ⟨-qi ι, by simp [QuaternionGroupMatrices], by rw [map_neg, mapMatrix_quaternionI]⟩
  · exact ⟨qj, by simp [QuaternionGroupMatrices], mapMatrix_quaternionJ f⟩
  · exact ⟨-qj, by simp [QuaternionGroupMatrices], by rw [map_neg, mapMatrix_quaternionJ]⟩
  · exact ⟨qk ι, by simp [QuaternionGroupMatrices], mapMatrix_quaternionK f ι⟩
  · exact ⟨-qk ι, by simp [QuaternionGroupMatrices], by rw [map_neg, mapMatrix_quaternionK]⟩

lemma EQ_ker [Nontrivial S] (f : R →+* S) (ι : R) (h2 : (1 : S) ≠ -1) {a : M2 R} (ha : a ∈ QuaternionGroupMatrices ι) (h : f.mapMatrix a = 1) : a = 1 := by
  have e00 := congrFun (congrFun h 0) 0
  have e11 := congrFun (congrFun h 1) 1
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (by simpa using e00.symm) h2
  · simp [qi] at e00 e11
    exact absurd (by linear_combination -e00 - e11) h2
  · simp [qi] at e00 e11
    exact absurd (by linear_combination -e00 - e11) h2
  · simp [qj] at e00
  · simp [qj] at e00
  · simp [qk] at e00
  · simp [qk] at e00

lemma EQ_inj [Nontrivial S] (f : R →+* S) {ι : R} (h : ι * ι = -1) (h2 : (1 : S) ≠ -1) {a b : M2 R} (ha : a ∈ QuaternionGroupMatrices ι) (hb : b ∈ QuaternionGroupMatrices ι)
    (e : f.mapMatrix a = f.mapMatrix b) : a = b := by
  obtain ⟨c, hc, hbc⟩ := EQ_inv h hb
  have h1 : a * c = 1 := EQ_ker f ι h2 (EQ_mul h ha hc) (by rw [map_mul, e, ← map_mul, hbc, map_one])
  have h3 : c * b = 1 := mul_eq_one_comm.1 hbc
  calc a = a * (c * b) := by rw [h3, mul_one]
    _ = b := by rw [← mul_assoc, h1, one_mul]
end ring

section field
variable {k : Type} [Field k]
lemma two_ne (h2 : (1 : k) ≠ -1) : (2 : k) ≠ 0 := fun h => h2 (by linear_combination h)
lemma iota_ne {ι : k} (h : ι * ι = -1) : ι ≠ 0 := by
  rintro rfl
  have : (1 : k) = 0 := by linear_combination h
  exact one_ne_zero this

lemma sq_cases {a c : k} (h : a * a = c * c) : a = c ∨ a = -c := by
  have : (a - c) * (a + c) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

lemma mem_quaternionGroupMatrices_of_comm_sign {ι : k} (h : ι * ι = -1) (h2 : (1 : k) ≠ -1) (v : M2 k) (hd : v.det = 1)
    (hε : v * qi ι = qi ι * v ∨ v * qi ι = -(qi ι * v)) (hδ : v * qj = qj * v ∨ v * qj = -(qj * v)) : v ∈ QuaternionGroupMatrices ι := by
  have t2 := two_ne h2
  have ti := iota_ne h
  rw [Matrix.det_fin_two] at hd
  have e2i : 2 * ι ≠ 0 := mul_ne_zero t2 ti
  have hv : v = !![v 0 0, v 0 1; v 1 0, v 1 1] := Matrix.eta_fin_two v
  set a := v 0 0
  set b := v 0 1
  set c := v 1 0
  set d := v 1 1
  have fin : ∀ {a' b' c' d' : k}, a = a' → b = b' → c = c' → d = d' → v = !![a', b'; c', d'] := by
    rintro _ _ _ _ rfl rfl rfl rfl; exact hv
  have one2 : (1 : M2 k) = !![1, 0; 0, 1] := Matrix.one_fin_two
  have E : ∀ x y, (2 * ι) * x = y → y = 0 → x = 0 := fun x y h1 h3 =>
    (mul_eq_zero.1 (h1.trans h3)).resolve_left e2i
  rcases hε with hε | hε <;> rcases hδ with hδ | hδ <;> rw [hv] at hε hδ
  all_goals
    have p00 := congrFun (congrFun hε 0) 0
    have p01 := congrFun (congrFun hε 0) 1
    have p10 := congrFun (congrFun hε 1) 0
    have p11 := congrFun (congrFun hε 1) 1
    have r00 := congrFun (congrFun hδ 0) 0
    have r01 := congrFun (congrFun hδ 0) 1
    have r10 := congrFun (congrFun hδ 1) 0
    have r11 := congrFun (congrFun hδ 1) 1
    simp [qi, qj, Matrix.mul_apply, Fin.sum_univ_two] at p00 p01 p10 p11 r00 r01 r10 r11
  · have b0 : b = 0 := E b _ rfl (by linear_combination -p01)
    have c0 : c = 0 := E c _ rfl (by linear_combination p10)
    have ad : a = d := r01
    rw [b0, c0, ← ad] at hd
    rcases sq_cases (a := a) (c := 1) (by linear_combination hd) with e | e
    · exact Or.inl (by rw [one2]; exact fin e b0 c0 (ad ▸ e))
    · exact Or.inr (Or.inl (by
        have : (-1 : M2 k) = !![-1, 0; 0, -1] := by rw [one2]; simp
        rw [this]; exact fin e (by simpa using b0) (by simpa using c0) (ad ▸ e)))
  · have b0 : b = 0 := E b _ rfl (by linear_combination -p01)
    have c0 : c = 0 := E c _ rfl (by linear_combination p10)
    have ad : d = -a := r01.symm
    rw [b0, c0, ad] at hd
    rcases sq_cases (a := a) (c := ι) (by linear_combination -hd - h) with e | e
    · exact Or.inr (Or.inr (Or.inl (fin e b0 c0 (by rw [ad, e]))))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      have : -qi ι = !![-ι, 0; 0, ι] := by ext i j; fin_cases i <;> fin_cases j <;> simp [qi]
      rw [this]; exact fin e b0 c0 (by rw [ad, e, neg_neg])
  · have a0 : a = 0 := E a _ rfl (by linear_combination p00)
    have d0 : d = 0 := E d _ rfl (by linear_combination -p11)
    have cb : c = -b := by linear_combination r00
    rw [a0, d0, cb] at hd
    rcases sq_cases (a := b) (c := 1) (by linear_combination hd) with e | e
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      have : (-qj : M2 k) = !![0, 1; -1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [qj]
      rw [this]; exact fin a0 e (by rw [cb, e]) d0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      exact fin a0 e (by rw [cb, e, neg_neg]) d0
  · have a0 : a = 0 := E a _ rfl (by linear_combination p00)
    have d0 : d = 0 := E d _ rfl (by linear_combination -p11)
    have cb : c = b := r00.symm
    rw [a0, d0, cb] at hd
    rcases sq_cases (a := b) (c := ι) (by linear_combination -hd - h) with e | e
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
      have : -qk ι = !![0, ι; ι, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [qk]
      rw [this]; exact fin a0 e (by rw [cb, e]) d0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      exact fin a0 e (by rw [cb, e]) d0
end field
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {G : Type} [Group G]
def Irr (r : G →* G2 k) : Prop := ∀ W : Submodule k (Fin 2 → k), (∀ σ, ∀ y ∈ W, (r σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤

lemma val_mul_eq_mul_cj (P w : G2 k) : w.val * P.val = P.val * (cj P w).val := by
  have hh : P.val * (P⁻¹ : G2 k).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [gl2_conj_val, ← mul_assoc, ← mul_assoc, hh, one_mul]

lemma irreducible_no_stable_line (r : G →* G2 k) (hI : Irr r) (P : G2 k) (h : ∀ g, (cj P (r g)).val 1 0 = 0) : False := by
  have hPi : ∀ y : Fin 2 → k, (P⁻¹ : G2 k).val *ᵥ (P.val *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  set v := P.val *ᵥ ![1, 0] with hv
  have inv : ∀ g, (r g).val *ᵥ v = (cj P (r g)).val 0 0 • v := fun g => by
    rw [hv, Matrix.mulVec_mulVec, val_mul_eq_mul_cj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h g]
  rcases hI (Submodule.span k {v}) (fun g y hy => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [Matrix.mulVec_smul, inv g]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))) with h0 | h1
  · have : v = 0 := by simpa [h0] using Submodule.mem_span_singleton_self (R := k) v
    have e := hPi ![1, 0]
    rw [← hv, this, Matrix.mulVec_zero] at e
    simpa using congrFun e 0
  · have hm : P.val *ᵥ ![0, 1] ∈ Submodule.span k {v} := by rw [h1]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    have e := congrArg (fun y => (P⁻¹ : G2 k).val *ᵥ y) hc
    simp only [Matrix.mulVec_smul, hv, hPi] at e
    simpa using congrFun e 1

def DiagonalSubgroup (k : Type) [Field k] : Subgroup (G2 k) where
  carrier := {w | w.val 0 1 = 0 ∧ w.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    have e := gl2_inv_val_eq_adjugate a
    show (a⁻¹ : G2 k).val 0 1 = 0 ∧ (a⁻¹ : G2 k).val 1 0 = 0
    rw [e]
    simp [h1, h2]

lemma entEq {a b : k} (hb : b ≠ 0) {u t : M2 k} (hc : t * !![a, b; 0, a] = !![a, b; 0, a] * t)
    (hu : t * u = u * !![a, b; 0, a]) : u 1 0 = 0 := by
  have c0 := congrFun (congrFun hc 0) 0
  have u0 := congrFun (congrFun hu 1) 0
  have u1 := congrFun (congrFun hu 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at c0 u0 u1
  have t10 : t 1 0 = 0 := by
    have : b * t 1 0 = 0 := by linear_combination -c0
    exact (mul_eq_zero.1 this).resolve_left hb
  rw [t10] at u0 u1
  by_contra hne
  have e : t 1 1 = a := by
    have : (t 1 1 - a) * u 1 0 = 0 := by linear_combination u0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  rw [e] at u1
  have : u 1 0 * b = 0 := by linear_combination -u1
  exact (mul_ne_zero hne hb) this

lemma entNe {a d : k} (had : a ≠ d) {u t : M2 k} (hdet : u.det ≠ 0) (hc : t * !![a, 0; 0, d] = !![a, 0; 0, d] * t)
    (hu : t * u = u * !![a, 0; 0, d]) : (u 0 1 = 0 ∧ u 1 0 = 0) ∨ (u 0 0 = 0 ∧ u 1 1 = 0) := by
  have c1 := congrFun (congrFun hc 0) 1
  have c2 := congrFun (congrFun hc 1) 0
  have u00 := congrFun (congrFun hu 0) 0
  have u01 := congrFun (congrFun hu 0) 1
  have u10 := congrFun (congrFun hu 1) 0
  have u11 := congrFun (congrFun hu 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at c1 c2 u00 u01 u10 u11
  have hs : a - d ≠ 0 := sub_ne_zero.2 had
  have t01 : t 0 1 = 0 := by
    have : (a - d) * t 0 1 = 0 := by linear_combination -c1
    exact (mul_eq_zero.1 this).resolve_left hs
  have t10 : t 1 0 = 0 := by
    have : (a - d) * t 1 0 = 0 := by linear_combination c2
    exact (mul_eq_zero.1 this).resolve_left hs
  rw [t01] at u00 u01
  rw [t10] at u10 u11
  have A : u 0 0 = 0 ∨ u 0 1 = 0 := by
    by_contra h
    push Not at h
    have h1 : t 0 0 = a := by
      have : (t 0 0 - a) * u 0 0 = 0 := by linear_combination u00
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h.1)
    have h2 : t 0 0 = d := by
      have : (t 0 0 - d) * u 0 1 = 0 := by linear_combination u01
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h.2)
    exact had (h1.symm.trans h2)
  have B : u 1 0 = 0 ∨ u 1 1 = 0 := by
    by_contra h
    push Not at h
    have h1 : t 1 1 = a := by
      have : (t 1 1 - a) * u 1 0 = 0 := by linear_combination u10
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h.1)
    have h2 : t 1 1 = d := by
      have : (t 1 1 - d) * u 1 1 = 0 := by linear_combination u11
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h.2)
    exact had (h1.symm.trans h2)
  rw [Matrix.det_fin_two] at hdet
  rcases A with A | A <;> rcases B with B | B
  · exact absurd (by simp [A, B]) hdet
  · exact Or.inr ⟨A, B⟩
  · exact Or.inl ⟨A, B⟩
  · exact absurd (by simp [A, B]) hdet

lemma case1 [IsAlgClosed k] (r : G →* G2 k) (hI : Irr r) (N : Subgroup G) (hN : N.Normal) (n : G) (hn : n ∈ N)
    (hs : ¬ ∃ c : k, (r n).val = c • 1) (hab : ∀ a ∈ N, ∀ b ∈ N, r a * r b = r b * r a) :
    ∃ (P : G2 k), (∀ g, ((cj P (r g)).val 0 1 = 0 ∧ (cj P (r g)).val 1 0 = 0) ∨ ((cj P (r g)).val 0 0 = 0 ∧ (cj P (r g)).val 1 1 = 0)) ∧
      (cj P (r n)).val 0 1 = 0 ∧ (cj P (r n)).val 1 0 = 0 ∧ (cj P (r n)).val 0 0 ≠ (cj P (r n)).val 1 1 := by
  obtain ⟨P, a, b, d, hM, hab'⟩ := tri (r n)
  have hns : ¬ (a = d ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    refine hs ⟨a, ?_⟩
    have e : (cj P (r n)).val = a • 1 := by
      rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have e2 := val_mul_eq_mul_cj P (r n)
    rw [e] at e2
    have : (r n).val * P.val * (P⁻¹ : G2 k).val = (a • 1 : M2 k) := by
      rw [e2, Matrix.mul_smul, mul_one, Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this
  have rel : ∀ g, (cj P (r (g * n * g⁻¹))).val * (cj P (r n)).val = (cj P (r n)).val * (cj P (r (g * n * g⁻¹))).val ∧
      (cj P (r (g * n * g⁻¹))).val * (cj P (r g)).val = (cj P (r g)).val * (cj P (r n)).val := fun g => by
    constructor
    · rw [← Units.val_mul, ← Units.val_mul, ← map_mul (cj P), ← map_mul (cj P), hab _ (hN.conj_mem n hn g) _ hn]
    · rw [← Units.val_mul, ← Units.val_mul, ← map_mul (cj P), ← map_mul (cj P), ← map_mul r, ← map_mul r]
      congr 3
      group
  by_cases had : a = d
  · subst had
    have hb : b ≠ 0 := fun h => hns ⟨rfl, h⟩
    exact (irreducible_no_stable_line r hI P fun g => by
      have := rel g
      rw [hM] at this
      exact entEq hb this.1 this.2).elim
  · have hb : b = 0 := hab'.resolve_left had
    subst hb
    refine ⟨P, fun g => ?_, by simp [hM], by simp [hM], by simpa [hM] using had⟩
    have := rel g
    rw [hM] at this
    exact entNe had (det_ne _) this.1 this.2
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {G : Type} [Group G] {p : ℕ} [CharP k p]

def IsInducedFromIndexTwo (p : ℕ) (rd : ℂ → k) (r : G →* G2 k) : Prop :=
  ∃ (H : Subgroup G) (χ : H →* ℂˣ) (s : G), H.index = 2 ∧ s ∉ H ∧ r.ker ≤ H ∧ (∀ h : H, r h = 1 → χ h = 1) ∧ (∀ h, ∃ n, ¬ p ∣ n ∧ χ h ^ n = 1) ∧
    (∃ (h : H) (hs : s * h * s⁻¹ ∈ H), χ ⟨_, hs⟩ ≠ χ h) ∧ (∀ g ∉ H, (r g).val.trace = 0 ∧ ∀ hg : g * g ∈ H, (r g).val.det = -rd (χ ⟨_, hg⟩)) ∧
    ∀ (h : H) (hs : s * h * s⁻¹ ∈ H), (r h).val.trace = rd (χ h) + rd (χ ⟨_, hs⟩) ∧ (r h).val.det = rd (χ h) * rd (χ ⟨_, hs⟩)

lemma T_one (hp : p.Prime) (red : Z →+* k) {T : k → Z} (h1 : ∀ x, IsRootOfUnity x → IsPrimeToPRootOfUnity p (T x) ∧ red (T x) = x) : T 1 = 1 := by
  have hr : IsRootOfUnity (1 : k) := ⟨1, one_pos, by simp⟩
  exact primeToP_rootOfUnity_reduction_inj hp red (h1 1 hr).1 ⟨1, one_pos, fun h => hp.one_lt.ne' (Nat.dvd_one.1 h), pow_one _⟩ (by rw [(h1 1 hr).2, map_one])

lemma diag_entry_eq_of_antidiagonal_intertwines (W U S : M2 k) (e : W * S = S * U) (h1 : W 0 1 = 0) (h2 : U 0 1 = 0) (s0 : S 0 0 = 0) (s1 : S 1 1 = 0)
    (hs : S 0 1 ≠ 0) : W 0 0 = U 1 1 := by
  have e1 := congrFun (congrFun e 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, s0, s1] at e1
  have : (W 0 0 - U 1 1) * S 0 1 = 0 := by linear_combination e1
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hs)

theorem isInducedFromIndexTwo_of_diagonal (hp : p.Prime) (red : Z →+* k) (rd : ℂ → k) (hrd : ∀ z : Z, rd z = red z) (r : G →* G2 k)
    (hfin : ∀ g, ∃ n, 0 < n ∧ r g ^ n = 1) (hI : Irr r) (P : G2 k) (n : G)
    (dich : ∀ g, ((cj P (r g)).val 0 1 = 0 ∧ (cj P (r g)).val 1 0 = 0) ∨ ((cj P (r g)).val 0 0 = 0 ∧ (cj P (r g)).val 1 1 = 0))
    (n1 : (cj P (r n)).val 0 1 = 0) (n2 : (cj P (r n)).val 1 0 = 0) (n3 : (cj P (r n)).val 0 0 ≠ (cj P (r n)).val 1 1) : IsInducedFromIndexTwo p rd r := by
  obtain ⟨T, hT, hTm⟩ := teich hp red
  have hT1 := T_one hp red hT
  set R : G →* G2 k := (cj P).comp r with hR
  have hRv : ∀ g, R g = cj P (r g) := fun _ => rfl
  simp only [← hRv] at dich n1 n2 n3
  let H : Subgroup G := (DiagonalSubgroup k).comap R
  have memH : ∀ g, g ∈ H ↔ (R g).val 0 1 = 0 ∧ (R g).val 1 0 = 0 := fun g => Iff.rfl
  have Rmul : ∀ g h, (R (g * h)).val = (R g).val * (R h).val := fun g h => by rw [map_mul, Units.val_mul]
  have hdet : ∀ g, (R g).val 0 0 * (R g).val 1 1 - (R g).val 0 1 * (R g).val 1 0 ≠ 0 := fun g => by
    have := det_ne (R g); rwa [Matrix.det_fin_two] at this
  let a : H →* k := { toFun := fun h => (R h).val 0 0, map_one' := by simp, map_mul' := fun x y => by
                        have := (memH _).1 x.2
                        simp [Rmul, Matrix.mul_apply, Fin.sum_univ_two, this.1] }
  let b : H →* k := { toFun := fun h => (R h).val 1 1, map_one' := by simp, map_mul' := fun x y => by
                        have := (memH _).1 x.2
                        simp [Rmul, Matrix.mul_apply, Fin.sum_univ_two, this.2] }
  have ha : ∀ h : H, a h = (R h).val 0 0 := fun _ => rfl
  have hb : ∀ h : H, b h = (R h).val 1 1 := fun _ => rfl
  have hRpow : ∀ g, ∃ m, 0 < m ∧ R g ^ m = 1 := fun g => by
    obtain ⟨m, h0, h1⟩ := hfin g
    exact ⟨m, h0, by rw [hR, MonoidHom.comp_apply, ← map_pow, h1, map_one]⟩
  have aRU : ∀ h : H, IsRootOfUnity (a h) := fun h => by
    obtain ⟨m, h0, h1⟩ := hRpow h
    refine ⟨m, h0, ?_⟩
    rw [← map_pow, ha]
    have : R ((h ^ m : H) : G) = 1 := by simpa using h1
    rw [this]; simp
  have bRU : ∀ h : H, IsRootOfUnity (b h) := fun h => by
    obtain ⟨m, h0, h1⟩ := hRpow h
    refine ⟨m, h0, ?_⟩
    rw [← map_pow, hb]
    have : R ((h ^ m : H) : G) = 1 := by simpa using h1
    rw [this]; simp
  let f : H →* ℂ := { toFun := fun h => ((T (a h) : Z) : ℂ), map_one' := by simp [hT1], map_mul' := fun x y => by
                        simp only [map_mul]; rw [hTm _ _ (aRU x) (aRU y)]; simp }
  let χ : H →* ℂˣ := f.toHomUnits
  have hχ : ∀ h, ((χ h : ℂˣ) : ℂ) = ((T (a h) : Z) : ℂ) := fun h => by simp [χ, f]
  have rdχ : ∀ h, rd (χ h : ℂˣ) = a h := fun h => by rw [hχ, hrd, (hT _ (aRU h)).2]
  obtain ⟨s, hs⟩ : ∃ s, s ∉ H := by
    by_contra hall
    push Not at hall
    exact irreducible_no_stable_line r hI P fun g => ((memH g).1 (hall g)).2
  have anti : ∀ g, g ∉ H → (R g).val 0 0 = 0 ∧ (R g).val 1 1 = 0 := fun g hg =>
    (dich g).resolve_left fun h => hg ((memH g).2 h)
  have hs0 := anti s hs
  have hsd := hdet s
  rw [hs0.1, zero_mul, zero_sub, neg_ne_zero] at hsd
  have hs1 : (R s).val 0 1 ≠ 0 := left_ne_zero_of_mul hsd
  have hs2 : (R s).val 1 0 ≠ 0 := right_ne_zero_of_mul hsd
  have hidx : H.index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨s, fun g => ?_⟩
    by_cases hg : g ∈ H
    · refine Or.inr ⟨hg, fun hgs => ?_⟩
      have h1 := (memH g).1 hg
      have h2 := ((memH _).1 hgs).1
      have h3 := hdet g
      rw [Rmul] at h2
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1, hs0.2, hs1] at h2
      exact h3 (by rw [h2, h1.1]; ring)
    · refine Or.inl ⟨(memH _).2 ?_, hg⟩
      have h1 := anti g hg
      rw [Rmul]
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2, hs0.1, hs0.2]
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have swap : ∀ (h : H) (hh : s * h * s⁻¹ ∈ H), a ⟨_, hh⟩ = b h := fun h hh => by
    have e : (R (s * h * s⁻¹)).val * (R s).val = (R s).val * (R h).val := by
      rw [← Rmul, ← Rmul]; congr 2; group
    exact diag_entry_eq_of_antidiagonal_intertwines _ _ _ e ((memH _).1 hh).1 ((memH _).1 h.2).1 hs0.1 hs0.2 hs1
  refine ⟨H, χ, s, hidx, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    have : r g = 1 := hg
    refine (memH g).2 ?_
    simp [hR, this]
  · intro h hh
    have e : a h = 1 := by simp [ha, hR, hh]
    exact Units.ext (by rw [hχ, e, hT1]; simp)
  · intro h
    obtain ⟨m, -, h1, h2⟩ := (hT _ (aRU h)).1
    refine ⟨m, h1, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hχ]
    have := congrArg Subtype.val h2
    simpa using this
  · have nH : n ∈ H := (memH n).2 ⟨n1, n2⟩
    refine ⟨⟨n, nH⟩, hnorm.conj_mem n nH s, fun e => n3 ?_⟩
    have e2 := congrArg (fun c : ℂˣ => rd c) e
    simp only [rdχ] at e2
    exact ((swap ⟨n, nH⟩ (hnorm.conj_mem n nH s)).symm.trans e2).symm
  · intro g hg
    have h1 := anti g hg
    refine ⟨by rw [← gl2_conj_trace P, ← hRv, Matrix.trace_fin_two, h1.1, h1.2, add_zero], fun hgg => ?_⟩
    rw [rdχ, ha, ← gl2_conj_det P, ← hRv, Matrix.det_fin_two, Rmul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2]
  · intro h hh
    rw [rdχ, rdχ, swap, ha, hb, ← gl2_conj_trace P, ← gl2_conj_det P, ← hRv, Matrix.trace_fin_two, Matrix.det_fin_two]
    have h4 := (memH _).1 h.2
    simp [h4.1, h4.2]
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {G : Type} [Group G]

lemma cj_val_mul_cj_val (P u v : G2 k) : (cj P u).val * (cj P v).val = (P⁻¹ : G2 k).val * (u.val * v.val) * P.val := by
  rw [← Units.val_mul, ← map_mul, gl2_conj_val, Units.val_mul]

lemma nf [IsAlgClosed k] {ι : k} (hι : ι * ι = -1) (h2 : (1 : k) ≠ -1) (x y : G2 k) (hxy : x.val * y.val = -(y.val * x.val)) :
    ∃ (P : G2 k) (ξ η : k), ξ ≠ 0 ∧ η ≠ 0 ∧ (cj P x).val = ξ • qi ι ∧ (cj P y).val = η • qj := by
  obtain ⟨P, a, b, d, hM, hab⟩ := tri x
  have hXY : (cj P x).val * (cj P y).val = -((cj P y).val * (cj P x).val) := by
    rw [cj_val_mul_cj_val, cj_val_mul_cj_val, hxy]; simp
  have hdY := det_ne (cj P y)
  have hdX := det_ne (cj P x)
  rw [hM] at hXY hdX
  rw [Matrix.det_fin_two] at hdY
  set Y := (cj P y).val with hYd
  have e00 := congrFun (congrFun hXY 0) 0
  have e10 := congrFun (congrFun hXY 1) 0
  have e11 := congrFun (congrFun hXY 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10 e11
  simp [Matrix.det_fin_two] at hdX
  have t2 := two_ne h2
  have y10 : Y 1 0 ≠ 0 := by
    intro h
    rw [h] at e00 hdY
    have : (2 * a) * Y 0 0 = 0 := by linear_combination e00
    have h0 : Y 0 0 = 0 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero t2 hdX.1)
    exact hdY (by rw [h0]; ring)
  have hd : d = -a := by
    have : (d + a) * Y 1 0 = 0 := by linear_combination e10
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right y10)
  have hb : b = 0 := by
    refine hab.resolve_left fun h => mul_ne_zero t2 hdX.1 ?_
    linear_combination h + hd
  subst hb hd
  have y00 : Y 0 0 = 0 := by
    have : (2 * a) * Y 0 0 = 0 := by linear_combination e00
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero t2 hdX.1)
  have y11 : Y 1 1 = 0 := by
    have : (2 * a) * Y 1 1 = 0 := by linear_combination -e11
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero t2 hdX.1)
  have y01 : Y 0 1 ≠ 0 := fun h => hdY (by rw [h, y00]; ring)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(Y 1 0) / Y 0 1) (n := 2) two_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hc
    exact (div_ne_zero (neg_ne_zero.2 y10) y01) hc.symm
  have hcc : Y 0 1 * c * c = -Y 1 0 := by
    field_simp at hc
    linear_combination hc
  let U : G2 k := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, c] (by simp [Matrix.det_fin_two, hc0])
  have hUv : U.val = !![1, 0; 0, c] := rfl
  have hU : (U⁻¹ : G2 k).val = !![1, 0; 0, c⁻¹] := by
    rw [gl2_inv_val_eq_adjugate, hUv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two, hc0]
  have ti := iota_ne hι
  have e : ∀ w, cj (P * U) w = cj U (cj P w) := fun w => by simp [cj, mul_assoc]
  have hYm : Y = !![0, Y 0 1; Y 1 0, 0] := by
    conv_lhs => rw [Matrix.eta_fin_two Y, y00, y11]
  refine ⟨P * U, a / ι, Y 1 0 / c, div_ne_zero hdX.1 ti, div_ne_zero y10 hc0, ?_, ?_⟩
  · rw [e, gl2_conj_val, hM, hU, hUv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qi, Matrix.mul_apply, Fin.sum_univ_two, ti, hc0]
    field_simp
  · rw [e, gl2_conj_val, ← hYd, hYm, hU, hUv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qj, Matrix.mul_apply, Fin.sum_univ_two, hc0]
    · field_simp
      linear_combination hcc
    · field_simp

lemma comm_sign (A B : G2 k) (c : k) (h : (A * B * A⁻¹ * B⁻¹).val = c • 1) : c * c = 1 ∧ A.val * B.val = c • (B.val * A.val) := by
  have e : A * B = (A * B * A⁻¹ * B⁻¹) * (B * A) := by group
  have e2 : A.val * B.val = c • (B.val * A.val) := by
    rw [← Units.val_mul, e, Units.val_mul, h, Units.val_mul, Matrix.smul_mul, one_mul]
  refine ⟨?_, e2⟩
  have d1 := congrArg Matrix.det e2
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, mul_comm (det B.val)] at d1
  simp only [Fintype.card_fin] at d1
  have hne := mul_ne_zero (det_ne A) (det_ne B)
  have : (c ^ 2 - 1) * (A.val.det * B.val.det) = 0 := by linear_combination -d1
  have := (mul_eq_zero.1 this).resolve_right hne
  linear_combination this

lemma cancelS {t s : k} (ht : t ≠ 0) (hs : s ≠ 0) {v q : M2 k}
    (h : (t • v) * (s • q) = (s • q) * (t • v) ∨ (t • v) * (s • q) = -((s • q) * (t • v))) : v * q = q * v ∨ v * q = -(q * v) := by
  have e1 : (t • v) * (s • q) = (t * s) • (v * q) := by simp [smul_smul, mul_comm]
  have e2 : (s • q) * (t • v) = (t * s) • (q * v) := by simp [smul_smul, mul_comm]
  rw [e1, e2, ← smul_neg] at h
  have hi := smul_right_injective (M2 k) (mul_ne_zero ht hs)
  rcases h with h | h
  · exact Or.inl (hi h)
  · exact Or.inr (hi h)

lemma det_quaternionI {ι : k} (h : ι * ι = -1) : (qi ι).det = 1 := by
  simp [qi, Matrix.det_fin_two]; linear_combination -h
lemma det_quaternionJ : (qj : M2 k).det = 1 := by
  simp [qj, Matrix.det_fin_two]

theorem primitive_case_normalizes_quaternionGroup [IsAlgClosed k] (r : G →* G2 k) (N : Subgroup G) (hN : N.Normal)
    (hc : ∀ a ∈ N, ∀ b ∈ N, ∃ c : k, (r (a * b * a⁻¹ * b⁻¹)).val = c • 1) (x y : G) (hx : x ∈ N) (hy : y ∈ N)
    (hne : r x * r y ≠ r y * r x) {ι : k} (hι : ι * ι = -1) : (1 : k) ≠ -1 ∧ ∃ P : G2 k,
      (∀ g, (cj P (r g)).val * qi ι * ((cj P (r g))⁻¹ : G2 k).val ∈ QuaternionGroupMatrices ι ∧ (cj P (r g)).val * qj * ((cj P (r g))⁻¹ : G2 k).val ∈ QuaternionGroupMatrices ι) ∧
      (cj P (r x)).val * (cj P (r y)).val = -((cj P (r y)).val * (cj P (r x)).val) := by
  have sign : ∀ a ∈ N, ∀ b ∈ N, (r a).val * (r b).val = (r b).val * (r a).val ∨ (r a).val * (r b).val = -((r b).val * (r a).val) := by
    intro a ha b hb
    obtain ⟨c, hc⟩ := hc a ha b hb
    simp only [map_mul, map_inv] at hc
    obtain ⟨h1, h3⟩ := comm_sign _ _ c hc
    rcases sq_cases (a := c) (c := 1) (by rw [h1, one_mul]) with rfl | rfl
    · exact Or.inl (by rw [h3, one_smul])
    · exact Or.inr (by rw [h3, neg_one_smul])
  have hxy : (r x).val * (r y).val = -((r y).val * (r x).val) :=
    (sign x hx y hy).resolve_left fun h => hne (Units.ext (by rw [Units.val_mul, Units.val_mul, h]))
  have h2 : (1 : k) ≠ -1 := fun h => hne (Units.ext (by
    rw [Units.val_mul, Units.val_mul, hxy]
    have : (-1 : M2 k) = 1 := by
      have e : (-1 : k) • (1 : M2 k) = (1 : k) • 1 := by rw [← h]
      simpa using e
    rw [← neg_one_mul, this, one_mul]))
  obtain ⟨P, ξ, η, hξ, hη, eX, eY⟩ := nf hι h2 (r x) (r y) hxy
  refine ⟨h2, P, fun g => ?_, by rw [cj_val_mul_cj_val, cj_val_mul_cj_val, hxy]; simp⟩
  have signR : ∀ a ∈ N, ∀ b ∈ N, (cj P (r a)).val * (cj P (r b)).val = (cj P (r b)).val * (cj P (r a)).val ∨
      (cj P (r a)).val * (cj P (r b)).val = -((cj P (r b)).val * (cj P (r a)).val) := by
    intro a ha b hb
    rw [cj_val_mul_cj_val, cj_val_mul_cj_val]
    rcases sign a ha b hb with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h]; simp)
  set u := cj P (r g) with hu
  have conj : ∀ (n : G) (c : k) (q : M2 k), (cj P (r n)).val = c • q →
      (cj P (r (g * n * g⁻¹))).val = c • (u.val * q * (u⁻¹ : G2 k).val) := by
    intro n c q h
    simp only [map_mul, map_inv, Units.val_mul, ← hu, h]
    simp
  have hdetv : ∀ q : M2 k, (u.val * q * (u⁻¹ : G2 k).val).det = q.det := by
    intro q
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm u.val.det, mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.det_one, mul_one]
  have nx := hN.conj_mem x hx g
  have ny := hN.conj_mem y hy g
  constructor
  · refine mem_quaternionGroupMatrices_of_comm_sign hι h2 _ (by rw [hdetv, det_quaternionI hι]) (cancelS hξ hξ ?_) (cancelS hξ hη ?_)
    · rw [← conj x ξ _ eX, ← eX]; exact signR _ nx _ hx
    · rw [← conj x ξ _ eX, ← eY]; exact signR _ nx _ hy
  · refine mem_quaternionGroupMatrices_of_comm_sign hι h2 _ (by rw [hdetv, det_quaternionJ]) (cancelS hη hξ ?_) (cancelS hη hη ?_)
    · rw [← conj y η _ eY, ← eX]; exact signR _ ny _ hx
    · rw [← conj y η _ eY, ← eY]; exact signR _ ny _ hy
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts

lemma inter {A : Type} [Ring A] (a b i j X : A) (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a))
    (hi : i * i = -1) (hj : j * j = -1) (hij : i * j = -(j * i)) :
    (X - a * X * i - b * X * j - (a * b) * X * (i * j)) * i = a * (X - a * X * i - b * X * j - (a * b) * X * (i * j)) ∧
    (X - a * X * i - b * X * j - (a * b) * X * (i * j)) * j = b * (X - a * X * i - b * X * j - (a * b) * X * (i * j)) := by
  have ha' : ∀ Y, a * (a * Y) = -Y := fun Y => by rw [← mul_assoc, ha, neg_one_mul]
  have hb' : ∀ Y, b * (b * Y) = -Y := fun Y => by rw [← mul_assoc, hb, neg_one_mul]
  have hba : ∀ Y, b * (a * Y) = -(a * (b * Y)) := fun Y => by rw [← mul_assoc, ← mul_assoc, hab, neg_mul, neg_neg]
  have e1 : j * i = -(i * j) := by rw [hij, neg_neg]
  have e2 : i * (j * i) = j := by rw [e1, mul_neg, ← mul_assoc, hi, neg_one_mul, neg_neg]
  have e3 : i * (j * j) = -i := by rw [hj, mul_neg, mul_one]
  have hi' : ∀ Y, i * (i * Y) = -Y := fun Y => by rw [← mul_assoc, hi, neg_one_mul]
  constructor
  · simp only [sub_mul, mul_sub, mul_assoc, hi, hi', e1, e2, ha', hb', hba, mul_neg, neg_mul, mul_one, neg_neg]
    abel
  · simp only [sub_mul, mul_sub, mul_assoc, hj, e3, ha', hb', hba, mul_neg, neg_mul, mul_one, neg_neg]
    abel

variable {k : Type} [Field k]

lemma sum_quaternion_conj_eq_trace_smul {ι : k} (h : ι * ι = -1) (W : M2 k) :
    W - qi ι * W * qi ι - qj * W * qj - qk ι * W * qk ι = (2 * W.trace) • (1 : M2 k) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, W = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two W⟩
  simp only [qi, qj, qk, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]
  · linear_combination -(a + d) * h
  · linear_combination (b - c) * h
  · linear_combination (c - b) * h
  · linear_combination -(a + d) * h

lemma exX {L : Type} [CommRing L] (rl : L →+* k) (h2 : (2 : k) ≠ 0) (W : M2 k) (hW : W ≠ 0) :
    ∃ X : M2 L, 2 * (W * rl.mapMatrix X).trace ≠ 0 := by
  by_contra hall
  push Not at hall
  have ent : ∀ a b, W a b = 0 := by
    intro a b
    have := hall (Matrix.single b a 1)
    have e : rl.mapMatrix (Matrix.single b a (1 : L)) = Matrix.single b a (1 : k) := by
      ext i j; simp [Matrix.single_apply]
    rw [e] at this
    have t := (mul_eq_zero.1 this).resolve_left h2
    revert t
    fin_cases a <;> fin_cases b <;> simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  exact hW (by ext a b; simpa using ent a b)
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {L : Type} [CommRing L] [IsDomain L]

structure IsTeichmullerLiftingRing (rl : L →+* k) (ι₀ : L) (T : k → L) : Prop where
  hι : ι₀ * ι₀ = -1
  h2 : (1 : k) ≠ -1
  un : ∀ x, rl x ≠ 0 → IsUnit x
  sq : ∀ x, rl x ≠ 0 → ∃ t, t * t = x
  tr : ∀ x, IsRootOfUnity x → rl (T x) = x
  tm : ∀ x y, IsRootOfUnity x → IsRootOfUnity y → T (x * y) = T x * T y

def IsNormalisedLift (rl : L →+* k) (ι₀ : L) (T : k → L) (u : G2 k) (B : G2 L) : Prop :=
  rl.mapMatrix B.val = u.val ∧ B.val.det = T u.val.det ∧ ∀ q ∈ QuaternionGroupMatrices ι₀, ∃ q' ∈ QuaternionGroupMatrices ι₀, B.val * q = q' * B.val

variable {rl : L →+* k} {ι₀ : L} {T : k → L}

lemma EQ_neg (h : ι₀ * ι₀ = -1) {a : M2 L} (ha : a ∈ QuaternionGroupMatrices ι₀) : -a ∈ QuaternionGroupMatrices ι₀ := by
  rw [← neg_one_mul]
  exact EQ_mul h (by simp [QuaternionGroupMatrices]) ha

lemma qi_mem_EQ : qi ι₀ ∈ QuaternionGroupMatrices ι₀ := by simp [QuaternionGroupMatrices]
lemma qj_mem_EQ : (qj : M2 L) ∈ QuaternionGroupMatrices ι₀ := by simp [QuaternionGroupMatrices]

lemma rootOfUnity_mul {x y : k} (hx : IsRootOfUnity x) (hy : IsRootOfUnity y) : IsRootOfUnity (x * y) := by
  obtain ⟨n, h0, h1⟩ := hx
  obtain ⟨m, h0', h1'⟩ := hy
  exact ⟨n * m, Nat.mul_pos h0 h0', by rw [mul_pow, pow_mul, h1, one_pow, one_mul, mul_comm, pow_mul, h1', one_pow]⟩

lemma matrixLift_mul (S : IsTeichmullerLiftingRing rl ι₀ T) {u u' : G2 k} {B B' : G2 L} (hu : IsRootOfUnity u.val.det) (hu' : IsRootOfUnity u'.val.det)
    (h : IsNormalisedLift rl ι₀ T u B) (h' : IsNormalisedLift rl ι₀ T u' B') : IsNormalisedLift rl ι₀ T (u * u') (B * B') := by
  refine ⟨by rw [Units.val_mul, Units.val_mul, map_mul, h.1, h'.1], ?_, fun q hq => ?_⟩
  · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, h.2.1, h'.2.1, S.tm _ _ hu hu']
  · obtain ⟨q1, m1, e1⟩ := h'.2.2 q hq
    obtain ⟨q2, m2, e2⟩ := h.2.2 q1 m1
    exact ⟨q2, m2, by rw [Units.val_mul, mul_assoc, e1, ← mul_assoc, e2, mul_assoc]⟩

lemma schur (h2 : (2 : L) ≠ 0) {ι : L} (hι : ι ≠ 0) (C : M2 L) (h1 : C * qi ι = qi ι * C) (h3 : C * qj = qj * C) :
    C = !![C 0 0, 0; 0, C 0 0] := by
  have a01 := congrFun (congrFun h1 0) 1
  have a10 := congrFun (congrFun h1 1) 0
  have b01 := congrFun (congrFun h3 0) 1
  simp [qi, qj, Matrix.mul_apply, Fin.sum_univ_two] at a01 a10 b01
  have e2 := mul_ne_zero h2 hι
  have c01 : C 0 1 = 0 := by
    have : (2 * ι) * C 0 1 = 0 := by linear_combination -a01
    exact (mul_eq_zero.1 this).resolve_left e2
  have c10 : C 1 0 = 0 := by
    have : (2 * ι) * C 1 0 = 0 := by linear_combination a10
    exact (mul_eq_zero.1 this).resolve_left e2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c01, c10, b01]

lemma lift_unique_of_Lf (S : IsTeichmullerLiftingRing rl ι₀ T) {u : G2 k} {B B' : G2 L} (h : IsNormalisedLift rl ι₀ T u B) (h' : IsNormalisedLift rl ι₀ T u B') : B = B' := by
  have same : ∀ q ∈ QuaternionGroupMatrices ι₀, ∃ a, B.val * q = a * B.val ∧ B'.val * q = a * B'.val := by
    intro q hq
    obtain ⟨a, ha, ea⟩ := h.2.2 q hq
    obtain ⟨a', ha', ea'⟩ := h'.2.2 q hq
    have r1 := congrArg rl.mapMatrix ea
    have r2 := congrArg rl.mapMatrix ea'
    rw [map_mul, map_mul, h.1] at r1
    rw [map_mul, map_mul, h'.1] at r2
    have e := u.isUnit.mul_right_cancel (r1.symm.trans r2)
    exact ⟨a, ea, by rw [ea', EQ_inj rl S.hι S.h2 ha ha' e]⟩
  have bi1 : (B⁻¹ : G2 L).val * B.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have bi2 : B.val * (B⁻¹ : G2 L).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have cm : ∀ q ∈ QuaternionGroupMatrices ι₀, ((B⁻¹ * B' : G2 L)).val * q = q * ((B⁻¹ * B' : G2 L)).val := by
    intro q hq
    obtain ⟨a, e1, e2⟩ := same q hq
    have e3 : q * (B⁻¹ : G2 L).val = (B⁻¹ : G2 L).val * a := by
      calc q * (B⁻¹ : G2 L).val = (B⁻¹ : G2 L).val * (B.val * q) * (B⁻¹ : G2 L).val := by
            rw [← mul_assoc, bi1, one_mul]
        _ = (B⁻¹ : G2 L).val * a := by rw [e1, mul_assoc, mul_assoc, bi2, mul_one]
    rw [Units.val_mul, mul_assoc, e2, ← mul_assoc, ← mul_assoc, e3]
  have n2 : (2 : L) ≠ 0 := fun e => two_ne S.h2 (by have := congrArg rl e; rwa [map_ofNat, map_zero] at this)
  have ni : ι₀ ≠ 0 := by
    rintro rfl
    have := S.hι
    simp at this
  set C := ((B⁻¹ * B' : G2 L)).val with hC
  have hsc := schur n2 ni C (cm _ qi_mem_EQ) (cm _ qj_mem_EQ)
  set l := C 0 0 with hl
  have hCr : rl.mapMatrix C = 1 := by
    rw [hC, Units.val_mul, map_mul, h'.1, ← h.1, ← map_mul, bi1, map_one]
  have hr : rl l = 1 := by
    have := congrFun (congrFun hCr 0) 0
    simpa using this
  have hdet : C.det = 1 := by
    rw [hC, Units.val_mul, Matrix.det_mul, h'.2.1, ← h.2.1, ← Matrix.det_mul, bi1, Matrix.det_one]
  rw [hsc, Matrix.det_fin_two] at hdet
  simp at hdet
  have hl1 : l = 1 := by
    have : (l - 1) * (l + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.1 this with e | e
    · exact sub_eq_zero.1 e
    · have : l = -1 := eq_neg_of_add_eq_zero_left e
      rw [this] at hr
      exact absurd (by simpa using hr.symm) S.h2
  have hC1 : C = 1 := by
    rw [hsc, hl1]; exact Matrix.one_fin_two.symm
  have : B⁻¹ * B' = 1 := Units.ext hC1
  exact (inv_mul_eq_one.1 this)

lemma exists_mem_EQ_mul_eq_mul_of_generators (S : IsTeichmullerLiftingRing rl ι₀ T) {C a b : M2 L} (ha : a ∈ QuaternionGroupMatrices ι₀) (hb : b ∈ QuaternionGroupMatrices ι₀) (e1 : C * qi ι₀ = a * C) (e2 : C * qj = b * C) :
    ∀ q ∈ QuaternionGroupMatrices ι₀, ∃ q' ∈ QuaternionGroupMatrices ι₀, C * q = q' * C := by
  have hι := S.hι
  have e3 : C * qk ι₀ = (a * b) * C := by
    rw [← ij hι, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨1, by simp [QuaternionGroupMatrices], by simp⟩
  · exact ⟨-1, by simp [QuaternionGroupMatrices], by simp⟩
  · exact ⟨a, ha, e1⟩
  · exact ⟨-a, EQ_neg hι ha, by simp [e1]⟩
  · exact ⟨b, hb, e2⟩
  · exact ⟨-b, EQ_neg hι hb, by simp [e2]⟩
  · exact ⟨a * b, EQ_mul hι ha hb, e3⟩
  · exact ⟨-(a * b), EQ_neg hι (EQ_mul hι ha hb), by simp [e3]⟩
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {L : Type} [CommRing L] [IsDomain L] {rl : L →+* k} {ι₀ : L} {T : k → L}

lemma exists_Lf_of_conj_mem_EQ (S : IsTeichmullerLiftingRing rl ι₀ T) {u : G2 k} (hd : IsRootOfUnity u.val.det)
    (hi : u.val * qi (rl ι₀) * (u⁻¹ : G2 k).val ∈ QuaternionGroupMatrices (rl ι₀)) (hj : u.val * qj * (u⁻¹ : G2 k).val ∈ QuaternionGroupMatrices (rl ι₀)) :
    ∃ B, IsNormalisedLift rl ι₀ T u B := by
  have hι := S.hι
  have hι' : rl ι₀ * rl ι₀ = -1 := by rw [← map_mul, hι, map_neg, map_one]
  set ι := rl ι₀ with hιd
  set ui := (u⁻¹ : G2 k).val with hui
  have u1 : u.val * ui = 1 := by rw [hui, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have u2 : ui * u.val = 1 := by rw [hui, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have c1 : ∀ x y : M2 k, (u.val * x * ui) * (u.val * y) = u.val * (x * y) := fun x y => by
    calc _ = u.val * x * (ui * u.val) * y := by simp only [mul_assoc]
      _ = _ := by rw [u2]; simp only [mul_one, mul_assoc]
  have cp : ∀ x y : M2 k, (u.val * x * ui) * (u.val * y * ui) = u.val * (x * y) * ui := fun x y => by
    rw [← mul_assoc, c1]
  obtain ⟨a, ha, ea⟩ := EQ_lift rl ι₀ hi
  obtain ⟨b, hb, eb⟩ := EQ_lift rl ι₀ hj
  have m1 : (-1 : M2 L) ∈ QuaternionGroupMatrices ι₀ := by simp [QuaternionGroupMatrices]
  have haa : a * a = -1 := EQ_inj rl hι S.h2 (EQ_mul hι ha ha) m1 (by
    rw [map_mul, ea, cp, ii hι', map_neg, map_one]; simp [u1])
  have hbb : b * b = -1 := EQ_inj rl hι S.h2 (EQ_mul hι hb hb) m1 (by
    rw [map_mul, eb, cp, jj hι', map_neg, map_one]; simp [u1])
  have hab : a * b = -(b * a) := EQ_inj rl hι S.h2 (EQ_mul hι ha hb) (EQ_neg hι (EQ_mul hι hb ha)) (by
    rw [map_neg, map_mul, map_mul, ea, eb, cp, cp, ij hι', ji hι']; simp)
  have ui0 : ui ≠ 0 := by
    intro h
    rw [h, zero_mul] at u2
    exact zero_ne_one u2
  obtain ⟨X, hX⟩ := exX rl (two_ne S.h2) ui ui0
  obtain ⟨Ai, Aj⟩ := inter a b (qi ι₀) qj X haa hbb hab (ii hι) (jj hι) (by rw [ij hι, ji hι, neg_neg])
  set A := X - a * X * qi ι₀ - b * X * qj - (a * b) * X * (qi ι₀ * qj) with hA
  set W := ui * rl.mapMatrix X with hW
  set τ := 2 * W.trace with hτ
  have hXb : rl.mapMatrix X = u.val * W := by rw [hW, ← mul_assoc, u1, one_mul]
  have hfA : rl.mapMatrix A = τ • u.val := by
    have e1 : rl.mapMatrix A = u.val * (W - qi ι * W * qi ι - qj * W * qj - qk ι * W * qk ι) := by
      rw [hA]
      simp only [map_sub, map_mul, ea, eb, mapMatrix_quaternionI, mapMatrix_quaternionJ]
      rw [cp, ij hι', hXb, c1, c1, c1]
      simp only [mul_sub, mul_assoc, ← hιd]
    rw [e1, sum_quaternion_conj_eq_trace_smul hι', mul_smul_comm, mul_one]
  have hrd : rl A.det = τ ^ 2 * u.val.det := by
    rw [RingHom.map_det, hfA, Matrix.det_smul]; simp
  have hdu := det_ne u
  have hd0 : rl A.det ≠ 0 := by
    rw [hrd]; exact mul_ne_zero (pow_ne_zero _ hX) hdu
  obtain ⟨t, ht⟩ := S.sq _ hd0
  have ht0 : rl t ≠ 0 := fun h => hd0 (by rw [← ht, map_mul, h, zero_mul])
  obtain ⟨s, hs⟩ := (S.un t ht0).exists_right_inv
  have hrs : rl t * rl s = 1 := by rw [← map_mul, hs, map_one]
  set e := rl t / τ with he
  have hee : e * e = u.val.det := by
    have h1 : rl t * rl t = τ ^ 2 * u.val.det := by rw [← map_mul, ht, hrd]
    rw [he]
    field_simp
    linear_combination h1
  have hRe : IsRootOfUnity e := by
    obtain ⟨n, h0, h1⟩ := hd
    exact ⟨2 * n, by omega, by rw [pow_mul, pow_two, hee, h1]⟩
  set c := T e * s with hc
  set C := c • A with hC
  have hdetC : C.det = T u.val.det := by
    rw [hC, Matrix.det_smul, ← ht, ← hee, S.tm _ _ hRe hRe]
    simp only [Fintype.card_fin]
    rw [hc]
    linear_combination (T e * T e) * (t * s + 1) * hs
  have hcτ : rl c * τ = 1 := by
    rw [hc, map_mul, S.tr _ hRe, he]
    field_simp
    linear_combination hrs
  have hfC : rl.mapMatrix C = u.val := by
    ext i j
    have := congrFun (congrFun hfA i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [hC, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, this]
    linear_combination (u.val i j) * hcτ
  have hdu' : IsUnit C.det := S.un _ (by rw [hdetC, S.tr _ hd]; exact hdu)
  refine ⟨GeneralLinearGroup.mk'' C hdu', hfC, hdetC, exists_mem_EQ_mul_eq_mul_of_generators S ha hb ?_ ?_⟩
  · show C * qi ι₀ = a * C
    rw [hC, smul_mul_assoc, Ai, mul_smul_comm]
  · show C * qj = b * C
    rw [hC, smul_mul_assoc, Aj, mul_smul_comm]

theorem exists_hom_lift_of_normalizes_quaternionGroup {G : Type} [Group G] (S : IsTeichmullerLiftingRing rl ι₀ T) (R : G →* G2 k) (hd : ∀ g, IsRootOfUnity (R g).val.det)
    (hq : ∀ g, (R g).val * qi (rl ι₀) * ((R g)⁻¹ : G2 k).val ∈ QuaternionGroupMatrices (rl ι₀) ∧ (R g).val * qj * ((R g)⁻¹ : G2 k).val ∈ QuaternionGroupMatrices (rl ι₀)) :
    ∃ ρ : G →* G2 L, ∀ g, IsNormalisedLift rl ι₀ T (R g) (ρ g) := by
  choose f hf using fun g => exists_Lf_of_conj_mem_EQ S (hd g) (hq g).1 (hq g).2
  refine ⟨MonoidHom.mk' f fun a b => ?_, hf⟩
  have h1 := matrixLift_mul S (hd a) (hd b) (hf a) (hf b)
  rw [← map_mul] at h1
  exact lift_unique_of_Lf S (hf (a * b)) h1

lemma matrixLift_one₂ (S : IsTeichmullerLiftingRing rl ι₀ T) : IsNormalisedLift rl ι₀ T 1 1 := by
  have h1 : IsRootOfUnity (1 : k) := ⟨1, one_pos, by simp⟩
  have hT : T 1 = 1 := by
    have e := S.tm 1 1 h1 h1
    rw [mul_one] at e
    have n0 : T 1 ≠ 0 := fun h => by
      have := S.tr 1 h1
      rw [h, map_zero] at this
      exact zero_ne_one this
    exact mul_left_cancel₀ n0 (by rw [mul_one]; exact e.symm)
  exact ⟨by simp, by simp [hT], fun q hq => ⟨q, hq, by simp⟩⟩

lemma Lf_anticommute (S : IsTeichmullerLiftingRing rl ι₀ T) {u v : G2 k} {B B' : G2 L} (hu : IsRootOfUnity u.val.det) (hv : IsRootOfUnity v.val.det)
    (h : IsNormalisedLift rl ι₀ T u B) (h' : IsNormalisedLift rl ι₀ T v B') (ha : u.val * v.val = -(v.val * u.val)) : B.val * B'.val = -(B'.val * B.val) := by
  have h1 := matrixLift_mul S hu hv h h'
  have h3 := matrixLift_mul S hv hu h' h
  have h4 : IsNormalisedLift rl ι₀ T (u * v) (-(B' * B)) := by
    refine ⟨?_, ?_, fun q hq => ?_⟩
    · rw [Units.val_neg, map_neg, h3.1, Units.val_mul, Units.val_mul, ha]
    · rw [Units.val_neg, Matrix.det_neg, h3.2.1]
      simp [Matrix.det_mul, mul_comm]
    · obtain ⟨q', m, e⟩ := h3.2.2 q hq
      exact ⟨q', m, by rw [Units.val_neg, neg_mul, mul_neg, e]⟩
  have := lift_unique_of_Lf S h1 h4
  rw [← Units.val_mul, this, Units.val_neg, Units.val_mul]
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {p : ℕ} [CharP k p]

theorem exL (hp : p.Prime) (red : Z →+* k) (h2 : (1 : k) ≠ -1) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (rl : L →+* k) (ι₀ : L) (Tz : k → Z) (j : Z →+* L) (φ : L →+* ℂ),
      Function.Injective φ ∧ (∀ z, rl (j z) = red z) ∧ (∀ z, φ (j z) = z) ∧ IsTeichmullerLiftingRing rl ι₀ (fun x => j (Tz x)) ∧
      rl ι₀ = red ⟨Complex.I, IsIntegral.of_pow two_pos (by rw [Complex.I_sq]; exact isIntegral_one.neg)⟩ := by
  haveI : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  let Q := RingHom.ker red
  let L := Localization.AtPrime Q
  have hM : ∀ y : Q.primeCompl, red y ≠ 0 := fun y h => y.2 (RingHom.mem_ker.2 h)
  let val : Z →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  have hval : ∀ z : Z, val z = z := fun _ => rfl
  have hval0 : ∀ y : Q.primeCompl, val y ≠ 0 := fun y h => by
    have : (y : Z) = 0 := Subtype.ext h
    exact hM y (by rw [this, map_zero])
  let rl : L →+* k := IsLocalization.lift (M := Q.primeCompl) (g := red) fun y => (hM y).isUnit
  let φ : L →+* ℂ := IsLocalization.lift (M := Q.primeCompl) (g := val) fun y => (hval0 y).isUnit
  let j : Z →+* L := algebraMap Z L
  have hj1 : ∀ z, rl (j z) = red z := fun z => IsLocalization.lift_eq _ z
  have hj2 : ∀ z, φ (j z) = z := fun z => IsLocalization.lift_eq _ z
  have frac : ∀ x : L, ∃ (a : Z) (b : Q.primeCompl), x * j b = j a := fun x => by
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
    exact ⟨a, b, IsLocalization.mk'_spec _ _ _⟩
  have junit : ∀ y : Q.primeCompl, IsUnit (j y) := fun y => IsLocalization.map_units L y
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
    obtain ⟨a, b, e⟩ := frac x
    have e1 := congrArg φ e
    rw [map_mul, hx, zero_mul, hj2] at e1
    have a0 : a = 0 := Subtype.ext e1.symm
    rw [a0, map_zero] at e
    exact (junit b).mul_left_eq_zero.1 e
  haveI : IsDomain L := hφ.isDomain φ
  have un : ∀ x, rl x ≠ 0 → IsUnit x := fun x hx => by
    obtain ⟨a, b, e⟩ := frac x
    have e1 := congrArg rl e
    rw [map_mul, hj1, hj1] at e1
    have ha : red a ≠ 0 := by rw [← e1]; exact mul_ne_zero hx (hM b)
    have hu : IsUnit (j a) := junit ⟨a, fun h => ha (RingHom.mem_ker.1 h)⟩
    rw [← e] at hu
    exact isUnit_of_mul_isUnit_left hu
  have sq : ∀ x, rl x ≠ 0 → ∃ t, t * t = x := fun x hx => by
    obtain ⟨a, b, e⟩ := frac x
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((a : ℂ) * (b : Z)) (n := 2) two_pos
    have hi : IsIntegral ℤ w := IsIntegral.of_pow two_pos (by rw [hw]; exact (a * (b : Z)).2)
    let s : Z := ⟨w, hi⟩
    have hs : s * s = a * b := Subtype.ext (by
      show w * w = (a : ℂ) * (b : Z)
      rw [← hw, sq])
    obtain ⟨c, hc⟩ := (junit b).exists_right_inv
    refine ⟨j s * c, ?_⟩
    have : j s * j s = x * j b * j b := by rw [← map_mul, hs, map_mul, e]
    calc j s * c * (j s * c) = (j s * j s) * (c * c) := by ring
      _ = x * (j b * c) * (j b * c) := by rw [this]; ring
      _ = x := by rw [hc]; ring
  obtain ⟨Tz, hT, hTm⟩ := teich hp red
  let I₀ : Z := ⟨Complex.I, IsIntegral.of_pow two_pos (by rw [Complex.I_sq]; exact isIntegral_one.neg)⟩
  have hI : I₀ * I₀ = -1 := Subtype.ext (by
    show Complex.I * Complex.I = -1
    simp)
  refine ⟨L, inferInstance, inferInstance, rl, j I₀, Tz, j, φ, hφ, hj1, hj2, ⟨by rw [← map_mul, hI, map_neg, map_one], h2, un, sq, ?_, ?_⟩, hj1 _⟩
  · intro x hx
    rw [hj1, (hT x hx).2]
  · intro x y hx hy
    rw [hTm _ _ hx hy, map_mul]
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {G : Type} [Group G]

lemma irrAnti (ρ : G →* G2 ℂ) (x y : G) (h : (ρ x).val * (ρ y).val = -((ρ y).val * (ρ x).val)) : Irr ρ := by
  intro W hW
  by_contra hc
  push Not at hc
  obtain ⟨h0, h1⟩ := hc
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hlt : Module.finrank ℂ W < 2 := by
    have := Submodule.finrank_lt h1
    simpa using this
  have hv' : (⟨v, hv⟩ : W) ≠ 0 := fun e => hv0 (congrArg Subtype.val e)
  have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hv'⟩
  have h1' : Module.finrank ℂ W = 1 := by omega
  have all := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : W) hv').1 h1'
  have eig : ∀ g, ∃ c : ℂ, (ρ g).val *ᵥ v = c • v ∧ c ≠ 0 := by
    intro g
    obtain ⟨c, hc⟩ := all ⟨_, hW g v hv⟩
    have hc' : c • v = (ρ g).val *ᵥ v := congrArg Subtype.val hc
    refine ⟨c, hc'.symm, ?_⟩
    rintro rfl
    rw [zero_smul] at hc'
    have : ((ρ g)⁻¹ : G2 ℂ).val *ᵥ ((ρ g).val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc', Matrix.mulVec_zero] at this
    exact hv0 this.symm
  obtain ⟨α, ea, ha⟩ := eig x
  obtain ⟨β, eb, hb⟩ := eig y
  have e := congrArg (fun M : M2 ℂ => M *ᵥ v) h
  simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ea, eb, Matrix.mulVec_smul, smul_smul] at e
  rw [mul_comm β α, ← neg_smul] at e
  have e2 : (2 * (α * β)) • v = 0 := by
    have : (α * β) • v - (-(α * β)) • v = 0 := sub_eq_zero.2 e
    rw [← sub_smul] at this
    rw [← this]; congr 1; ring
  rcases smul_eq_zero.1 e2 with e3 | e3
  · exact (mul_ne_zero two_ne_zero (mul_ne_zero ha hb)) e3
  · exact hv0 e3

variable {L : Type} [CommRing L] [IsDomain L]

theorem exists_irreducible_lift_trace_det (red : Z →+* k) (rd : ℂ → k) (hrd : ∀ z : Z, rd z = red z) (rl : L →+* k) (ι₀ : L) (Tz : k → Z) (j : Z →+* L) (φ : L →+* ℂ)
    (hφ : Function.Injective φ) (hj1 : ∀ z, rl (j z) = red z) (hj2 : ∀ z, φ (j z) = z) (S : IsTeichmullerLiftingRing rl ι₀ (fun x => j (Tz x)))
    (r : G →* G2 k) (hfin : ∀ g, ∃ n, 0 < n ∧ r g ^ n = 1) (P : G2 k) (x y : G)
    (hq : ∀ g, (cj P (r g)).val * qi (rl ι₀) * ((cj P (r g))⁻¹ : G2 k).val ∈ QuaternionGroupMatrices (rl ι₀) ∧ (cj P (r g)).val * qj * ((cj P (r g))⁻¹ : G2 k).val ∈ QuaternionGroupMatrices (rl ι₀))
    (hanti : (cj P (r x)).val * (cj P (r y)).val = -((cj P (r y)).val * (cj P (r x)).val)) :
    ∃ ρ : G →* G2 ℂ, r.ker ≤ ρ.ker ∧ Irr ρ ∧ ∀ g, rd (ρ g).val.trace = (r g).val.trace ∧ rd (ρ g).val.det = (r g).val.det := by
  set R : G →* G2 k := (cj P).comp r with hR
  have hRv : ∀ g, R g = cj P (r g) := fun _ => rfl
  have hd : ∀ g, IsRootOfUnity (R g).val.det := fun g => by
    obtain ⟨n, h0, h1⟩ := hfin g
    refine ⟨n, h0, ?_⟩
    rw [hRv, gl2_conj_det, ← Matrix.det_pow, ← Units.val_pow_eq_pow_val, h1]
    simp
  obtain ⟨ρL, hρ⟩ := exists_hom_lift_of_normalizes_quaternionGroup S R hd hq
  let ρ : G →* G2 ℂ := (GeneralLinearGroup.map φ).comp ρL
  have hρv : ∀ g, (ρ g).val = φ.mapMatrix (ρL g).val := fun _ => rfl
  have hker : r.ker ≤ ρ.ker := by
    intro g hg
    have h1 : r g = 1 := hg
    have h2 : R g = 1 := by rw [hRv, h1, map_one]
    have h3 := hρ g
    rw [h2] at h3
    have := lift_unique_of_Lf S h3 (matrixLift_one₂ S)
    show ρ g = 1
    simp [ρ, this]
  refine ⟨ρ, hker, irrAnti ρ x y ?_, fun g => ?_⟩
  · rw [hρv, hρv, ← map_mul, Lf_anticommute S (hd x) (hd y) (hρ x) (hρ y) hanti, map_neg, map_mul]
  · have hint : IsIntegral ℤ (ρ g).val.trace := by
      obtain ⟨n, h0, h1⟩ := hfin g
      have h3 : g ^ n ∈ r.ker := by
        show r (g ^ n) = 1
        rw [map_pow, h1]
      have h4 : ρ (g ^ n) = 1 := hker h3
      refine trace_int _ n h0 ?_
      rw [← Units.val_pow_eq_pow_val, ← map_pow, h4, Units.val_one]
    have htr : (ρ g).val.trace = φ (ρL g).val.trace := by
      rw [hρv]; simp [Matrix.trace_fin_two]
    have hdt : (ρ g).val.det = φ (ρL g).val.det := by
      rw [hρv, RingHom.map_det]
    have hL := hρ g
    constructor
    · have e1 : φ (j ⟨_, hint⟩) = (ρ g).val.trace := hj2 _
      have e2 : (ρL g).val.trace = j ⟨_, hint⟩ := hφ (by rw [e1, htr])
      have e3 : rd (ρ g).val.trace = red ⟨_, hint⟩ := hrd ⟨_, hint⟩
      rw [e3, ← hj1, ← e2, ← gl2_conj_trace P, ← hRv, ← hL.1]
      simp [Matrix.trace_fin_two]
    · have e0 := hL.2.1
      have e1 : (ρ g).val.det = (Tz (R g).val.det : Z) := by rw [hdt, e0, hj2]
      have e2 := S.tr _ (hd g)
      rw [e1, hrd, ← hj1, e2, hRv, gl2_conj_det]
end SolubleTowers.TeichmullerLifts
end
end
section
open Matrix
noncomputable section
namespace SolubleTowers.TeichmullerLifts
variable {k : Type} [Field k] {G : Type} [Group G]

def ScalarSubgroup (k : Type) [Field k] : Subgroup (G2 k) where
  carrier := {w | ∃ c : k, w.val = c • 1}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, by rw [Units.val_mul, hc, hd]; simp [smul_smul, mul_comm]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    have e : ((a⁻¹ : G2 k)).val * a.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hc, mul_smul_comm, mul_one] at e
    have c0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at e
      exact zero_ne_one e
    refine ⟨c⁻¹, ?_⟩
    rw [← e, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem core {p : ℕ} [IsAlgClosed k] [CharP k p] (red : Z →+* k) (rd : ℂ → k) (hrd : ∀ z : Z, rd z = red z) (r : G →* G2 k)
    (hp : p.Prime) (hf : Finite r.range) (hs : Group.IsSolvable r.range) (hI : Irr r) :
    IsInducedFromIndexTwo p rd r ∨ (p ≠ 2 ∧ ∃ ρ : G →* G2 ℂ, r.ker ≤ ρ.ker ∧ Irr ρ ∧ ∀ g, rd (ρ g).val.trace = (r g).val.trace ∧ rd (ρ g).val.det = (r g).val.det) := by
  have hfin : ∀ g, ∃ n, 0 < n ∧ r g ^ n = 1 := fun g => by
    have hfo : IsOfFinOrder (r.rangeRestrict g) := isOfFinOrder_of_finite _
    refine ⟨orderOf (r.rangeRestrict g), hfo.orderOf_pos, ?_⟩
    exact congrArg Subtype.val (pow_orderOf_eq_one (r.rangeRestrict g))
  let Y : Subgroup r.range := (ScalarSubgroup k).comap r.range.subtype
  have hnt : ¬ (⊤ : Subgroup r.range) ≤ Y := fun h => by
    refine irreducible_no_stable_line r hI 1 fun g => ?_
    obtain ⟨c, hc⟩ : r g ∈ ScalarSubgroup k := h (Subgroup.mem_top (r.rangeRestrict g))
    rw [gl2_conj_val]
    simp [hc]
  obtain ⟨N', hN', hnY, hcom⟩ := exN hs Y hnt
  let N : Subgroup G := N'.comap r.rangeRestrict
  have hN : N.Normal := hN'.comap _
  obtain ⟨w, hw, hwY⟩ := SetLike.not_le_iff_exists.1 hnY
  obtain ⟨n, rfl⟩ := r.rangeRestrict_surjective w
  have hn : n ∈ N := hw
  have hsc : ¬ ∃ c : k, (r n).val = c • 1 := hwY
  have hc : ∀ a ∈ N, ∀ b ∈ N, ∃ c : k, (r (a * b * a⁻¹ * b⁻¹)).val = c • 1 := fun a ha b hb => by
    have h1 := hcom _ ha _ hb
    have e : r.rangeRestrict a * r.rangeRestrict b * (r.rangeRestrict a)⁻¹ * (r.rangeRestrict b)⁻¹ =
        r.rangeRestrict (a * b * a⁻¹ * b⁻¹) := by simp only [map_mul, map_inv]
    rw [e] at h1
    exact h1
  by_cases hab : ∀ a ∈ N, ∀ b ∈ N, r a * r b = r b * r a
  · obtain ⟨P, d, n1, n2, n3⟩ := case1 r hI N hN n hn hsc hab
    exact Or.inl (isInducedFromIndexTwo_of_diagonal hp red rd hrd r hfin hI P n d n1 n2 n3)
  · push Not at hab
    obtain ⟨x, hx, y, hy, hne⟩ := hab
    let I₀ : Z := ⟨Complex.I, IsIntegral.of_pow two_pos (by rw [Complex.I_sq]; exact isIntegral_one.neg)⟩
    have hI₀ : I₀ * I₀ = -1 := Subtype.ext (by
      show Complex.I * Complex.I = -1
      simp)
    have hι : red I₀ * red I₀ = -1 := by rw [← map_mul, hI₀, map_neg, map_one]
    obtain ⟨h2, P, hq, ha⟩ := primitive_case_normalizes_quaternionGroup r N hN hc x y hx hy hne hι
    obtain ⟨L, _, _, rl, ι₀, Tz, j, φ, hφ, hj1, hj2, S, hι₀⟩ := exL hp red h2
    have hι₁ : red I₀ = rl ι₀ := hι₀.symm
    rw [hι₁] at hq
    refine Or.inr ⟨?_, exists_irreducible_lift_trace_det red rd hrd rl ι₀ Tz j φ hφ hj1 hj2 S r hfin P x y hq ha⟩
    rintro rfl
    exact h2 (CharTwo.neg_eq (1 : k)).symm
end SolubleTowers.TeichmullerLifts
end
end
