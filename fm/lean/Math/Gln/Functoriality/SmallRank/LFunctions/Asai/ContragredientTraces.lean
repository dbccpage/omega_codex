import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
open scoped Classical Matrix
open Module Finset
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.SymmSquareLocalExactness
open WeilDeligneTheory WeilDeligneTheory.P
variable {n : ℕ}
def tp (a : End ℂ (Fin n → ℂ)) : End ℂ (Fin n → ℂ) := L (LinearMap.toMatrix' a)ᵀ
theorem tp_L_eq_L_transpose (A : Mat n ℂ) : tp (L A) = L Aᵀ := by
  show L (LinearMap.toMatrix' (Matrix.toLin' A))ᵀ = _
  rw [LinearMap.toMatrix'_toLin']
theorem L_add (A B : Mat n ℂ) : L (A + B) = L A + L B := Matrix.mulVecLin_add A B
theorem L_one : L (1 : Mat n ℂ) = 1 := by simp [L, End.one_eq_id]
theorem L_neg (A : Mat n ℂ) : L (-A) = -L A := by
  exact LinearMap.ext fun v => by simp [Matrix.neg_mulVec]
theorem endTranspose_mul (a b : End ℂ (Fin n → ℂ)) : tp (a * b) = tp b * tp a := by
  obtain ⟨A, rfl⟩ := L_surj a
  obtain ⟨B, rfl⟩ := L_surj b
  rw [← P.L_mul, tp_L_eq_L_transpose, tp_L_eq_L_transpose, tp_L_eq_L_transpose, ← P.L_mul, Matrix.transpose_mul]
theorem endTranspose_one : tp (1 : End ℂ (Fin n → ℂ)) = 1 := by
  rw [← L_one, tp_L_eq_L_transpose, Matrix.transpose_one]
theorem endTranspose_add (a b : End ℂ (Fin n → ℂ)) : tp (a + b) = tp a + tp b := by
  obtain ⟨A, rfl⟩ := L_surj a
  obtain ⟨B, rfl⟩ := L_surj b
  rw [← L_add, tp_L_eq_L_transpose, tp_L_eq_L_transpose, tp_L_eq_L_transpose, ← L_add, Matrix.transpose_add]
theorem endTranspose_smul (c : ℂ) (a : End ℂ (Fin n → ℂ)) : tp (c • a) = c • tp a := by
  obtain ⟨A, rfl⟩ := L_surj a
  rw [← L_smul, tp_L_eq_L_transpose, tp_L_eq_L_transpose, ← L_smul, Matrix.transpose_smul]
theorem tp_zero_eq_zero : tp (0 : End ℂ (Fin n → ℂ)) = 0 := by simpa using endTranspose_smul (0 : ℂ) (0 : End ℂ (Fin n → ℂ))
theorem tp_neg_eq_neg (a : End ℂ (Fin n → ℂ)) : tp (-a) = -tp a := by
  obtain ⟨A, rfl⟩ := L_surj a
  rw [← L_neg, tp_L_eq_L_transpose, tp_L_eq_L_transpose, ← L_neg, Matrix.transpose_neg]
theorem endTranspose_sum {I : Type} (S : Finset I) (g : I → End ℂ (Fin n → ℂ)) : tp (∑ x ∈ S, g x) = ∑ x ∈ S, tp (g x) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, tp_zero_eq_zero]
  | insert a S h ih => rw [sum_insert h, sum_insert h, endTranspose_add, ih]
theorem endTranspose_pow (a : End ℂ (Fin n → ℂ)) (k : ℕ) : tp (a ^ k) = tp a ^ k := by
  induction k with
  | zero => simp [endTranspose_one]
  | succ k ih => rw [pow_succ, endTranspose_mul, ih, pow_succ']
theorem trace_endTranspose (a : End ℂ (Fin n → ℂ)) : LinearMap.trace ℂ _ (tp a) = LinearMap.trace ℂ _ a := by
  obtain ⟨A, rfl⟩ := L_surj a
  rw [tp_L_eq_L_transpose, L_trace, L_trace, Matrix.trace_transpose]
section
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
theorem inv_rel {R : Type} [Ring R] [Algebra E R] {x y m : R} {ν : E} (h1 : x * y = 1) (h2 : y * x = 1)
    (h : x * m = ν • (m * x)) (hν : ν ≠ 0) : y * m = ν⁻¹ • (m * y) := by
  have e : m * y = ν • (y * m) := by
    calc m * y = y * (x * m) * y := by rw [← mul_assoc y x m, h2, one_mul]
      _ = ν • (y * m * (x * y)) := by rw [h]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = ν • (y * m) := by rw [h1, mul_one]
  rw [e, smul_smul, inv_mul_cancel₀ hν, one_smul]
theorem comm_inv {R : Type} [Ring R] {x y d : R} (h1 : x * y = 1) (h2 : y * x = 1) (h : x * d = d * x) :
    y * d = d * y := by
  calc y * d = y * d * (x * y) := by rw [h1, mul_one]
    _ = y * (x * d) * y := by rw [h]; simp only [mul_assoc]
    _ = d * y := by rw [← mul_assoc y x d, h2, one_mul]
theorem st_inv {x y : End E V} (h1 : x * y = 1) (h2 : y * x = 1) {U : Submodule E V} (h : IsStableUnderEnd x U) : IsStableUnderEnd y U := fun v hv => by
  let r : U →ₗ[E] U := x.restrict h
  have inj : Function.Injective r := fun u u' e => by
    have e' : x u = x u' := congrArg Subtype.val e
    have := congrArg y e'
    have a : ∀ z, y (x z) = z := fun z => congr($h2 z)
    exact Subtype.ext (by simpa [a] using this)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨v, hv⟩
  have e : x u = v := congrArg Subtype.val hu
  have a : y (x u) = u := congr($h2 u)
  rw [← e, a]
  exact u.2
end
section
variable {R : Type} [Ring R] [Algebra ℂ R]
theorem g_rel {a m : R} {ν : ℂ} (t : a * m = ν • (m * a)) : a * -m = ν • (-m * a) := by rw [mul_neg, neg_mul, t, smul_neg]
theorem g_l {a b : R} {c : ℂ} (t : a * b = c • b) : -a * b = (-c) • b := by rw [neg_mul, t, neg_smul]
theorem g_r {a b : R} {c : ℂ} (t : b * a = c • b) : b * -a = (-c) • b := by rw [mul_neg, t, neg_smul]
theorem neg_commutator_eq_two_mul_neg {a b : R} (t : a * b = b * a + (a + a)) : -b * -a = -a * -b + 2 * -a := by
  simp only [neg_mul_neg, two_mul]; rw [t]; abel
theorem g_hf {a b : R} (t : a * b = b * a + -(a + a)) : -b * -a = -a * -b - 2 * -a := by
  simp only [neg_mul_neg, two_mul]; rw [t]; abel
theorem neg_commutator_eq_neg {a b c : R} (t : c * a = a * c + b) : -a * -c = -c * -a + -b := by
  simp only [neg_mul_neg]; rw [t]; abel
theorem g_c {a b : R} (t : b * a = a * b) : a * -b = -b * a := by rw [mul_neg, neg_mul, t]
end
theorem telescoping_sum_weights (ν : ℂ) (a j : ℕ) : (∑ i : Fin (a + 1), ((if -(2 * ((i : ℕ) : ℤ) - (a : ℤ)) = (j : ℤ) then ν ^ (i : ℕ) else 0) -
    ν * if -(2 * ((i : ℕ) : ℤ) - (a : ℤ)) = (j : ℤ) + 2 then ν ^ (i : ℕ) else 0)) = if a = j then 1 else 0 := by
  let u : ℕ → ℂ := fun i => if -(2 * (i : ℤ) - (a : ℤ)) = (j : ℤ) then ν ^ i else 0
  have e : ∀ i : ℕ, (if -(2 * (i : ℤ) - (a : ℤ)) = (j : ℤ) then ν ^ i else 0) -
      ν * (if -(2 * (i : ℤ) - (a : ℤ)) = (j : ℤ) + 2 then ν ^ i else 0) = u i - u (i + 1) := fun i => by
    simp only [u]
    congr 1
    rw [mul_ite, mul_zero]
    exact if_congr (by push_cast; omega) (by ring) rfl
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (if -(2 * (i : ℤ) - (a : ℤ)) = (j : ℤ) then ν ^ i else 0) -
      ν * (if -(2 * (i : ℤ) - (a : ℤ)) = (j : ℤ) + 2 then ν ^ i else 0)) (a + 1), sum_congr rfl fun i _ => e i,
    sum_range_sub']
  have h1 : u (a + 1) = 0 := if_neg (by push_cast; omega)
  have h0 : u 0 = if a = j then 1 else 0 := if_congr (by push_cast; omega) (by simp) rfl
  rw [h1, h0, sub_zero]
theorem primitiveTrace_contragredient {A B N : Mat n ℂ} {ν : ℂ} (hν : ν ≠ 0) (h1 : A * B = 1) (h2 : B * A = 1) (hn : L N ^ n = 0)
    (h : L A * L N = ν • (L N * L A)) {j : ℕ} (hj : j < n) :
    pr (L Bᵀ) (L (-Nᵀ)) j = ν ^ j * pr (L B) (L N) j := by
  have a1 : L A * L B = 1 := by rw [← P.L_mul, h1, L_one]
  have a2 : L B * L A = 1 := by rw [← P.L_mul, h2, L_one]
  obtain ⟨s, Pp, s1, s2, s3, J, s4⟩ := exists_equivariantJordanDecomposition₂ h hν
  obtain ⟨H, f, q, S, G, hq⟩ := J.sl2 hn
  obtain ⟨c1, -⟩ := hq s ν s3 s4
  have hb := inv_rel a1 a2 h hν
  have su : IsUnit s := by
    have := (s1.neg).isUnit_add_left_of_commute (u := L A) ⟨⟨_, _, a1, a2⟩, rfl⟩
      ((Commute.refl _).sub_left s2.symm).neg_left
    have e : L A + -(L A - s) = s := by abel
    rwa [e] at this
  obtain ⟨u, hu⟩ := su
  obtain ⟨t, st, ts⟩ : ∃ t, s * t = 1 ∧ t * s = 1 := ⟨_, by rw [← hu]; exact u.mul_inv, by rw [← hu]; exact u.inv_mul⟩
  have t3 := inv_rel st ts s3 hν
  have t4 : ∀ i, IsStableUnderEnd t (Pp i) := fun i => st_inv st ts (s4 i)
  have cH : t * H = H * t := comm_inv st ts c1
  obtain ⟨-, c2⟩ := hq t ν⁻¹ t3 t4
  have cb : L B * s = s * L B := comm_inv a1 a2 s2.eq
  have nbt : IsNilpotent (L B - t) := by
    have e : L B - t = -((L A - s) * (L B * t)) := by
      have e1 : s * (L B * t) = L B := by rw [← mul_assoc, ← cb, mul_assoc, st, mul_one]
      rw [sub_mul, ← mul_assoc (L A), a1, one_mul, e1]; abel
    have k1 : Commute (L A - s) (L B) := Commute.sub_left (a1.trans a2.symm) cb.symm
    have k2 : Commute (L A - s) t := Commute.sub_left (comm_inv st ts s2.symm.eq).symm (st.trans ts.symm)
    rw [e]
    exact ((k1.mul_right k2).isNilpotent_mul_right s1).neg
  have hr : ∀ y, y * L N = ν⁻¹ • (L N * y) → tp y * (-tp (L N)) = ν • ((-tp (L N)) * tp y) := fun y e => by
    have e2 : L N * y = ν • (y * L N) := by rw [e, smul_smul, mul_inv_cancel₀ hν, one_smul]
    have e3 := congrArg tp e2
    rw [endTranspose_mul, endTranspose_smul, endTranspose_mul] at e3
    exact g_rel e3
  have G' : Gr (-tp H) (fun x : EquivariantJordanDecomposition.JordanBlockIndex n => -(2 * ((x.2 : ℕ) : ℤ) - ((x.1 : ℕ) : ℤ))) (fun x => tp (q x)) := by
    refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · have := congrArg tp (G.r x)
      rw [endTranspose_mul, endTranspose_smul] at this
      rw [Int.cast_neg]; exact g_l this
    · have := congrArg tp (G.l x)
      rw [endTranspose_mul, endTranspose_smul] at this
      rw [Int.cast_neg]; exact g_r this
    · rw [← endTranspose_sum, G.sum, endTranspose_one]
  have S' : SlTwoRepresentations (-tp (L N)) (-tp H) (-tp f) := by
    refine ⟨?_, ?_, ?_, G'.fin⟩
    · have := congrArg tp S.he
      simp only [endTranspose_mul, endTranspose_add, two_mul] at this
      exact neg_commutator_eq_two_mul_neg this
    · have := congrArg tp S.hf
      simp only [endTranspose_mul, endTranspose_add, sub_eq_add_neg, tp_neg_eq_neg, two_mul] at this
      exact g_hf this
    · have := congrArg tp S.ef
      simp only [endTranspose_mul, endTranspose_add] at this
      exact neg_commutator_eq_neg this
  have cH' : tp t * (-tp H) = (-tp H) * tp t := by
    have := congrArg tp cH
    rw [endTranspose_mul, endTranspose_mul] at this
    exact g_c this
  have Ep := S'.primitiveTrace_eq_trace_sub_trace G' (hr t t3) hν cH' j
  have Tr : ∀ z : ℤ, LinearMap.trace ℂ _ (tp t * Gr.π (fun x : EquivariantJordanDecomposition.JordanBlockIndex n => -(2 * ((x.2 : ℕ) : ℤ) - ((x.1 : ℕ) : ℤ))) (fun x => tp (q x)) z) =
      ∑ x : EquivariantJordanDecomposition.JordanBlockIndex n, if -(2 * ((x.2 : ℕ) : ℤ) - ((x.1 : ℕ) : ℤ)) = z then ν⁻¹ ^ (x.2 : ℕ) * tO t (Pp x.1) else 0 := fun z => by
    simp only [Gr.π, mul_sum, map_sum, mul_ite, mul_zero, apply_ite (LinearMap.trace ℂ _), map_zero]
    refine sum_congr rfl fun x _ => if_congr Iff.rfl ?_ rfl
    rw [← endTranspose_mul, trace_endTranspose, LinearMap.trace_mul_comm, c2 x]
  have eN : L (-Nᵀ) = -tp (L N) := by rw [L_neg, tp_L_eq_L_transpose]
  have nil' : IsNilpotent (tp (L B) - tp t) := by
    have e : tp (L B) - tp t = tp (L B - t) := by rw [sub_eq_add_neg, ← tp_neg_eq_neg, ← endTranspose_add, ← sub_eq_add_neg]
    obtain ⟨k, hk⟩ := nbt
    refine ⟨k, ?_⟩
    rw [e, ← endTranspose_pow, hk, tp_zero_eq_zero]
  rw [eN, ← tp_L_eq_L_transpose B, primitiveTrace_eq_of_isNilpotent_sub (hr _ hb) (hr t t3) hν nil', Ep, Tr, Tr, primitiveTrace_eq_of_isNilpotent_sub hb t3 (inv_ne_zero hν) nbt,
    J.primitiveTrace_eq_pow_mul_trace t3 (inv_ne_zero hν) (t4 j), inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hν), one_mul,
    mul_sum, ← sum_sub_distrib, Fintype.sum_sigma]
  have key : ∀ a : Fin n, (∑ i : Fin ((a : ℕ) + 1), ((if -(2 * ((i : ℕ) : ℤ) - ((a : ℕ) : ℤ)) = (j : ℤ) then ν⁻¹ ^ (i : ℕ) * tO t (Pp a) else 0) -
      ν⁻¹ * if -(2 * ((i : ℕ) : ℤ) - ((a : ℕ) : ℤ)) = (j : ℤ) + 2 then ν⁻¹ ^ (i : ℕ) * tO t (Pp a) else 0)) =
      (if (a : ℕ) = j then 1 else 0) * tO t (Pp a) := fun a => by
    rw [← telescoping_sum_weights ν⁻¹ a j, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  refine (sum_congr rfl fun a _ => key a).trans ?_
  rw [sum_eq_single (⟨j, hj⟩ : Fin n)]
  · simp
  · intro b _ hb'
    rw [if_neg (fun e => hb' (Fin.ext e)), zero_mul]
  · simp
end CyclicBaseChange.A.SymmSquareLocalExactness
