import Mathlib

open Matrix
noncomputable section
namespace TranscendenceDegreeOne.E.CD
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem ex_lift {σ R B : Type} [CommRing R] [Ring B] (f : R →+* B) (x : σ → B) (hx : ∀ u b, b * x u = x u * b) :
    ∃ F : MvPolynomial σ R →+* B, (∀ r, F (.C r) = f r) ∧ ∀ u, F (.X u) = x u := by
  let Z := Subring.centralizer (Set.range f)
  let f₁ : R →+* Z := f.codRestrict _ fun r => by rintro _ ⟨r', rfl⟩; rw [← map_mul, ← map_mul, mul_comm]
  let f₂ : R →+* Subring.center Z := f₁.codRestrict _ fun r => Subring.mem_center_iff.2 fun z => Subtype.ext (z.2 _ ⟨r, rfl⟩).symm
  refine ⟨(Z.subtype.comp (Subring.center Z).subtype).comp (MvPolynomial.eval₂Hom f₂ fun u =>
    ⟨⟨x u, fun b _ => hx u b⟩, Subring.mem_center_iff.2 fun z => Subtype.ext (hx u z)⟩), fun r => ?_, fun u => ?_⟩
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]; rfl
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']; rfl
def cj {B : Type} [Ring B] (u : Bˣ) : B →+* B where
  toFun x := u * x * u⁻¹
  map_one' := by simp
  map_mul' := by simp [mul_assoc]
  map_zero' := by simp
  map_add' := by simp [mul_add, add_mul]
theorem unitConjugation_apply {B : Type} [Ring B] (u : Bˣ) (x) : cj u x = u.1 * x * u⁻¹.1 := rfl

variable {G β γ R : Type} [Fintype G] [DecidableEq G] [Fintype β] [DecidableEq β] [CommRing R] (ι : G ↪ β)
def inc (R : Type) [CommRing R] : Matrix β G R := fun x a => if x = ι a then 1 else 0
omit [Fintype G] [DecidableEq G] in
theorem mul_inc (T : Matrix γ β R) (x a) : (T * inc ι R) x a = T x (ι a) := by simp [Matrix.mul_apply, inc]
omit [Fintype G] [DecidableEq G] in
theorem inc_mul (T : Matrix β γ R) (x a) : ((inc ι R)ᵀ * T) a x = T (ι a) x := by simp [Matrix.mul_apply, inc]
omit [Fintype G] in
theorem inc_inc : (inc ι R)ᵀ * inc ι R = 1 := by ext a b; simp [inc_mul, inc, one_apply]
omit [DecidableEq G] [Fintype β] in
theorem off_l {x} (h : x ∉ Set.range ι) (T : Matrix G γ R) (y) : (inc ι R * T) x y = 0 :=
  Finset.sum_eq_zero fun a _ => mul_eq_zero_of_left (if_neg fun e => h ⟨a, e.symm⟩) _
omit [DecidableEq G] [Fintype β] in
theorem off_r {x} (h : x ∉ Set.range ι) (T : Matrix γ G R) (y) : (T * (inc ι R)ᵀ) y x = 0 :=
  Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (if_neg fun e => h ⟨a, e.symm⟩)
def eb (E : Matrix G G R) (r : R) : Matrix β β R := inc ι R * E * (inc ι R)ᵀ + r • (1 - inc ι R * (inc ι R)ᵀ)
variable {E E' Λ : Matrix G G R} {r r' : R} {T : Matrix β β R}
theorem ii (X : Matrix G γ R) : (inc ι R)ᵀ * (inc ι R * X) = X := by rw [← Matrix.mul_assoc, inc_inc, Matrix.one_mul]
theorem extendByScalar_mul : eb ι E r * eb ι E' r' = eb ι (E * E') (r * r') := by
  simp only [eb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ii, Matrix.one_mul,
    Matrix.mul_one, sub_self, smul_zero, add_zero, zero_add, sub_zero, add_sub_cancel_left, smul_smul, mul_comm r]
omit [Fintype β] in
theorem extendByScalar_one : eb ι (1 : Matrix G G R) 1 = 1 := by simp [eb]
omit [DecidableEq G] [Fintype β] in
theorem extendByScalar_zero : eb ι (0 : Matrix G G R) 0 = 0 := by simp [eb]
omit [DecidableEq G] [Fintype β] in
theorem extendBlock_sum {J : Type} [Fintype J] (E : J → Matrix G G R) (r : J → R) : ∑ i, eb ι (E i) (r i) = eb ι (∑ i, E i) (∑ i, r i) := by
  simp only [eb, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
theorem extendBlock_apply_range (a b) : eb ι E r (ι a) (ι b) = E a b := by
  rw [← inc_mul ι (eb ι E r), ← mul_inc ι (_ * _)]
  simp only [eb, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc, ii, Matrix.mul_one, sub_self, smul_zero, add_zero, inc_inc]
omit [DecidableEq G] [Fintype β] in
theorem extendBlock_apply_of_not_mem_range {x x'} (h : x ∉ Set.range ι ∨ x' ∉ Set.range ι) : eb ι E r x x' = if x = x' then r else 0 := by
  rcases h with h | h
  · simp [eb, Matrix.mul_assoc, off_l ι h, one_apply]
  · simp [eb, off_r ι h, one_apply]
theorem forall_entry_extendBlock (P : R → Prop) (a : ∀ x y, P (E x y)) (b : P r) (z : P 0) (x x') : P (eb ι E r x x') := by
  by_cases h : x ∉ Set.range ι ∨ x' ∉ Set.range ι
  · rw [extendBlock_apply_of_not_mem_range ι h]; split_ifs; exacts [b, z]
  · push Not at h
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := h
    rw [extendBlock_apply_range]; exact a x y
omit [DecidableEq G] in
theorem commute_extendByScalar (a : (inc ι R)ᵀ * T = Λ * (inc ι R)ᵀ) (b : T * inc ι R = inc ι R * Λ) (h : Λ * E = E * Λ) : Commute (eb ι E r) T := by
  have b' : ∀ X : Matrix G β R, T * (inc ι R * X) = inc ι R * (Λ * X) := fun X => by rw [← Matrix.mul_assoc, b, Matrix.mul_assoc]
  change _ * _ = _ * _
  simp only [eb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a, b', Matrix.one_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc Λ, h, Matrix.mul_assoc]
open Classical in
theorem extendBlock_one_zero_eq_diagonal : eb ι (1 : Matrix G G R) 0 = diagonal fun x => if x ∈ Set.range ι then 1 else 0 := by
  ext x x'
  by_cases h : x ∉ Set.range ι ∨ x' ∉ Set.range ι
  · rw [extendBlock_apply_of_not_mem_range ι h, ite_self, diagonal_apply]
    split_ifs with e e'
    · exact (h.elim id (e ▸ id) e').elim
    all_goals rfl
  · push Not at h
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := h
    simp [extendBlock_apply_range, one_apply, diagonal_apply]
theorem blk_of {S : Type} [CommRing S] (f : R →+* S) {T : Matrix β β S} (h : Commute ((eb ι (1 : Matrix G G R) 0).map f) T) {x x'}
    (n : ¬(x ∈ Set.range ι ↔ x' ∈ Set.range ι)) : T x x' = 0 := by
  have := congrFun₂ h.eq x x'
  rw [extendBlock_one_zero_eq_diagonal, diagonal_map (map_zero f), diagonal_mul, mul_diagonal] at this
  by_cases a : x ∈ Set.range ι
  · have b : x' ∉ Set.range ι := fun b => n (iff_of_true a b)
    rwa [if_pos a, if_neg b, map_one, map_zero, one_mul, mul_zero] at this
  · have b : x' ∈ Set.range ι := by_contra fun b => n (iff_of_false a b)
    rw [if_pos b, if_neg a, map_one, map_zero, zero_mul, mul_one] at this
    exact this.symm
theorem ex_U {s : Matrix G β R} {s' : Matrix β G R} (a : s * s' = 1) (b : s * inc ι R = 1) : ∃ U : (Matrix β β R)ˣ,
    (inc ι R)ᵀ * U.1 = s ∧ (∀ x ∉ Set.range ι, ∀ y, U.1 x y = (1 - s' * s : Matrix β β R) x y) ∧ ∀ (M : Matrix β β R) (Λ : Matrix G G R), s * M = Λ * s → s' * Λ = M * s' →
      (inc ι R)ᵀ * cj U M = Λ * (inc ι R)ᵀ ∧ cj U M * inc ι R = inc ι R * Λ := by
  have a' : ∀ X : Matrix G β R, s * (s' * X) = X := fun X => by rw [← Matrix.mul_assoc, a, Matrix.one_mul]
  have b' : ∀ X : Matrix G β R, s * (inc ι R * X) = X := fun X => by rw [← Matrix.mul_assoc, b, Matrix.one_mul]
  have e : (s' * (inc ι R)ᵀ + (1 - inc ι R * s)) * (inc ι R * s + (1 - inc ι R * (inc ι R)ᵀ) * (1 - s' * s)) = 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ii, a', b', Matrix.one_mul, Matrix.mul_one]; abel
  have p : (inc ι R)ᵀ * (inc ι R * s + (1 - inc ι R * (inc ι R)ᵀ) * (1 - s' * s)) = s := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ii, Matrix.one_mul, Matrix.mul_one]; abel
  refine ⟨⟨_, _, mul_eq_one_comm.1 e, e⟩, p, fun x h y => ?_, fun M Λ u u' => ⟨?_, ?_⟩⟩
  · simp only [Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply, off_l ι h, zero_add, sub_zero]
  · rw [unitConjugation_apply, Units.inv_mk, Units.val_mk, Units.val_mk]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, p, u]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, a', b', Matrix.mul_one, sub_self, add_zero]
  · rw [unitConjugation_apply, Units.inv_mk, Units.val_mk, Units.val_mk]
    have : (s' * (inc ι R)ᵀ + (1 - inc ι R * s)) * inc ι R = s' := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, inc_inc, b, Matrix.one_mul, Matrix.mul_one, sub_self, add_zero]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, ← u', ← Matrix.mul_assoc]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul 1 (s' * s), a, Matrix.one_mul, Matrix.mul_one, sub_self, Matrix.mul_zero, add_zero]

end TranscendenceDegreeOne.E.CD
