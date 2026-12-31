import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Defs
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open AdelicSymplecticBasics (Pl Fv toV)
open scoped Topology
noncomputable section
namespace ArtinAllFieldsLemmas.TriangularLevelData

section ldu
variable {R : Type} [CommRing R]

theorem lx (I : Ideal R) (hI : ∀ x ∈ I, IsUnit (1 + x)) : ∀ {n : ℕ} (g : Matrix (Fin n) (Fin n) R),
    (∀ i j, g i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) →
    ∃ L X : Matrix (Fin n) (Fin n) R, g = L * X ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ j, L j j = 1) ∧
      (∀ i j, L i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) ∧ (∀ i j, j < i → X i j = 0) ∧
      (∀ i j, X i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) := by
  intro n
  induction n with
  | zero => exact fun g _ => ⟨1, 1, Matrix.ext fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro g hg
    have h00 := hg 0 0
    obtain ⟨u, hu⟩ : ∃ u, u * g 0 0 = 1 := by
      have h := hI _ h00
      rw [one_apply_eq, add_sub_cancel] at h
      exact h.exists_left_inv
    have hr : ∀ i : Fin n, g i.succ 0 ∈ I := fun i => by
      simpa [one_apply, Fin.succ_ne_zero] using hg i.succ 0
    have hc : ∀ i : Fin n, g 0 i.succ ∈ I := fun i => by
      simpa [one_apply, (Fin.succ_ne_zero i).symm] using hg 0 i.succ
    obtain ⟨L', X', e, l0, l1, lI, x0, xI⟩ := ih (Matrix.of fun i j => g i.succ j.succ - g i.succ 0 * u * g 0 j.succ)
      (fun i j => by
        have h1 := I.sub_mem (hg i.succ j.succ) (I.mul_mem_left (g i.succ 0 * u) (hc j))
        simpa [one_apply, sub_right_comm] using h1)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (Fin.cases (Fin.cases 1 fun _ => 0)
      fun i => Fin.cases (g i.succ 0 * u) (L' i))
    let X : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (Fin.cases (g 0)
      fun i => Fin.cases 0 (X' i))
    refine ⟨L, X, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      rw [mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [L, X]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp [L, X, mul_assoc, hu]
        · have h := congrFun (congrFun e i) j
          rw [mul_apply] at h
          simp only [Matrix.of_apply] at h
          simp [L, X, ← h]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [L]
      exact l0 i j
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [L, l1]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [L]
      · simp [L, one_apply, (Fin.succ_ne_zero j).symm]
      · simpa [L, one_apply, Fin.succ_ne_zero] using I.mul_mem_right u (hr i)
      · simpa [L, one_apply] using lI i j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [X]
      exact x0 i j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa [X] using h00
      · simpa [X, one_apply, (Fin.succ_ne_zero j).symm] using hc j
      · simp [X, one_apply, Fin.succ_ne_zero]
      · simpa [X, one_apply] using xI i j

theorem exists_lower_diagonal_upper_factorisation (I : Ideal R) (hI : ∀ x ∈ I, IsUnit (1 + x)) {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (hg : ∀ i j, g i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) :
    ∃ L D U : GL (Fin n) R, g = L.val * D.val * U.val ∧ (∀ i j, i < j → L.val i j = 0) ∧ (∀ j, L.val j j = 1) ∧
      (∀ i j, L.val i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) ∧ D.val.IsDiag ∧
      (∀ i j, D.val i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) ∧ (∀ i j, j < i → U.val i j = 0) ∧
      (∀ j, U.val j j = 1) ∧ (∀ i j, U.val i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) := by
  obtain ⟨L, X, e, l0, l1, lI, x0, xI⟩ := lx I hI g hg
  have hu : ∀ i, IsUnit (X i i) := fun i => by
    have h := hI _ (xI i i)
    rwa [one_apply_eq, add_sub_cancel] at h
  choose d hd using hu
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ↑(d i)⁻¹ * X i j
  have u1 : ∀ j, U j j = 1 := fun j => by simp [U, ← hd j]
  have u0 : ∀ i j, j < i → U i j = 0 := fun i j h => by simp [U, x0 i j h]
  have hLu : IsUnit L := by
    rw [isUnit_iff_isUnit_det, det_of_lowerTriangular L (fun i j h => l0 i j h)]
    simp [l1]
  have hUu : IsUnit U := by
    rw [isUnit_iff_isUnit_det, det_of_upperTriangular (fun i j h => u0 i j h)]
    simp [u1]
  have hDu : IsUnit (diagonal fun i => X i i) := by
    rw [isUnit_iff_isUnit_det, det_diagonal]
    exact IsUnit.prod_iff.2 fun i _ => ⟨d i, hd i⟩
  refine ⟨hLu.unit, hDu.unit, hUu.unit, ?_, l0, l1, lI, isDiag_diagonal _, ?_, u0, u1, ?_⟩
  · rw [IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec, mul_assoc, e]
    congr 1
    ext i j
    rw [diagonal_mul]
    simp [U, ← hd i]
  · intro i j
    rcases eq_or_ne i j with rfl | h
    · simpa using xI i i
    · simp [h]
  · intro i j
    rcases eq_or_ne i j with rfl | h
    · simp [u1]
    · have h1 := xI i j
      simp only [one_apply_ne h, sub_zero] at h1
      simpa [U, h] using I.mul_mem_left (↑(d i)⁻¹ : R) h1

end ldu

variable {E : Type} [Field E] [NumberField E] {N p b : ℕ}

theorem norm_p [Fact p.Prime] {w : Pl E} (h : (p : 𝓞 E) ∈ w.asIdeal) : ‖(p : Fv E w)‖ < 1 := by
  have e := (FinitePlace.norm_lt_one_iff_mem E w (p : 𝓞 E)).2 h
  simpa using e

theorem p_ne [Fact p.Prime] (w : Pl E) : (p : Fv E w) ≠ 0 := by
  rw [← map_natCast (algebraMap E (Fv E w)), ne_eq, _root_.map_eq_zero]
  exact Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out)

theorem finite_above [Fact p.Prime] : {w : Pl E | (p : 𝓞 E) ∈ w.asIdeal}.Finite := by
  have h := Ideal.finite_factors (R := 𝓞 E) (I := Ideal.span {(p : 𝓞 E)})
    (by simpa using (Nat.Prime.ne_zero (Fact.out : p.Prime)))
  exact h.subset fun w hw => by simpa [Ideal.dvd_span_singleton] using hw

def IsCongruentOneModPrimePower (p b : ℕ) (w : Pl E) (g : Matrix (Fin N) (Fin N) (Fv E w)) : Prop :=
  ∀ i j, ∃ y ∈ w.adicCompletionIntegers E, g i j = (if i = j then 1 else 0) + (p : Fv E w) ^ b * y

theorem IsCongruentOneModPrimePower.one (w : Pl E) : IsCongruentOneModPrimePower p b w (1 : Matrix (Fin N) (Fin N) (Fv E w)) := fun i j =>
  ⟨0, zero_mem _, by simp [one_apply]⟩

theorem IsCongruentOneModPrimePower.entry {w : Pl E} {g : Matrix (Fin N) (Fin N) (Fv E w)} (h : IsCongruentOneModPrimePower p b w g) (j : Fin N) :
    ∃ y ∈ w.adicCompletionIntegers E, g j j = 1 + (p : Fv E w) ^ b * y := by
  obtain ⟨y, hy, e⟩ := h j j
  exact ⟨y, hy, by simpa using e⟩

theorem exists_ldu_of_congruent_one [Fact p.Prime] (hb : 0 < b) {w : Pl E} (hw : (p : 𝓞 E) ∈ w.asIdeal)
    {g : GL (Fin N) (Fv E w)} (hg : IsCongruentOneModPrimePower p b w g.val) :
    g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧ ∃ L D U : GL (Fin N) (Fv E w), g = L * D * U ∧
      (∀ i j, i < j → L.val i j = 0) ∧ (∀ j, L.val j j = 1) ∧ IsCongruentOneModPrimePower p b w L.val ∧
      D.val.IsDiag ∧ IsCongruentOneModPrimePower p b w D.val ∧ U.val.BlockTriangular id ∧ (∀ j, U.val j j = 1) ∧ IsCongruentOneModPrimePower p b w U.val := by
  let O := w.adicCompletionIntegers E
  let I : Ideal O := Ideal.span {(p : O) ^ b}
  have hI : ∀ x ∈ I, IsUnit (1 + x) := by
    intro x hx
    have hp : (p : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro hu
      obtain ⟨y, hy⟩ := hu.exists_left_inv
      have e := congrArg (fun z : O => ‖(z : Fv E w)‖) hy
      simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one, SubringClass.coe_natCast] at e
      nlinarith [(SymplecticTransfer.mem_int_iff _).1 y.2, norm_p (p := p) hw, norm_nonneg (p : Fv E w), norm_nonneg (y : Fv E w)]
    have hx' : x ∈ IsLocalRing.maximalIdeal O := by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hp b hb)
    refine IsLocalRing.notMem_maximalIdeal.1 fun h => ?_
    have h1 := (IsLocalRing.maximalIdeal O).sub_mem h hx'
    rw [add_sub_cancel_right] at h1
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal O).ne_top h1
  choose y hy e using hg
  let g' : Matrix (Fin N) (Fin N) O := 1 + Matrix.of fun i j => (p : O) ^ b * ⟨y i j, hy i j⟩
  obtain ⟨L, D, U, eg, l0, l1, lI, dd, dI, u0, u1, uI⟩ := exists_lower_diagonal_upper_factorisation I hI g' (fun i j => by
    simp only [g', Matrix.add_apply, add_sub_cancel_left, Matrix.of_apply]
    exact I.mul_mem_right _ (Ideal.mem_span_singleton_self _))
  let φ : GL (Fin N) O →* GL (Fin N) (Fv E w) := GeneralLinearGroup.map O.subtype
  have hP : ∀ M : GL (Fin N) O, (∀ i j, M.val i j - (1 : Matrix (Fin N) (Fin N) O) i j ∈ I) →
      IsCongruentOneModPrimePower p b w (φ M).val := by
    intro M hM i j
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hM i j)
    refine ⟨z, z.2, ?_⟩
    have h1 := congrArg (fun x : O => (x : Fv E w)) hz
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast] at h1
    show ((M.val i j : O) : Fv E w) = _
    rw [mul_comm, h1]
    by_cases h : i = j <;> simp [one_apply, h]
  have e' : g = φ (L * D * U) := by
    refine Units.ext ?_
    show g.val = ((L * D * U).val).map O.subtype
    rw [Units.val_mul, Units.val_mul, ← eg]
    ext i j
    rw [e i j]
    simp only [g', Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, one_apply]
    split_ifs <;> simp
  refine ⟨e' ▸ SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (SymplecticTransfer.mem_int_iff _).1 ((L * D * U).val i j).2,
    fun i j => ?_⟩, φ L, φ D, φ U, by rw [e', map_mul, map_mul], ?_, ?_, hP L lI, ?_, hP D dI, ?_, ?_, hP U uI⟩
  · rw [← map_inv]
    exact (SymplecticTransfer.mem_int_iff _).1 (((L * D * U)⁻¹).val i j).2
  · exact fun i j h => by show ((L.val i j : O) : Fv E w) = 0; simp [l0 i j h]
  · exact fun j => by show ((L.val j j : O) : Fv E w) = 1; simp [l1 j]
  · exact fun i j h => by show ((D.val i j : O) : Fv E w) = 0; simp [dd h]
  · exact fun i j h => by show ((U.val i j : O) : Fv E w) = 0; simp [u0 i j h]
  · exact fun j => by show ((U.val j j : O) : Fv E w) = 1; simp [u1 j]

end ArtinAllFieldsLemmas.TriangularLevelData
