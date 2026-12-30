import Gln.ForMathlib.Compatibility02.Lemmas

open MvPolynomial

namespace Derivation

section Semiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

theorem matrix_map_mul {l m o : Type*} [Fintype m] (δ : Derivation R A A) (M : Matrix l m A)
    (N : Matrix m o A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]

theorem comp_mulVec {l m : Type*} [Fintype m] (δ : Derivation R A A)
    (M : Matrix l m A) (x : m → A) :
    δ ∘ M.mulVec x = (M.map δ).mulVec x + M.mulVec (δ ∘ x) :=
  congr(($(δ.matrix_map_mul M (.replicateCol Unit x))).col ())

theorem apply_mem_of_smul_mem [AddCommMonoid M] [Module A M] [Module R M] {σ : Type*} [SetLike σ M]
    [AddSubmonoidClass σ M] (D : Derivation R A M) {s : Set A} {a : A} {N : σ}
    (ha : a ∈ Algebra.adjoin R s) (stable : ∀ x ∈ Algebra.adjoin R s, ∀ m ∈ N, x • m ∈ N)
    (generators : ∀ x ∈ s, D x ∈ N) : D a ∈ N := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact generators x hx
  | algebraMap c => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul x y x_mem y_mem hx hy =>
    rw [D.leibniz]
    exact add_mem (stable x x_mem _ hy) (stable y y_mem _ hx)

end Semiring

variable {R A B M ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M]

theorem leibniz_finsetProd [DecidableEq ι] (D : Derivation R A M) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      add_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (by grind), Finset.prod_insert (by simp [ha]), mul_smul]

theorem apply_prod_zpow {K : Type*} [Field K] [Algebra R K] (δ : Derivation R K K) {ξ : ι → K}
    (hξ : ∀ i, ξ i ≠ 0) (a : ι → ℤ) (s : Finset ι) :
    δ (∏ l ∈ s, ξ l ^ a l) = (∑ l ∈ s, a l * (δ (ξ l) / ξ l)) * ∏ l ∈ s, ξ l ^ a l := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, δ.leibniz, ih, leibniz_zpow, zpow_sub_one₀ (hξ i)]
    simp only [zsmul_eq_mul, smul_eq_mul]
    ring

theorem apply_det [Fintype ι] [DecidableEq ι] (D : Derivation R A A) (N : Matrix ι ι A) :
    D N.det = (N.adjugate * N.map D).trace := by
  have term (σ : Equiv.Perm ι) (j b) :
      ∏ l, N.updateCol j b (σ l) l = (∏ l ∈ Finset.univ.erase j, N (σ l) l) * b (σ j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self,
      Finset.prod_congr rfl fun l hl ↦ Matrix.updateCol_ne (Finset.ne_of_mem_erase hl)]
  calc D N.det = ∑ j, (N.updateCol j fun i ↦ D (N i j)).det := by
        simp only [Matrix.det_apply, term, Finset.sum_comm (γ := ι)]
        simp [Units.smul_def, D.leibniz_finsetProd, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun j _ ↦ congrFun (N.cramer_eq_adjugate_mulVec _) j

section Logarithmic

variable {K σ : Type*} [Field K] [Algebra R K] (D : Derivation R K K) {a b : K}

theorem logDeriv_mul (ha : a ≠ 0) (hb : b ≠ 0) : D (a * b) / (a * b) = D a / a + D b / b := by
  simp [field, add_comm]

theorem logDeriv_zpow (a : K) (n : ℤ) : D (a ^ n) / a ^ n = n * (D a / a) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp [D.leibniz_zpow]
  · simp [D.leibniz_zpow, zpow_sub_one₀ ne, field]

theorem logDeriv_inv (a : K) : D a⁻¹ / a⁻¹ = -(D a / a) := by
  simpa using D.logDeriv_zpow a (-1)

end Logarithmic

section Graph

variable (T : Type*) [CommRing T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [Module T M]
  [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [IsScalarTower R T M] [IsScalarTower A T M]

def toTrivSqZeroExt (D : Derivation R A M) : A →ₐ[R] TrivSqZeroExt T M where
  toFun a := (algebraMap A T a, D a)
  map_one' := TrivSqZeroExt.ext (map_one _) D.map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext (map_zero _) D.map_zero
  map_add' a b := TrivSqZeroExt.ext (map_add ..) (D.map_add a b)
  map_mul' a b := TrivSqZeroExt.ext (map_mul ..) <| (D.leibniz a b).trans <| by
    rw [← algebraMap_smul T a, ← algebraMap_smul T b, ← op_smul_eq_smul (algebraMap A T b)]
    rfl
  commutes' r :=
    TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply R A T r).symm (D.map_algebraMap r)

@[simp] theorem toTrivSqZeroExt_apply (D : Derivation R A M) (a : A) :
    D.toTrivSqZeroExt T a = .inl (algebraMap A T a) + .inr (D a) :=
  (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm

end Graph

theorem map_aeval_eq_sum_pderiv [Fintype ι] (D : Derivation R A M) (x : ι → A)
    (P : MvPolynomial ι R) : D (aeval x P) = ∑ i, aeval x (pderiv i P) • D (x i) := by
  classical
  induction P using MvPolynomial.induction_on <;>
    simp [*, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul,
      Pi.single_apply, apply_ite]

theorem apply_aeval_of_dual [Fintype ι] [DecidableEq ι] (D : Derivation R A A) {x : ι → A} {i : ι}
    (dual : ∀ j, D (x j) = if i = j then 1 else 0) (P : MvPolynomial ι R) :
    D (aeval x P) = aeval x (pderiv i P) := by
  simp [D.map_aeval_eq_sum_pderiv, dual]

theorem _root_.IsAlgebraic.exists_aeval_derivative_ne_zero {B C : Type*} [CommRing B]
    [IsDomain B] [CharZero B] [CommRing C] [Algebra B C] [FaithfulSMul B C] {x : C}
    (hx : IsAlgebraic B x) : ∃ p : Polynomial B, p.aeval x = 0 ∧ p.derivative.aeval x ≠ 0 := by
  obtain ⟨p, ⟨ne, root⟩, least⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p : Polynomial B ↦ p ≠ 0 ∧ p.aeval x = 0) Polynomial.natDegree hx
  have nonconstant : p.natDegree ≠ 0 :=
    (Polynomial.natDegree_pos_of_aeval_root ne root (by simp)).ne'
  have lower := Polynomial.natDegree_derivative_lt nonconstant
  exact ⟨p, root, fun root' ↦
    lower.not_ge (least ⟨Polynomial.derivative_ne_zero.2 nonconstant, root'⟩ lower.le)⟩

theorem apply_mem_of_mem_span [CommRing B] [Algebra A B] [Module R B] (D : Derivation R A B)
    {s : Set A} {J : Ideal B} (subset : s ⊆ J.comap (algebraMap A B)) (apply_mem : ∀ x ∈ s, D x ∈ J)
    {x : A} (hx : x ∈ Ideal.span s) : D x ∈ J := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact apply_mem x hx
  | zero => simp
  | add x y _ _ hx hy => simpa using J.add_mem hx hy
  | smul a x mem hx =>
    rw [smul_eq_mul, D.leibniz, Algebra.smul_def, Algebra.smul_def]
    exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_right _ (Ideal.span_le.2 subset mem))

theorem apply_mem_pow (D : Derivation R A A) (I : Ideal A) (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    D a ∈ I ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun x y hx hy ↦ ?_
    · rw [D.leibniz]
      exact add_mem (Ideal.mul_mem_right _ _ hx) ((pow_succ' I n).ge (Ideal.mul_mem_mul hy (ih hx)))
    · simpa using add_mem hx hy

theorem apply_mem_of_mem_adjoin (D : Derivation R A A) {B : Subalgebra R A} {G : Set A}
    (hGB : G ⊆ B) (hD : ∀ g ∈ G, D g ∈ B) {a : A} (ha : a ∈ Algebra.adjoin R G) : D a ∈ B :=
  D.apply_mem_of_smul_mem ha (fun _ hx _ hm ↦ mul_mem (Algebra.adjoin_le hGB hx) hm) hD

theorem pow_mul_apply_mem (δ : Derivation R A A) {S : Subalgebra R A} {u x : A} {s r e : ℕ}
    (hu : u ∈ S) (keeps : ∀ x ∈ S, u ^ s * δ x ∈ S) (pole : u ^ (r + 1) * x ∈ S)
    (le : s + r + 2 ≤ e) : u ^ e * δ x ∈ S := by
  have leibniz : u ^ (s + r + 2) * δ x =
      u * (u ^ s * δ (u ^ (r + 1) * x)) - (r + 1) • (u ^ (r + 1) * x * (u ^ s * δ u)) := by
    simp [Derivation.leibniz_pow]
    ring
  rw [← pow_sub_mul_pow u le, mul_assoc, leibniz]
  exact mul_mem (pow_mem hu _) <|
    sub_mem (mul_mem hu (keeps _ pole)) (nsmul_mem (mul_mem pole (keeps u hu)) _)

def restrictSubalgebra {σ : Type*} [SetLike σ A] [SubsemiringClass σ A] (D : Derivation R A A)
    (B : σ) [Algebra R B] [IsScalarTower R B A] (hB : ∀ a ∈ B, D a ∈ B) : Derivation R B B where
  toFun a := ⟨D a, hB a a.2⟩
  map_add' a b := Subtype.ext (D.map_add a b)
  map_smul' c a := by
    have coe_smul (b : B) : ((c • b : B) : A) = c • (b : A) :=
      (IsScalarTower.toAlgHom R B A).toLinearMap.map_smul c b
    ext
    simp [coe_smul]
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (D.leibniz a b)

def extendScalars (S : Type*) [CommRing S] [Algebra S A] [Module S M] [IsScalarTower S A M]
    (D : Derivation R A M) (kills : ∀ c : S, D (algebraMap S A c) = 0) : Derivation S A M :=
  { D with map_smul' c a := by simp [Algebra.smul_def, kills] }

@[simp] theorem coe_extendScalars (S : Type*) [CommRing S] [Algebra S A] [Module S M]
    [IsScalarTower S A M] (D : Derivation R A M) (kills : ∀ c : S, D (algebraMap S A c) = 0) :
    ⇑(D.extendScalars S kills) = D := rfl

end Derivation

noncomputable def MvPolynomial.coeffDerivation {σ R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) : Derivation R (MvPolynomial σ A) (MvPolynomial σ A) :=
  .mk'
    { toFun := AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom
      map_add' F G := by ext; simp
      map_smul' c F := by ext; simp }
    fun F G ↦ by
      classical
      ext α
      simp [mul_comm G, coeff_mul, Finset.sum_add_distrib, mul_comm (G.coeff _)]

theorem MvPowerSeries.exists_derivation_coeff_eq (σ : Type*) {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (δ : Derivation R A A) :
    ∃ δ' : Derivation R (MvPowerSeries σ A) (MvPowerSeries σ A),
      ∀ f α, (δ' f).coeff α = δ (f.coeff α) := by
  classical
  let l : MvPowerSeries σ A →ₗ[R] MvPowerSeries σ A := δ.toLinearMap.compLeft _
  have coeff_eq (f α) : (l f).coeff α = δ (f.coeff α) := rfl
  refine ⟨.mk' l fun f g => ?_, coeff_eq⟩
  rw [smul_eq_mul, smul_eq_mul, mul_comm g]
  ext α
  simp [coeff_eq, MvPowerSeries.coeff_mul, Finset.sum_add_distrib, mul_comm (δ _)]
