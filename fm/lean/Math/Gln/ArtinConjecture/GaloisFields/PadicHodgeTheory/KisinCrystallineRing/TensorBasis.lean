import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.FiniteImage
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.KisinCrystallineQuotient
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

def piTensorBasis {K M : Type} [CommRing K] [AddCommGroup M] [Module K M] (n : ℕ) {d : ℕ}
    (e : Module.Basis (Fin d) K M) : Module.Basis (Fin (n * d)) K (Fin n → M) :=
  ((Pi.basis fun _ : Fin n => e).reindex (Equiv.sigmaEquivProd _ _)).reindex finProdFinEquiv

theorem piTensorBasis_apply {K M : Type} [CommRing K] [AddCommGroup M] [Module K M] {n d : ℕ}
    (e : Module.Basis (Fin d) K M) (i : Fin n) (k : Fin d) :
    piTensorBasis n e (finProdFinEquiv (i, k)) = Pi.single i (e k) := by
  simp [piTensorBasis]

theorem piTensorBasis_repr {K M : Type} [CommRing K] [AddCommGroup M] [Module K M] {n d : ℕ}
    (e : Module.Basis (Fin d) K M) (v : Fin n → M) (i : Fin n) (k : Fin d) :
    (piTensorBasis n e).repr v (finProdFinEquiv (i, k)) = e.repr (v i) k := by
  simp [piTensorBasis]

section
variable {A : Type} [CommRing A] [Algebra E A]
def restrictScalarsMatrix {n m : ℕ} (b : Module.Basis (Fin m) E A) (X : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin (n * m)) (Fin (n * m)) E :=
  LinearMap.toMatrix (piTensorBasis n b) (piTensorBasis n b) ((Matrix.toLin' X).restrictScalars E)

theorem restrictScalarsMatrix_apply {n m : ℕ} (b : Module.Basis (Fin m) E A) (X : Matrix (Fin n) (Fin n) A) (i j : Fin n)
    (a c : Fin m) : restrictScalarsMatrix b X (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      Algebra.leftMulMatrix b (X i j) a c := by
  rw [restrictScalarsMatrix, LinearMap.toMatrix_apply, piTensorBasis_apply, piTensorBasis_repr, Algebra.leftMulMatrix_eq_repr_mul]
  congr 2
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem restrictScalarsMatrix_mul {n m : ℕ} (b : Module.Basis (Fin m) E A) (X Y : Matrix (Fin n) (Fin n) A) :
    restrictScalarsMatrix b (X * Y) = restrictScalarsMatrix b X * restrictScalarsMatrix b Y := by
  simp only [restrictScalarsMatrix, Matrix.toLin'_mul, LinearMap.restrictScalars_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _
theorem restrictScalarsMatrix_one {n m : ℕ} (b : Module.Basis (Fin m) E A) : restrictScalarsMatrix b (1 : Matrix (Fin n) (Fin n) A) = 1 := by
  simp only [restrictScalarsMatrix, Matrix.toLin'_one]
  exact LinearMap.toMatrix_id _
def restrictScalarsMatrixHom₃ {n m : ℕ} (b : Module.Basis (Fin m) E A) :
    Matrix (Fin n) (Fin n) A →* Matrix (Fin (n * m)) (Fin (n * m)) E where
  toFun := restrictScalarsMatrix b
  map_one' := restrictScalarsMatrix_one b
  map_mul' := restrictScalarsMatrix_mul b
end

section
variable {A : Type} [CommRing A] [Algebra E A] {C : Type} [CommRing C] [Algebra ℤ_[p] C]

theorem quot_form (ι : C →+* A) (hι : ∀ z : ℤ_[p], ι (algebraMap ℤ_[p] C z) = algebraMap E A (zE E z))
    (span : ∀ a : A, ∃ k : ℕ, ∃ c : C, (p : A) ^ k * a = ι c) {d n m : ℕ}
    (e : Module.Basis (Fin d) ℤ_[p] C) (b : Module.Basis (Fin m) E A) :
    ∃ (q : Matrix (Fin (n * m)) (Fin (n * d)) E) (s : Matrix (Fin (n * d)) (Fin (n * m)) E), q * s = 1 ∧
      ∀ M : Matrix (Fin n) (Fin n) C, q * (BreuilKisin.LimitsOfData.rM e M).map (zE E) = restrictScalarsMatrix b (M.map ι) * q := by
  let ψ : Fin (n * d) → Fin n → A := fun J i => ι (BreuilKisin.LimitsOfData.bb n e J i)
  let qE : Matrix (Fin (n * m)) (Fin (n * d)) E := Matrix.of fun I J => (piTensorBasis n b).repr (ψ J) I
  have ιs : ∀ (z : ℤ_[p]) (c : C), ι (z • c) = zE E z • ι c := fun z c => by
    rw [Algebra.smul_def, map_mul, hι, Algebra.smul_def]
  have Q1 : ∀ w : Fin n → C, qE *ᵥ (fun J => zE E ((BreuilKisin.LimitsOfData.bb n e).repr w J)) =
      (piTensorBasis n b).repr (fun i => ι (w i)) := by
    intro w
    have : (fun i => ι (w i)) = ∑ J, zE E ((BreuilKisin.LimitsOfData.bb n e).repr w J) • ψ J := by
      conv_lhs => rw [← (BreuilKisin.LimitsOfData.bb n e).sum_repr w]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, map_sum, ιs, ψ]
    rw [this, map_sum]
    ext I
    simp only [Matrix.mulVec, dotProduct, qE, Matrix.of_apply, map_smul, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  choose k c hc using fun t : Fin m => span (b t)
  let sE : Matrix (Fin (n * d)) (Fin (n * m)) E := Matrix.of fun J I =>
    ((p : E) ^ k (finProdFinEquiv.symm I).2)⁻¹ *
      zE E ((BreuilKisin.LimitsOfData.bb n e).repr (Pi.single (finProdFinEquiv.symm I).1 (c (finProdFinEquiv.symm I).2)) J)
  have pE : (p : E) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨qE, sE, ?_, fun M => ?_⟩
  · ext I' I
    obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective I
    have col : (qE * sE) I' (finProdFinEquiv (i, t)) = ((p : E) ^ k t)⁻¹ *
        (qE *ᵥ (fun J => zE E ((BreuilKisin.LimitsOfData.bb n e).repr (Pi.single i (c t)) J))) I' := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, sE, Matrix.of_apply, Equiv.symm_apply_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => by ring
    have e2 : (fun i' => ι ((Pi.single i (c t) : Fin n → C) i')) = ((p : E) ^ k t) • piTensorBasis n b (finProdFinEquiv (i, t)) := by
      rw [piTensorBasis_apply]
      funext i'
      by_cases h : i' = i
      · subst h
        simp only [Pi.single_eq_same, Pi.smul_apply, Algebra.smul_def, map_pow, map_natCast]
        exact (hc t).symm
      · simp [Pi.single_eq_of_ne h]
    rw [col, Q1, e2, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ pE), one_mul, Matrix.one_apply, Finsupp.single_apply]
    simp only [eq_comm]
  · ext I J
    have e1 : ∀ J', BreuilKisin.LimitsOfData.rM e M J' J = (BreuilKisin.LimitsOfData.bb n e).repr (M *ᵥ BreuilKisin.LimitsOfData.bb n e J) J' := fun J' => by
      rw [BreuilKisin.LimitsOfData.rM, LinearMap.toMatrix_apply]; rfl
    have lhs : (qE * (BreuilKisin.LimitsOfData.rM e M).map (zE E)) I J = (piTensorBasis n b).repr (fun i => ι ((M *ᵥ BreuilKisin.LimitsOfData.bb n e J) i)) I := by
      rw [← Q1]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, e1]
    have rhs : (restrictScalarsMatrix b (M.map ι) * qE) I J = (piTensorBasis n b).repr ((M.map ι) *ᵥ ψ J) I := by
      rw [← Matrix.toLin'_apply, ← LinearMap.restrictScalars_apply E, ← LinearMap.toMatrix_mulVec_repr (piTensorBasis n b) (piTensorBasis n b)]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, restrictScalarsMatrix, qE, Matrix.of_apply]
    rw [lhs, rhs, show (fun i => ι ((M *ᵥ BreuilKisin.LimitsOfData.bb n e J) i)) = M.map ι *ᵥ ψ J from funext fun i => by
      simp only [ψ, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]]
end
end ArtinGaloisProofs.KisinCrystallineQuotient
