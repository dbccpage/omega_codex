import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraitOperators
open ArtinAllFields.EF.BlockStep₂

variable {Λ K₀ k 𝔅 ι σ : Type} [CommRing Λ] [Field K₀] [Field k] [Ring 𝔅] [Algebra k 𝔅] {h : ℕ}

def phiHat (x₀ : Λ →+* K₀) (M : ι → Matrix (Fin h) (Fin h) K₀) :
    MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι) →+* Matrix (Fin h) (Fin h) (MvPolynomial σ K₀) :=
  MonoidAlgebra.liftNCRingHom ((algebraMap (MvPolynomial σ K₀) (Matrix (Fin h) (Fin h) (MvPolynomial σ K₀))).comp (MvPolynomial.map x₀))
    (FreeMonoid.lift fun ν => (M ν).map MvPolynomial.C) fun a _ => Algebra.commutes (R := MvPolynomial σ K₀) (MvPolynomial.map x₀ a) _

def psiHat (f : Λ →+* k) (s : σ → k) (v : ι → 𝔅) : MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι) →+* 𝔅 :=
  MonoidAlgebra.liftNCRingHom ((algebraMap k 𝔅).comp (MvPolynomial.eval₂Hom f s)) (FreeMonoid.lift v)
    fun a _ => Algebra.commutes (R := k) (MvPolynomial.eval₂Hom f s a) _

def coeffW (t : MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι)) (ν : σ →₀ ℕ) : List ι →₀ Λ :=
  Finsupp.mapRange (MvPolynomial.coeff ν) (CompatibilityTheory.MvPolynomial.coeff_zero ν) t.coeff

theorem wordEval_coeffW_eq_sum {C 𝔄 : Type} [Semiring 𝔄] [SMul C 𝔄] (a : Λ → C) (V : ι → 𝔄)
    (t : MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι)) (ν : σ →₀ ℕ) (h0 : ∀ y : 𝔄, a 0 • y = 0) :
    evalWords a V (coeffW t ν) = t.coeff.sum fun w b => a (MvPolynomial.coeff ν b) • ((FreeMonoid.toList w).map V).prod := by
  unfold evalWords coeffW
  exact Finsupp.sum_mapRange_index (fun _ => h0 _)

theorem phiHat_apply (x₀ : Λ →+* K₀) (M : ι → Matrix (Fin h) (Fin h) K₀) (t : MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι)) :
    phiHat x₀ M t = t.coeff.sum fun w b => algebraMap _ _ (MvPolynomial.map x₀ b) * ((FreeMonoid.toList w).map M).prod.map MvPolynomial.C := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single t]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  show MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single w _) = _
  rw [MonoidAlgebra.liftNC_single]
  congr 1
  rw [FreeMonoid.lift_apply, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]; rfl

theorem coeff_phiHat (x₀ : Λ →+* K₀) (M : ι → Matrix (Fin h) (Fin h) K₀) (t : MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι))
    (ν : σ →₀ ℕ) (i j : Fin h) : MvPolynomial.coeff ν (phiHat x₀ M t i j) = evalWords x₀ M (coeffW t ν) i j := by
  rw [phiHat_apply, wordEval_coeffW_eq_sum _ _ _ _ (fun _ => by simp)]
  simp only [Finsupp.sum, Matrix.sum_apply, CompatibilityTheory.MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, smul_eq_mul, mul_comm, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map, mul_comm]

theorem psiHat_apply (f : Λ →+* k) (s : σ → k) (v : ι → 𝔅) (t : MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι)) :
    psiHat f s v t = t.coeff.sum fun w b => MvPolynomial.eval₂ f s b • ((FreeMonoid.toList w).map v).prod := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single t]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  show MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single w _) = _
  rw [MonoidAlgebra.liftNC_single, FreeMonoid.lift_apply, Algebra.smul_def]; rfl

theorem phiHat_single (x₀ : Λ →+* K₀) (M : ι → Matrix (Fin h) (Fin h) K₀) (w : FreeMonoid ι) (b : MvPolynomial σ Λ) :
    phiHat x₀ M (MonoidAlgebra.single w b) = algebraMap _ _ (MvPolynomial.map x₀ b) * ((FreeMonoid.toList w).map M).prod.map MvPolynomial.C := by
  rw [phiHat_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem psiHat_single (f : Λ →+* k) (s : σ → k) (v : ι → 𝔅) (w : FreeMonoid ι) (b : MvPolynomial σ Λ) :
    psiHat f s v (MonoidAlgebra.single w b) = MvPolynomial.eval₂ f s b • ((FreeMonoid.toList w).map v).prod := by
  rw [psiHat_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem psiHat_eq_zero (x₀ : Λ →+* K₀) (f : Λ →+* k) (s : σ → k) (M : ι → Matrix (Fin h) (Fin h) K₀) (v : ι → 𝔅)
    (rt : ∀ Q : List ι →₀ Λ, evalWords x₀ M Q = 0 → evalWords f v Q = 0) (t : MonoidAlgebra (MvPolynomial σ Λ) (FreeMonoid ι))
    (ht : phiHat x₀ M t = 0) : psiHat f s v t = 0 := by
  have hQ : ∀ ν, evalWords f v (coeffW t ν) = 0 := fun ν => rt _ (Matrix.ext fun i j => by
    rw [← coeff_phiHat, ht]; simp)
  classical
  set S := t.coeff.support.biUnion fun w => (t.coeff w).support
  have e1 : ∀ w, MvPolynomial.eval₂ f s (t.coeff w) = ∑ ν ∈ S, f ((t.coeff w).coeff ν) * ∏ i ∈ ν.support, s i ^ ν i := by
    intro w
    by_cases hw : w ∈ t.coeff.support
    · rw [MvPolynomial.eval₂_eq]
      refine Finset.sum_subset (fun ν hν => Finset.mem_biUnion.2 ⟨w, hw, hν⟩) fun ν _ hν => ?_
      rw [MvPolynomial.notMem_support_iff.1 hν, map_zero, zero_mul]
    · rw [Finsupp.notMem_support_iff.1 hw]; simp
  rw [psiHat_apply]
  unfold Finsupp.sum
  simp_rw [e1, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ν _ => ?_
  have := hQ ν
  rw [wordEval_coeffW_eq_sum _ _ _ _ (fun _ => by simp)] at this
  unfold Finsupp.sum at this
  calc ∑ w ∈ t.coeff.support, (f ((t.coeff w).coeff ν) * ∏ i ∈ ν.support, s i ^ ν i) • ((FreeMonoid.toList w).map v).prod
      = (∏ i ∈ ν.support, s i ^ ν i) • ∑ w ∈ t.coeff.support, f ((t.coeff w).coeff ν) • ((FreeMonoid.toList w).map v).prod := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ => ?_; rw [mul_comm, mul_smul]
    _ = 0 := by rw [this, smul_zero]

end ArtinAllFieldsProofs.TraitOperators
