import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.RealTrace
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
set_option autoImplicit false
open Complex
open scoped ComplexConjugate Matrix ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.LocalFactorExponentialIdentity

theorem log1 {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun m : ℕ+ => y ^ (m : ℕ) / (m : ℕ)) (-Complex.log (1 - y)) := by
  have h0 := Complex.hasSum_taylorSeries_neg_log hy
  exact (Function.Injective.hasSum_iff (f := fun n : ℕ => y ^ n / n) PNat.coe_injective
      (fun n hn => by
        have : n = 0 := by
          by_contra hne
          exact hn ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
        subst this; simp)).2 h0

def SumNegLogOneSub (M : Multiset ℂ) : ℂ := (M.map fun y => -Complex.log (1 - y)).sum

theorem hasSum_powerSum_div_and_prod_one_sub_eq_exp_via_log (M : Multiset ℂ) (hM : ∀ y ∈ M, ‖y‖ < 1) :
    HasSum (fun m : ℕ+ => (M.map (· ^ (m : ℕ))).sum / (m : ℕ)) (SumNegLogOneSub M) ∧
      (M.map (1 - ·)).prod = Complex.exp (-SumNegLogOneSub M) := by
  induction M using Multiset.induction_on with
  | empty => simp [SumNegLogOneSub]
  | cons y M ih =>
    have hy : ‖y‖ < 1 := hM y (Multiset.mem_cons_self y M)
    obtain ⟨h1, h2⟩ := ih (fun z hz => hM z (Multiset.mem_cons_of_mem hz))
    refine ⟨?_, ?_⟩
    · have := (log1 hy).add h1
      simp only [SumNegLogOneSub, Multiset.map_cons, Multiset.sum_cons] at this ⊢
      convert this using 1
      funext m; rw [add_div]
    · have hne : 1 - y ≠ 0 := by
        intro h; have : y = 1 := by linear_combination -h
        rw [this] at hy; simp at hy
      simp only [SumNegLogOneSub, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at h2 ⊢
      rw [h2, neg_add, Complex.exp_add, neg_neg, Complex.exp_log hne]

theorem psum_bind (A T : Multiset ℂ) (X : ℂ) (m : ℕ) :
    ((A.bind fun α => T.map fun t => α * t * X).map (· ^ m)).sum =
      ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum A m * ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum T m * X ^ m := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum
  rw [Multiset.map_bind, Multiset.sum_bind]
  have e : ∀ α : ℂ, ((T.map fun t => α * t * X).map (· ^ m)).sum = α ^ m * ((T.map (· ^ m)).sum * X ^ m) := by
    intro α
    rw [Multiset.map_map, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left]
    congr 1; apply Multiset.map_congr rfl; intro t _
    simp only [Function.comp_apply]; ring
  simp_rw [e]
  rw [Multiset.sum_map_mul_right]; ring

theorem log_pdet_eq_exp_neg_psum_series (A T : Multiset ℂ) (X : ℂ) (h : ∀ α ∈ A, ∀ t ∈ T, ‖α * t * X‖ < 1) :
    ∃ L, HasSum (fun m : ℕ+ => ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum A m * ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum T m * X ^ (m : ℕ) / (m : ℕ)) L ∧
      ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.pairEulerPolynomial₂ A T X = Complex.exp (-L) := by
  set M := A.bind fun α => T.map fun t => α * t * X with hMdef
  have hM : ∀ y ∈ M, ‖y‖ < 1 := by
    intro y hy
    obtain ⟨α, hα, hy⟩ := Multiset.mem_bind.1 hy
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
    exact h α hα t ht
  obtain ⟨h1, h2⟩ := hasSum_powerSum_div_and_prod_one_sub_eq_exp_via_log M hM
  refine ⟨SumNegLogOneSub M, ?_, ?_⟩
  · convert h1 using 2 with m
    rw [hMdef, psum_bind]
  · rw [← h2]; unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.pairEulerPolynomial₂
    rw [hMdef, Multiset.map_bind]
    simp only [Multiset.map_map, Function.comp_def]

theorem root_norm {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (hZ : star Z * Z = 1) {t : ℂ}
    (ht : t ∈ Z.charpoly.roots) : ‖t‖ = 1 := by
  have hr : Z.charpoly.IsRoot t := (Polynomial.mem_roots'.1 ht).2
  have hdet : (Matrix.scalar (Fin N) t - Z).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hr
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hZv : Z *ᵥ v = t • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0, Matrix.scalar_apply]; ext i; simp [Matrix.mulVec_diagonal]
  have e1 : star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, hZ,
      Matrix.one_mulVec]
  rw [hZv, star_smul] at e1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at e1
  have hne : star v ⬝ᵥ v ≠ 0 := fun h0 => hv (dotProduct_star_self_eq_zero.1 h0)
  have e2 : star t * t = 1 := by
    have : (star t * t - 1) * (star v ⬝ᵥ v) = 0 := by linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  have e3 : ‖t‖ ^ 2 = 1 := by
    have := congrArg Complex.re e2
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    exact_mod_cast this
  nlinarith [norm_nonneg t]

theorem psum_inv (ts : Multiset ℂ) (h : ∀ t ∈ ts, ‖t‖ = 1) (m : ℕ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum (ts.map (·⁻¹)) m = conj (ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum ts m) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum
  rw [Multiset.map_map, map_multiset_sum, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro t ht
  simp only [Function.comp_apply, map_pow]
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h t ht]; simp

theorem charpoly_conj_gl₂ {K : Type} [Field K] {d : ℕ} (Q : GL (Fin d) K) (A : Matrix (Fin d) (Fin d) K) :
    (TameTaylorWilesSystems.PowerSumTriangular.conjugation₂ Q A).charpoly = A.charpoly := by
  rw [TameTaylorWilesSystems.PowerSumTriangular.conjugation₂, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj Q A

theorem roots_charpoly_of_upperTriangular {K : Type} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (hM : M.BlockTriangular id) :
    M.charpoly.roots = (Finset.univ.val.map fun i => M i i) := by
  rw [Matrix.charpoly_of_isUpperTriangular M hM]
  have : (∏ i : Fin d, (Polynomial.X - Polynomial.C (M i i))) =
      ((Finset.univ.val.map fun i => M i i).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem roots_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (A ^ k).charpoly.roots = A.charpoly.roots.map (· ^ k) := by
  obtain ⟨Q, hQ⟩ := TameTaylorWilesSystems.PowerSumTriangular.tri d A
  have hk : (TameTaylorWilesSystems.PowerSumTriangular.conjugation₂ Q A ^ k).BlockTriangular id := hQ.pow k
  rw [← charpoly_conj_gl₂ Q (A ^ k), ← TameTaylorWilesSystems.PowerSumTriangular.matrixConj_pow, ← charpoly_conj_gl₂ Q A, roots_charpoly_of_upperTriangular _ hk, roots_charpoly_of_upperTriangular _ hQ, Multiset.map_map]
  congr 1
  funext i
  exact TameTaylorWilesSystems.PowerSumTriangular.upperTriangular_pow_diag hQ k i

theorem psum_roots {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum Z.charpoly.roots m = (Z ^ m).trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, roots_pow]; rfl

theorem psum_conj {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum (Z.map (starRingEnd ℂ)).charpoly.roots m = conj (Z ^ m).trace := by
  rw [psum_roots, ← Matrix.map_pow, ← AddMonoidHom.map_trace]

end ArtinGaloisProofs.LocalFactorExponentialIdentity
