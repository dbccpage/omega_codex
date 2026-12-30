import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIntegrability
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralFubini.LocallyConstantFamily
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepZero
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

section alg
variable {n r j : ℕ}

theorem test_act {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {h h' : Matrix (Fin n) (Fin n) Q.x.K} (h1 : h * h' = 1) (h2 : h' * h = 1) :
    Q.Test ω (fun s => Φ (Q.act s h)) := by
  obtain ⟨h0, ⟨V, hV, hinv⟩, hcs, hz⟩ := hΦ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    refine h0 _ fun hS => hs ?_
    have := ArtinGaloisProofs.TestFunctionAverage.act_mem_symmetricSpace₆ Q (g := h') (by rw [Matrix.inv_eq_right_inv h2, h1]) hS
    rwa [ArtinGaloisProofs.TestFunctionAverage.act_mul, h1, ArtinGaloisProofs.TestFunctionAverage.act_one] at this
  · have f : Continuous fun v : Matrix (Fin n) (Fin n) Q.x.K => h' * v * h :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine ⟨_, f.continuousAt.preimage_mem_nhds (by
      show V ∈ 𝓝 (h' * 1 * h)
      rwa [Matrix.mul_one, h2]), fun s g hg => ?_⟩
    show Φ (Q.act (Q.act s g) h) = Φ (Q.act s h)
    rw [← hinv (Q.act s h) _ hg, ArtinGaloisProofs.TestFunctionAverage.act_mul, ArtinGaloisProofs.TestFunctionAverage.act_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h1, Matrix.one_mul]
  · refine HasCompactSupport.intro (hcs.isCompact.image (f := fun t => Q.act t h') ?_) fun s hs => ?_
    · exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const :
        Continuous fun t : Matrix (Fin n) (Fin n) Q.x.K => h'⁻¹ * t * Q.entrywiseConjugate h')
    · by_contra hne
      exact hs ⟨Q.act s h, subset_tsupport _ hne, by
        simp only [ArtinGaloisProofs.TestFunctionAverage.act_mul, h1, ArtinGaloisProofs.TestFunctionAverage.act_one]⟩
  · intro a s
    show Φ (Q.act (Q.act s ((a : Q.x.K) • 1)) h) = _ * Φ (Q.act s h)
    rw [ArtinGaloisProofs.TestFunctionAverage.act_mul, Matrix.smul_mul, Matrix.one_mul,
      show ((a : Q.x.K) • h) = h * ((a : Q.x.K) • (1 : Matrix (Fin n) (Fin n) Q.x.K)) by
        rw [Matrix.mul_smul, Matrix.mul_one], ← ArtinGaloisProofs.TestFunctionAverage.act_mul, hz]

def R (n r j : ℕ) (x : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Matrix.of fun i c => if h : i.val + 1 = j ∧ c.val < r then x ⟨c.val, h.2⟩ else 0
def C (n r j : ℕ) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Matrix.of fun i c => if h : c.val = j ∧ i.val < r then z ⟨i.val, h.2⟩ else 0

theorem nRow_eq (hj : r < j) (x : Fin r → Q.x.K) : Q.nRow n r j x = 1 + R Q n r j x := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nRow, R, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases h : i = c
  · subst h
    rw [if_pos rfl, if_pos rfl, dif_neg (by omega), add_zero]
  · simp [h]

theorem nCol_eq (hj : r ≤ j) (z : Fin r → Q.x.K) : Q.nCol n r j z = 1 + C Q n r j z := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nCol, C, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases h : i = c
  · subst h
    rw [if_pos rfl, if_pos rfl, dif_neg (by omega), add_zero]
  · simp [h]

theorem rowMatrix_mul_rowMatrix_eq_zero (hj : r < j) (x y : Fin r → Q.x.K) : R Q n r j x * R Q n r j y = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [R, Matrix.of_apply]
  by_cases h1 : i.val + 1 = j ∧ l.val < r
  · rw [dif_neg (c := l.val + 1 = j ∧ c.val < r) (by omega), mul_zero]
  · rw [dif_neg h1, zero_mul]

theorem nRow_mul (hj : r < j) (x y : Fin r → Q.x.K) :
    Q.nRow n r j x * Q.nRow n r j y = Q.nRow n r j (x + y) := by
  rw [nRow_eq Q hj, nRow_eq Q hj, nRow_eq Q hj, mul_add, mul_one, add_mul, one_mul, rowMatrix_mul_rowMatrix_eq_zero Q hj, add_zero, add_assoc]
  congr 1
  refine Matrix.ext fun i c => ?_
  simp only [R, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
  split_ifs <;> simp

theorem nRow_zero : Q.nRow n r j 0 = 1 := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nRow, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem nRow_cont : Continuous (Q.nRow n r j) := by
  refine continuous_matrix fun i c => ?_
  simp only [QL.nRow, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem ul_mul_R_eq_R (hj : r < j) (hjn : j ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) (x : Fin r → Q.x.K) :
    Q.ul n a * R Q n r j x = R Q n r j x := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
  · rw [show Q.ul n a i ⟨j - 1, by omega⟩ = if i = ⟨j - 1, by omega⟩ then 1 else 0 by
      simp only [QL.ul, Matrix.of_apply]; rw [dif_neg (by simp; omega)]]
    simp only [R, Matrix.of_apply]
    by_cases hi : i = ⟨j - 1, by omega⟩
    · subst hi
      simp
    · rw [if_neg hi, zero_mul, dif_neg]
      intro h
      exact hi (Fin.ext (by simp; omega))
  · intro b _ hb
    simp only [R, Matrix.of_apply]
    rw [dif_neg, mul_zero]
    intro h
    exact hb (Fin.ext (by simp; omega))
  · simp

theorem R_mul_ul (hj : r < j) (hrn : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) (y : Fin r → Q.x.K) :
    R Q n r j y * Q.ul n a = R Q n r j (y ᵥ* a) := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 = j
  · by_cases hc : c.val < r
    · simp only [R, Matrix.of_apply, dif_pos (And.intro hi hc)]
      rw [Matrix.vecMul, dotProduct]
      symm
      refine Fintype.sum_of_injective (Fin.castLE hrn) (Fin.castLE_injective hrn) _ _ ?_ ?_
      · intro b hb
        have : ¬ b.val < r := fun h => hb ⟨⟨b.val, h⟩, rfl⟩
        rw [dif_neg (by omega), zero_mul]
      · intro b
        simp [QL.ul, hi, hc]
    · simp only [R, Matrix.of_apply, dif_neg (show ¬ (i.val + 1 = j ∧ c.val < r) by omega)]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < r
      · rw [show Q.ul n a b c = 0 by
          simp only [QL.ul, Matrix.of_apply]; rw [dif_neg (by omega), if_neg (fun h => by subst h; omega)], mul_zero]
      · rw [dif_neg (by omega), zero_mul]
  · simp only [R, Matrix.of_apply, dif_neg (show ¬ (i.val + 1 = j ∧ c.val < r) by omega)]
    exact Finset.sum_eq_zero fun b _ => by rw [dif_neg (by omega), zero_mul]

theorem ul_mul_nRow (hj : r < j) (hjn : j ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) (hb : b * a = 1)
    (x : Fin r → Q.x.K) : Q.ul n a * Q.nRow n r j x = Q.nRow n r j (x ᵥ* b) * Q.ul n a := by
  rw [nRow_eq Q hj, nRow_eq Q hj, mul_add, add_mul, mul_one, one_mul, ul_mul_R_eq_R Q hj hjn,
    R_mul_ul Q hj (by omega), Matrix.vecMul_vecMul, hb, Matrix.vecMul_one]

theorem ul_mul_C_eq_C_mulVec (hj : r ≤ j) (hjn : j < n) (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K) :
    Q.ul n a * C Q n r j z = C Q n r j (a *ᵥ z) := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply]
  by_cases hc : c.val = j
  · by_cases hi : i.val < r
    · simp only [C, Matrix.of_apply, dif_pos (And.intro hc hi)]
      rw [Matrix.mulVec, dotProduct]
      symm
      refine Fintype.sum_of_injective (Fin.castLE (by omega : r ≤ n)) (Fin.castLE_injective _) _ _ ?_ ?_
      · intro b hb
        have : ¬ b.val < r := fun h => hb ⟨⟨b.val, h⟩, rfl⟩
        rw [dif_neg (by omega), mul_zero]
      · intro b
        simp [QL.ul, hi, hc]
    · simp only [C, Matrix.of_apply, dif_neg (show ¬ (c.val = j ∧ i.val < r) by omega)]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < r
      · simp only [QL.ul, Matrix.of_apply]
        rw [dif_neg (by omega), if_neg (fun h => by subst h; omega), zero_mul]
      · rw [dif_neg (by omega), mul_zero]
  · simp only [C, Matrix.of_apply, dif_neg (show ¬ (c.val = j ∧ i.val < r) by omega)]
    exact Finset.sum_eq_zero fun b _ => by rw [dif_neg (by omega), mul_zero]

theorem C_mul_ul (hj : r ≤ j) (hjn : j < n) (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K) :
    C Q n r j z * Q.ul n a = C Q n r j z := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j, hjn⟩ : Fin n)]
  · rw [show Q.ul n a ⟨j, hjn⟩ c = if (⟨j, hjn⟩ : Fin n) = c then 1 else 0 by
      simp only [QL.ul, Matrix.of_apply]; rw [dif_neg (by simp; omega)]]
    simp only [C, Matrix.of_apply]
    by_cases hc : (⟨j, hjn⟩ : Fin n) = c
    · subst hc
      simp
    · rw [if_neg hc, mul_zero, dif_neg]
      intro h
      exact hc (Fin.ext (by simp; omega))
  · intro b _ hb
    simp only [C, Matrix.of_apply]
    rw [dif_neg, zero_mul]
    intro h
    exact hb (Fin.ext (by simp; omega))
  · simp

theorem ul_mul_nCol (hj : r ≤ j) (hjn : j < n) (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K) :
    Q.ul n a * Q.nCol n r j z = Q.nCol n r j (a *ᵥ z) * Q.ul n a := by
  rw [nCol_eq Q hj, nCol_eq Q hj, mul_add, add_mul, mul_one, one_mul, ul_mul_C_eq_C_mulVec Q hj hjn, C_mul_ul Q hj hjn]

end alg
end ArtinGaloisProofs.InertOrbitStepZero
