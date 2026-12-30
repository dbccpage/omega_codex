import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.BaseField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z) (n : ℕ)

def planeY (K : Type) [Semiring K] : IteratedPowerSeries K := PowerSeries.C PowerSeries.X
def planeYPowerSum (N : ℕ) (f : ℕ → s.S.PS) : IteratedPowerSeries s.G.CC := ∑ i ∈ Finset.range N, planeY _ ^ i * levelLeafSeriesToPlane s n (f i)
def scalarMonomialBasePart (d : Fin s.S.g →₀ ℕ) : s.G.CC :=
  ((p : s.G.CC) ^ n * firstGaussVariable₂ s) ^ d 0 * ∏ l : Fin s.S.e, ((p : s.G.CC) ^ n * s.S.vr' l) ^ d l.succ
def planeCoeffPolynomial₂ (N : ℕ) (f : ℕ → s.S.PS) (k j : ℕ) : MvPolynomial (Fin s.S.e) s.G.CC :=
  ∑ i ∈ (Finset.range N).filter (· ≤ j),
    ∑ d ∈ (Finset.univ.finsuppAntidiag (k + (j - i))).filter (fun d : Fin s.S.g →₀ ℕ => d 0 = k),
      MvPolynomial.monomial (Finsupp.tail d) (MvPowerSeries.coeff d (f i) * scalarMonomialBasePart s n d)

theorem prod_levelSubstScalar_pow (d : Fin s.S.g →₀ ℕ) :
    ∏ t, levelSubstScalar s n t ^ d t = scalarMonomialBasePart s n d * ∏ l, transverseGaussVariable s l ^ d l.succ := by
  rw [Fin.prod_univ_succ, scalarMonomialBasePart, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [levelSubstScalar, Fin.cons_zero, Fin.cons_succ, mul_pow]

theorem eval_planeCoeffPolynomial₂ (N : ℕ) (f : ℕ → s.S.PS) (k j : ℕ) :
    MvPolynomial.eval (transverseGaussVariable s) (planeCoeffPolynomial₂ s n N f k j) = co (planeYPowerSum s n N f) k j := by
  unfold planeCoeffPolynomial₂ planeYPowerSum
  rw [map_sum, Finset.sum_filter, co, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [planeY, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hij
  · have := co_levelLeafSeriesToPlane s.S (levelSubstScalar s n) (f i) k (j - i)
    rw [co] at this
    rw [levelLeafSeriesToPlane, this, map_sum]
    refine Finset.sum_congr (by congr) fun d _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow, prod_levelSubstScalar_pow, mul_assoc]
    rfl
  · rfl

theorem scalarMonomialBasePart_mem_baseGaussField (d : Fin s.S.g →₀ ℕ) : scalarMonomialBasePart s n d ∈ baseGaussField s :=
  mul_mem (pow_mem (mul_mem (pow_mem (natCast_mem_baseGaussField s p) n) (gaussVariable_mem_baseGaussField s 0)) _)
    (prod_mem fun l _ => pow_mem (mul_mem (pow_mem (natCast_mem_baseGaussField s p) n) (vr_mem_baseGaussField s l)) _)

theorem coeff_planeCoeffPolynomial_mem_baseGaussField (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i d, MvPowerSeries.coeff d (f i) ∈ baseGaussField s) (k j : ℕ)
    (I : Fin s.S.e →₀ ℕ) : (planeCoeffPolynomial₂ s n N f k j).coeff I ∈ baseGaussField s := by
  classical
  unfold planeCoeffPolynomial₂
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  refine sum_mem fun i _ => ?_
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [CompatibilityTheory.MvPolynomial.coeff_monomial]
  split_ifs
  · exact mul_mem (hf i d) (scalarMonomialBasePart_mem_baseGaussField s n d)
  · exact zero_mem _

theorem coeff_planeCoeffPolynomial_tail₂ (N : ℕ) (f : ℕ → s.S.PS) {i0 : ℕ} (hi0 : i0 < N) (d0 : Fin s.S.g →₀ ℕ) :
    (planeCoeffPolynomial₂ s n N f (d0 0) (i0 + ∑ l : Fin s.S.e, d0 l.succ)).coeff (Finsupp.tail d0) =
      MvPowerSeries.coeff d0 (f i0) * scalarMonomialBasePart s n d0 := by
  classical
  have hd : ∀ d : Fin s.S.g →₀ ℕ, d 0 = d0 0 → Finsupp.tail d = Finsupp.tail d0 → d = d0 := by
    intro d h0 h1
    ext t
    refine Fin.cases h0 (fun l => ?_) t
    exact congrArg (fun m => m l) h1
  unfold planeCoeffPolynomial₂
  rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single i0]
  · rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single d0]
    · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
    · intro d hdm hne
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg fun h => hne (hd d (Finset.mem_filter.1 hdm).2 h)]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
      exact ⟨⟨by rw [Fin.sum_univ_succ, Nat.add_sub_cancel_left], Finset.subset_univ _⟩, rfl⟩
  · intro i hi hne
    rw [CompatibilityTheory.MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun d hdm => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
    intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hdm
    obtain rfl := hd d h2 h
    have h3 := (Finset.mem_finsuppAntidiag.1 h1).1
    rw [Fin.sum_univ_succ] at h3
    have h4 := (Finset.mem_filter.1 hi).2
    omega
  · intro h
    exfalso
    apply h
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.2 hi0, Nat.le_add_right _ _⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Norm
