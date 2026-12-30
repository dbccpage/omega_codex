import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Gen

variable {K : Type} [CommRing K] {h : ℕ}

theorem multiIndexTotalDegree_eq_degree₂ (L : Fin h →₀ ℕ) : multiIndexTotalDegree L = L.degree := by
  unfold multiIndexTotalDegree
  rw [Finsupp.degree_apply]
  rfl

theorem coeff_prod_lt {m : ℕ} (F : MvPowerSeries (Fin h) K) (g : Fin m → MvPowerSeries (Fin h) K)
    (hg : ∀ k, constantCoeff (g k) = 0) {L : Fin h →₀ ℕ} {M : Fin m →₀ ℕ} (hLM : L.degree < M.degree) :
    coeff L (F * ∏ k, g k ^ M k) = 0 := by
  apply coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (le_order_mul.trans' (le_add_self))
  refine lt_of_lt_of_le ?_ (le_order_prod _ _)
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun k _ => le_order_pow_of_constantCoeff_eq_zero (M k) (hg k))
  rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum]
  exact_mod_cast hLM

def exponentBoxIic {m : ℕ} (n : ℕ) : Finset (Fin m →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => n)

theorem mem_exponentBoxIic_of_degree_le {m n : ℕ} {N : Fin m →₀ ℕ} (hN : N.degree ≤ n) : N ∈ exponentBoxIic n := by
  unfold exponentBoxIic
  rw [Finset.mem_Iic]
  intro i
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  refine le_trans ?_ hN
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f := fun j => N j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem coeff_mul_subst {m : ℕ} (F : MvPowerSeries (Fin h) K) (G : MvPowerSeries (Fin m) K)
    (a : Fin m → MvPowerSeries (Fin h) K) (ha : ∀ k, constantCoeff (a k) = 0) (L : Fin h →₀ ℕ) :
    coeff L (F * subst a G) =
      ∑ N ∈ exponentBoxIic L.degree, coeff N G * coeff L (F * ∏ k, a k ^ N k) := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have hfin : ∀ e : Fin h →₀ ℕ, e.degree ≤ L.degree → coeff e (subst a G) =
      ∑ N ∈ exponentBoxIic L.degree, coeff N G * coeff e (∏ k, a k ^ N k) := by
    intro e he
    rw [coeff_subst hs, finsum_eq_sum_of_support_subset (s := exponentBoxIic L.degree)]
    · refine Finset.sum_congr rfl fun N _ => ?_
      rw [smul_eq_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    · intro N hN
      rw [Function.mem_support] at hN
      apply mem_exponentBoxIic_of_degree_le
      by_contra hlt
      push Not at hlt
      apply hN
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      have := coeff_prod_lt 1 a ha (lt_of_le_of_lt he hlt)
      rw [one_mul] at this
      rw [this, smul_zero]
  rw [coeff_mul]
  have e1 : ∀ q ∈ antidiagonal L, coeff q.1 F * coeff q.2 (subst a G) =
      ∑ N ∈ exponentBoxIic L.degree, coeff N G * (coeff q.1 F * coeff q.2 (∏ k, a k ^ N k)) := by
    intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hle : q.2.degree ≤ L.degree := by
      rw [← hq, map_add]; exact Nat.le_add_left _ _
    rw [hfin q.2 hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [← Finset.mul_sum, coeff_mul]

end Gen

variable (p : ℕ) [Fact p.Prime] {h R : ℕ}

def twistedSubstEntryCoeff (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (i j : Fin R)
    (L M : Fin h →₀ ℕ) : ℤ_[p] :=
  coeff L (U σ i j * ∏ k, galoisSubstSeries p a σ k ^ M k)

variable {p}

theorem twistedSubstEntryCoeff_lt (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (i j : Fin R)
    {L M : Fin h →₀ ℕ} (hLM : L.degree < M.degree) : twistedSubstEntryCoeff p a U σ i j L M = 0 :=
  coeff_prod_lt _ _ (galoisSubstSeries_const a σ) hLM

theorem twistedSubstEntryCoeff_mul (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) {σ τ : padicInertiaSubgroup p}
    (ha : a (σ * τ) = a τ * a σ) (hU : U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    (i j : Fin R) (L M : Fin h →₀ ℕ) :
    twistedSubstEntryCoeff p a U (σ * τ) i j L M =
      ∑ k, ∑ N ∈ exponentBoxIic L.degree, twistedSubstEntryCoeff p a U σ i k L N * twistedSubstEntryCoeff p a U τ k j N M := by
  have hPz : ∀ l, galoisSubstSeries p a (σ * τ) l = galoisSubst p a σ (galoisSubstSeries p a τ l) := by
    intro l
    apply mvPowerSeries_map_injective (φ := (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) (fun _ _ h => Subtype.ext h)
    rw [map_galoisSubstSeries, map_galoisSubst_eq_subst, map_galoisSubstSeries, matrixSubstSeriesOver_comp, ha]
  unfold twistedSubstEntryCoeff
  rw [hU]
  simp only [hPz, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : U σ i k * galoisSubst p a σ (U τ k j) * ∏ l, galoisSubst p a σ (galoisSubstSeries p a τ l) ^ M l =
      U σ i k * galoisSubst p a σ (U τ k j * ∏ l, galoisSubstSeries p a τ l ^ M l) := by
    rw [galoisSubst_ringHom, map_mul, map_prod]
    simp only [map_pow, mul_assoc]
  rw [e]
  unfold galoisSubst
  rw [coeff_mul_subst _ _ _ (galoisSubstSeries_const a σ)]
  refine Finset.sum_congr rfl fun N _ => ?_
  ring

section Mat

variable {K : Type} [NormedField K] [MulSemiringAction (padicInertiaSubgroup p) K]

def twistedSubstMatrix (ι : ℤ_[p] →+* K) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (v : K) (σ : padicInertiaSubgroup p) :
    Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → K :=
  fun x y => v ^ x.2.degree * ((σ • v) ^ y.2.degree)⁻¹ * ι (twistedSubstEntryCoeff p a U σ x.1 y.1 x.2 y.2)

theorem twistedSubstMatrix_lt (ι : ℤ_[p] →+* K) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (v : K) (σ : padicInertiaSubgroup p)
    {x y : Fin R × (Fin h →₀ ℕ)} (hxy : x.2.degree < y.2.degree) : twistedSubstMatrix ι a U v σ x y = 0 := by
  unfold twistedSubstMatrix
  rw [twistedSubstEntryCoeff_lt a U σ x.1 y.1 hxy, map_zero, mul_zero]

theorem twistedSubstMatrix_mul (ι : ℤ_[p] →+* K) (hfix : ∀ (σ : padicInertiaSubgroup p) (x : ℤ_[p]), σ • ι x = ι x)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (v : K) (hv : v ≠ 0)
    {σ τ : padicInertiaSubgroup p} (ha : a (σ * τ) = a τ * a σ)
    (hU : U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ)) :
    twistedSubstMatrix ι a U v (σ * τ) = tsumMatrixMul (twistedSubstMatrix ι a U v σ) (fun x y => σ • twistedSubstMatrix ι a U v τ x y) := by
  funext x y
  unfold tsumMatrixMul
  have hsv : ∀ g : padicInertiaSubgroup p, g • v ≠ 0 := fun g hg =>
    hv (by simpa using congrArg (g⁻¹ • ·) hg)
  rw [tsum_eq_sum (s := (univ : Finset (Fin R)) ×ˢ exponentBoxIic x.2.degree)]
  · rw [Finset.sum_product]
    unfold twistedSubstMatrix
    rw [twistedSubstEntryCoeff_mul a U ha hU, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    dsimp only
    rw [smul_mul', smul_mul', smul_pow', smul_inv'', smul_pow', hfix, mul_smul, map_mul]
    have h1 := hsv σ
    have h2 := hsv (σ * τ)
    rw [mul_smul] at h2
    field_simp
  · intro z hz
    have hq : x.2.degree < z.2.degree := by
      by_contra hle
      push Not at hle
      exact hz (Finset.mem_product.2 ⟨Finset.mem_univ _, mem_exponentBoxIic_of_degree_le hle⟩)
    rw [twistedSubstMatrix_lt ι a U v σ hq, zero_mul]

end Mat

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
