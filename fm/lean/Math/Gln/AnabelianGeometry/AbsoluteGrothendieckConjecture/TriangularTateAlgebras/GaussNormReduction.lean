import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.PrincipalUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.ResidueMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.ReductionSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.TriangularLaw

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {σ τ : Type}

theorem isInUnitTateAlgebra_iff_tendsto (f : MvPowerSeries σ K) :
    IsInUnitTateAlgebra f ↔ Filter.Tendsto (fun I : σ →₀ ℕ => ‖coeff I f‖) Filter.cofinite (nhds 0) := restricted_iff_tendsto_norm_coeff_cofinite f
theorem isInUnitTateAlgebra_zero : IsInUnitTateAlgebra (0 : MvPowerSeries σ K) := restrictedSeries_zero
theorem isInUnitTateAlgebra_one : IsInUnitTateAlgebra (1 : MvPowerSeries σ K) := restrictedSeries_one
theorem isInUnitTateAlgebra_C (c : K) : IsInUnitTateAlgebra (C c : MvPowerSeries σ K) := restrictedSeries_C c
theorem isInUnitTateAlgebra_X (i : σ) : IsInUnitTateAlgebra (X i : MvPowerSeries σ K) := restrictedSeries_X i
theorem isInUnitTateAlgebra_monomial (I : σ →₀ ℕ) (c : K) : IsInUnitTateAlgebra (monomial I c : MvPowerSeries σ K) := restrictedSeries_monomial I c
theorem isInUnitTateAlgebra_coe (P : MvPolynomial σ K) : IsInUnitTateAlgebra (P : MvPowerSeries σ K) := restrictedSeries_coe_mvPolynomial P
theorem IsInUnitTateAlgebra.add {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) : IsInUnitTateAlgebra (f + h) := restrictedSeries_add hf hh
theorem IsInUnitTateAlgebra.neg {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : IsInUnitTateAlgebra (-f) := restrictedSeries_neg hf
theorem IsInUnitTateAlgebra.sub {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) : IsInUnitTateAlgebra (f - h) := restrictedSeries_sub hf hh
theorem IsInUnitTateAlgebra.mul {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) : IsInUnitTateAlgebra (f * h) := restrictedSeries_mul hf hh
theorem IsInUnitTateAlgebra.pow {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (n : ℕ) : IsInUnitTateAlgebra (f ^ n) := restrictedSeries_pow hf n
theorem isInUnitTateAlgebra_sum {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ K} (hf : ∀ i ∈ s, IsInUnitTateAlgebra (f i)) :
    IsInUnitTateAlgebra (∑ i ∈ s, f i) := restrictedSeries_sum s hf

theorem gaussNorm_nonneg₂ (f : MvPowerSeries σ K) : 0 ≤ gn f := unitGaussNorm_nonneg f
theorem norm_coeff_le_gaussNorm {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (I : σ →₀ ℕ) : ‖coeff I f‖ ≤ gn f := norm_coeff_le_unitGaussNorm hf I
theorem gaussNorm_le_of_norm_coeff_le {f : MvPowerSeries σ K} {b : ℝ} (hb : 0 ≤ b) (h : ∀ I : σ →₀ ℕ, ‖coeff I f‖ ≤ b) :
    gn f ≤ b := unitGaussNorm_le_of_norm_coeff_le hb h
theorem gaussNorm_lt_of_norm_coeff_lt {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) {b : ℝ} (h : ∀ I : σ →₀ ℕ, ‖coeff I f‖ < b) :
    gn f < b := unitGaussNorm_lt_of_norm_coeff_lt hf h
theorem gaussNorm_attained {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : ∃ I : σ →₀ ℕ, ‖coeff I f‖ = gn f := exists_norm_coeff_eq_unitGaussNorm hf
theorem hasIntegralCoeffs_iff_gaussNorm_le_one {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : HasIntegralCoeffs₃ f ↔ gn f ≤ 1 := integralSeries_iff_unitGaussNorm_le_one hf
theorem eq_zero_of_gaussNorm_eq_zero₂ {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (h : gn f = 0) : f = 0 := eq_zero_of_unitGaussNorm_eq_zero hf h
theorem gaussNorm_zero₂ : gn (0 : MvPowerSeries σ K) = 0 := unitGaussNorm_zero
theorem gaussNorm_one : gn (1 : MvPowerSeries σ K) = 1 := unitGaussNorm_one
theorem gaussNorm_C₂ (c : K) : gn (C c : MvPowerSeries σ K) = ‖c‖ := unitGaussNorm_C c
theorem gaussNorm_X (i : σ) : gn (X i : MvPowerSeries σ K) = 1 := unitGaussNorm_X i
theorem gaussNorm_neg₂ (f : MvPowerSeries σ K) : gn (-f) = gn f := unitGaussNorm_neg f
theorem gaussNorm_add_le_max₂ {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f + h) ≤ max (gn f) (gn h) := unitGaussNorm_add_le_max hf hh
theorem gaussNorm_sub_le_max {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f - h) ≤ max (gn f) (gn h) := unitGaussNorm_sub_le_max hf hh
theorem gaussNorm_sum_le {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ K} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ s, IsInUnitTateAlgebra (f i) ∧ gn (f i) ≤ b) : gn (∑ i ∈ s, f i) ≤ b := unitGaussNorm_sum_le s hb hf
theorem gaussNorm_C_mul (c : K) (f : MvPowerSeries σ K) : gn (C c * f) = ‖c‖ * gn f := unitGaussNorm_C_mul c f
theorem gaussNorm_mul_le₂ {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f * h) ≤ gn f * gn h := unitGaussNorm_mul_le hf hh
theorem gaussNorm_mul₂ [Fintype σ] {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f * h) = gn f * gn h := unitGaussNorm_mul hf hh
theorem gaussNorm_pow₂ [Fintype σ] {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (n : ℕ) :
    gn (f ^ n) = gn f ^ n := by
  induction n with
  | zero => simp [unitGaussNorm_one]
  | succ n ih => rw [pow_succ, pow_succ, unitGaussNorm_mul (restrictedSeries_pow hf n) hf, ih]
theorem tateAlgebra_norm_eq_gaussNorm (f : TA K σ) : ‖f‖ = gn f.val := rfl
theorem tateAlgebra_normMulClass₂ [Fintype σ] : NormMulClass (TA K σ) := tateAlgebra_normMulClass

theorem exists_inv [CompleteSpace K] {u : MvPowerSeries σ K} (hu : IsInUnitTateAlgebra u) (h1 : gn (u - 1) < 1) :
    ∃ v : MvPowerSeries σ K, IsInUnitTateAlgebra v ∧ u * v = 1 ∧ gn (v - 1) = gn (u - 1) := exists_restricted_inv_of_unitGaussNorm_sub_one_lt hu h1

theorem isInUnitTateAlgebra_subst_and_gaussNorm_le [Fintype σ] {a : σ → MvPowerSeries τ K} (h0 : ∀ i, constantCoeff (a i) = 0)
    (hr : ∀ i, IsInUnitTateAlgebra (a i)) (hi : ∀ i, HasIntegralCoeffs₃ (a i)) {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) :
    IsInUnitTateAlgebra (subst a f) ∧ gn (subst a f) ≤ gn f := restricted_subst_and_unitGaussNorm_subst_le h0 hr hi hf

theorem subst_rad [Fintype σ] {ρ : σ → ℝ} {ρ' : τ → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ j, 0 < ρ' j)
    {a : σ → MvPowerSeries τ K} (h0 : ∀ i, constantCoeff (a i) = 0)
    (hr : ∀ i, IsRestricted ρ' (a i)) (hi : ∀ i, gaussNorm (fun x : K => ‖x‖) ρ' (a i) ≤ ρ i)
    {f : MvPowerSeries σ K} (hf : IsRestricted ρ f) :
    IsRestricted ρ' (subst a f) ∧
      gaussNorm (fun x : K => ‖x‖) ρ' (subst a f) ≤ gaussNorm (fun x : K => ‖x‖) ρ f :=
  isRestricted_subst_and_gaussNorm_subst_le hρ hρ' h0 hr hi hf

theorem exists_red (hp : ‖(p : K)‖ < 1) : Nonempty (Red p K) := nonempty_residueMap_of_norm_p_lt_one hp

variable {r : Red p K}

theorem Red.res_zero (r : Red p K) : r.res 0 = 0 := residueMap_zero r
theorem Red.res_neg (r : Red p K) {x : K} (hx : ‖x‖ ≤ 1) : r.res (-x) = -r.res x := residueMap_neg r hx
theorem exists_isRed (r : Red p K) {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hi : HasIntegralCoeffs₃ f) :
    ∃ P : MvPolynomial σ r.k, IsRed r f P := exists_isReduction_of_integral r hf hi
theorem IsRed.unique {f : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (h : IsRed r f P)
    (h' : IsRed r f Q) : P = Q := isReduction_unique h h'
theorem isRed_zero : IsRed r (0 : MvPowerSeries σ K) 0 := isReduction_zero
theorem isRed_one : IsRed r (1 : MvPowerSeries σ K) 1 := isReduction_one
theorem isRed_X (i : σ) : IsRed r (X i : MvPowerSeries σ K) (MvPolynomial.X i) := isReduction_X i
theorem isRed_C {c : K} (hc : ‖c‖ ≤ 1) :
    IsRed r (C c : MvPowerSeries σ K) (MvPolynomial.C (r.res c)) := isReduction_C hc
theorem IsRed.add {f h : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h Q) : IsRed r (f + h) (P + Q) := isReduction_add hf hh
theorem IsRed.neg {f : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P) :
    IsRed r (-f) (-P) := isReduction_neg hf
theorem IsRed.sub {f h : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h Q) : IsRed r (f - h) (P - Q) := isReduction_sub hf hh
theorem IsRed.mul {f h : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h Q) : IsRed r (f * h) (P * Q) := isReduction_mul hf hh
theorem IsRed.pow {f : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P) (n : ℕ) :
    IsRed r (f ^ n) (P ^ n) := isReduction_pow hf n
theorem isRed_sum {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ K} {P : ι → MvPolynomial σ r.k}
    (h : ∀ i ∈ s, IsRed r (f i) (P i)) : IsRed r (∑ i ∈ s, f i) (∑ i ∈ s, P i) := isReduction_sum s h
theorem isRed_zero_iff {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : IsRed r f 0 ↔ gn f < 1 := isReduction_zero_iff_unitGaussNorm_lt_one hf
theorem IsRed.of_gaussNorm_sub_lt_one {f h : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsInUnitTateAlgebra h) (hs : gn (h - f) < 1) : IsRed r h P := isReduction_of_unitGaussNorm_sub_lt_one hf hh hs
theorem IsRed.gaussNorm_sub_lt_one_of_isRed {f h : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h P) : gn (f - h) < 1 := unitGaussNorm_sub_lt_one_of_isReduction hf hh
theorem exists_lift (r : Red p K) (P : MvPolynomial σ r.k) :
    ∃ f : MvPolynomial σ K, IsRed r (f : MvPowerSeries σ K) P ∧ f.support = P.support := exists_mvPolynomial_isReduction_support_eq r P
theorem IsRed.subst [Fintype σ] {a : σ → MvPowerSeries τ K} {A : σ → MvPolynomial τ r.k}
    (h0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, IsRed r (a i) (A i))
    {f : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P) :
    IsRed r (MvPowerSeries.subst a f) (MvPolynomial.bind₁ A P) := isReduction_subst h0 ha hf

theorem tri_iff {g : ℕ} {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K}
    {Fb : Fin g → MvPolynomial (Fin g ⊕ Fin g) r.k} (h : ∀ i, IsRed r (F i) (Fb i))
    (h0 : ∀ i, constantCoeff (F i) = 0) : Tri F ↔ IsTriangularPolyLaw Fb := triangular_iff_triangular_reduction h h0

end

end AbsoluteGrothendieck.UltrametricPolydiscs
