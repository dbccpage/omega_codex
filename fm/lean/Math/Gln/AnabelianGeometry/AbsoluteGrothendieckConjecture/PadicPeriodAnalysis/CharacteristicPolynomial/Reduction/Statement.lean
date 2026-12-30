import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.NagataSubstitution.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def unitBallValuationSubring (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] : ValuationSubring C' where
  toSubring := AbsoluteGrothendieck.ultrametricUnitBallSubring C'
  mem_or_inv_mem' x := by
    rcases le_or_gt ‖x‖ 1 with h | h
    · exact Or.inl h
    · right
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h.le

def smallNormIdeal (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal) :
    Ideal (unitBallValuationSubring C') where
  carrier := {x | ‖(x : C')‖ ≤ ε}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max (a : C') b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul] at *
    change ‖(c : C') * x‖ ≤ ε
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans hx

abbrev unitBallModSmall (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal) : Type _ :=
  unitBallValuationSubring C' ⧸ smallNormIdeal C' ε

instance unitBallModSmall_local (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal)
    [hε : Fact ((ε : ℝ) < 1)] : IsLocalRing (unitBallModSmall C' ε) := by
  have : Nontrivial (unitBallModSmall C' ε) := by
    refine Ideal.Quotient.nontrivial_iff.2 ?_
    intro htop
    have h1 : (1 : unitBallValuationSubring C') ∈ smallNormIdeal C' ε := htop ▸ Submodule.mem_top
    have : ‖((1 : unitBallValuationSubring C') : C')‖ ≤ ε := h1
    rw [OneMemClass.coe_one, norm_one] at this
    exact absurd hε.out (not_lt.2 this)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

def rescaledCoeffClass {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ} (ε : NNReal)
    (a : C') (f : MvPowerSeries (Fin g) C') (I : Fin g →₀ ℕ) : unitBallModSmall C' ε :=
  if h : ‖coeff I f * a ^ (I.sum fun _ k => k)‖ ≤ 1 then Ideal.Quotient.mk _ ⟨_, h⟩ else 0

def seriesAddFirstVar {C' : Type*} [NontriviallyNormedField C'] {g : ℕ} (t : MvPowerSeries (Fin g) C') :
    MvPowerSeries (Fin (g + 1)) C' :=
  fun I => if I 0 = 0 then coeff (Finsupp.tail I) t else 0

def reductionModSmallExists : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ) (r : ℝ)
    [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)] (a : C'), ‖a‖ = r →
    ∀ (ε : NNReal) [Fact ((ε : ℝ) < 1)], 0 < ε →
    ∃ ψ : gaussValuationSubring (C' := C') (fun _ : Fin g => r) →+* AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution.contentOneLocalization (unitBallModSmall C' ε) g,
      (∀ x, ψ x = 0 ↔ ‖(x : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ ε) ∧
      (∀ (f : polyradiusTateAlgebra C' g (fun _ : Fin g => r))
        (hf : ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) f‖ ≤ 1),
        ∃ P : MvPolynomial (Fin g) (unitBallModSmall C' ε),
          (∀ I, P.coeff I = rescaledCoeffClass ε a (f : MvPowerSeries (Fin g) C') I) ∧
          ψ ⟨algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) f, hf⟩ =
            algebraMap _ _ P) ∧
      (∀ P : MvPolynomial (Fin g) (unitBallModSmall C' ε), ∃ f : polyradiusTateAlgebra C' g (fun _ : Fin g => r),
        polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C') ≤ 1 ∧
        ∀ I, P.coeff I = rescaledCoeffClass ε a (f : MvPowerSeries (Fin g) C') I)

def charpolyLatticeReductionModSmall : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r : ℝ), 0 < r → r < 1 → (∃ a : C', ‖a‖ = r) →
    ∀ (n m : ℕ) [Fact (∀ i : Fin (g + 1), 0 < (fun _ : Fin (g + 1) => r) i)]
      (X : gaussPointOperatorData (C' := C') (fun _ : Fin (g + 1) => r) n m),
    0 < X.ε0 → X.ε0 < 1 → (∃ c0 : C', ‖c0‖ = X.ε0) →
    ∀ b A, X.IsStable b A → ∀ k, ∃ (f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r))
      (t : MvPowerSeries (Fin g) C') (ht : seriesAddFirstVar t ∈ polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)),
      polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (f : MvPowerSeries (Fin (g + 1)) C') ≤ 1 ∧
      polyradiusGaussNorm (fun _ : Fin g => r) t = 1 ∧
      ‖(A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) *
          algebraMap (polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) ⟨seriesAddFirstVar t, ht⟩ -
        algebraMap (polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) f‖ ≤ X.ε0

def tateNagataSubstitution : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C'] (g : ℕ) (r : ℝ),
    0 < r → ∀ (a : C'), ‖a‖ = r → ∀ (ε : NNReal) [Fact ((ε : ℝ) < 1)] (N : Fin g → ℕ), (∀ i, 1 ≤ N i) →
    ∃ τ : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) ≃+* polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
      (∀ f, polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (τ f : MvPowerSeries (Fin (g + 1)) C') =
        polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (f : MvPowerSeries (Fin (g + 1)) C')) ∧
      ∀ (f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (P : MvPolynomial (Fin (g + 1)) (unitBallModSmall C' ε)),
        polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (f : MvPowerSeries (Fin (g + 1)) C') ≤ 1 →
        (∀ I, P.coeff I = rescaledCoeffClass ε a (f : MvPowerSeries (Fin (g + 1)) C') I) →
        ∀ I, (AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution.nagataPolySubst (unitBallModSmall C' ε) N P).coeff I =
          rescaledCoeffClass ε a (τ f : MvPowerSeries (Fin (g + 1)) C') I

def sliceTateDerivationExists : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C'] (g : ℕ)
    (ρ : Fin (g + 1) → ℝ) [Fact (∀ i, 0 < ρ i)] [Fact (∀ i : Fin g, 0 < ρ i.succ)] (c : C'),
    ‖c‖ = ρ 0 →
    ∀ (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
      (j₁ : tateGaussField C' g (fun i => ρ i.succ) →+* F₁)
      (J : polyradiusTateAlgebra C' (g + 1) ρ →+* tateAlgebraEqualRadius F₁ 1 1)
      (F' : Type) [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F']
      (ι : tateAlgebraEqualRadius F₁ 1 1 →+* F') (κ : tateGaussField C' (g + 1) ρ →+* F'),
      (∀ x, ‖j₁ x‖ = ‖x‖) → DenseRange j₁ →
      (∀ (f : polyradiusTateAlgebra C' (g + 1) ρ) (k : ℕ) (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈
          polyradiusTateAlgebra C' g (fun i => ρ i.succ)),
        coeff (Finsupp.single 0 k) (J f : MvPowerSeries (Fin 1) F₁) =
          j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ)) ⟨_, hk⟩) *
            (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ))
              (tateConst (fun i => ρ i.succ) c))) ^ k) →
      (∀ f : polyradiusTateAlgebra C' (g + 1) ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
        polyradiusGaussNorm ρ (f : MvPowerSeries (Fin (g + 1)) C')) →
      (∀ f : tateAlgebraEqualRadius F₁ 1 1, ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) →
      (∀ x, ‖κ x‖ = ‖x‖) → (∀ f, κ (algebraMap _ _ f) = ι (J f)) →
    ∀ (D : polyradiusTateAlgebra C' (g + 1) ρ →+ polyradiusTateAlgebra C' (g + 1) ρ)
      (hD : ∀ a b, D (a * b) = D a * b + a * D b) (ε0 : ℝ), 0 ≤ ε0 →
      (∀ f, polyradiusGaussNorm ρ (D f : MvPowerSeries (Fin (g + 1)) C') ≤ ε0 * polyradiusGaussNorm ρ (f : MvPowerSeries (Fin (g + 1)) C')) →
    ∃ D' : tateAlgebraEqualRadius F₁ 1 1 →+ tateAlgebraEqualRadius F₁ 1 1,
      (∀ a b, D' (a * b) = D' a * b + a * D' b) ∧
      (∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D' f : MvPowerSeries (Fin 1) F₁) ≤
        ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) ∧
      (∀ x f, κ x = ι f → κ (gaussFieldDerivation D hD x) = ι (D' f))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
