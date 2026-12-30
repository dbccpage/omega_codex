import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiltrationInduction.UniformForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.SupportCriterion

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
variable {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ}
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule (boundedExponents supp_S eval_eq_sum_of_support_subset bdeg_fst_add_snd)

theorem exists_monomial_eigenfunctional (hT : TlA p ρ T V) (hF : Frame p ρ V H x w) (s : Fin R →₀ ℕ) :
    ∃ e ∈ ⨆ j, functionalsOfOrderLt hT j, (∀ v : V, e v = ∏ i, x i v ^ s i - ∏ i, x i 1 ^ s i) ∧
      ∀ v : V, T e v = ((exponentBidegree w s).2 : ℂ_[p]) * e v := by
  obtain ⟨e, he, h⟩ := exists_eigenfunctional_of_bidegree hT (exponentBidegree w s) (m := fun v => ∏ i, x i v ^ s i)
    ((hF.2.2.2.2.2.2 _ _).2 ⟨MvPolynomial.monomial s 1, fun t ht => by
      have : s = t := by simpa [MvPolynomial.support_monomial] using ht
      rw [this]; rfl, fun v => by simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]⟩)
  exact ⟨e, Submodule.mem_iSup_of_mem _ he, h⟩

theorem rightDefectOperator_eq_sum_monomials (hF : Frame p ρ V H x w) {κ : (Fin R →₀ ℕ) → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hκ : ∀ (s : Fin R →₀ ℕ) (Φ : MvPolynomial (Fin R) ℂ_[p]) (m : F → ℂ_[p]),
      (∀ v : V, m v = MvPolynomial.eval (fun i => x i v) Φ) → κ s m = MvPolynomial.coeff s Φ)
    {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j)) (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (z : V) :
    RightDefectOperator y f z = ∑ s ∈ boundedExponents R j, y (DifferenceContractionEnd (κ s) f) * (∏ i, x i z ^ s i - ∏ i, x i 1 ^ s i) := by
  have : (fun u => f (z * u) - f z - f u) =
      ∑ s ∈ boundedExponents R j, (∏ i, x i z ^ s i - ∏ i, x i 1 ^ s i) • DifferenceContractionEnd (κ s) f := by
    funext u
    obtain ⟨Φ, h1, h2⟩ := (hF.2.2.2.2.2.2 _ _).1 ((sk_DG_subset_sk_DJ p j j hf).1.2.2 u)
    have a := h2 z
    have b := h2 1
    rw [eval_eq_sum_of_support_subset (boundedExponents R j) Φ (supp_S p j Φ h1)] at a b
    have c : ∀ s, DifferenceContractionEnd (κ s) f u = MvPolynomial.coeff s Φ := fun s => hκ s Φ _ h2
    simp only [dy, OneMemClass.coe_one, one_mul, hf.1.2.1, sub_zero] at a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, mul_sub, Finset.sum_sub_distrib, a, ← b,
      mul_comm _ (MvPolynomial.coeff _ Φ)]
  show y _ = _
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem contraction_mem_maxGenEigenspace_sub (hT : TlA p ρ T V) {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {d : ℕ × ℕ} (hκ : SupportedInBidegrees p ρ V {d} κ)
    {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j)) {k : ℂ_[p]} (hk : f ∈ T.maxGenEigenspace k) :
    DifferenceContractionEnd κ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j) ∧ DifferenceContractionEnd κ f ∈ T.maxGenEigenspace (k - d.2) :=
  ⟨((hT.st j j f hf).2.2.2 0 κ (supportedInBidegrees_mono p ρ hκ fun _ _ => Nat.zero_le _)).1,
    mem_maxGenEigenspace_sub_of_shift p _ (fun f hf a => sub_smul_mem_quotientBidegreeFunctionals p hT j j (hT.st j j f hf).1 hf a) (DifferenceContractionEnd κ) d.2
      (fun f hf => (hT.functionalCondition j f (sk_DG_subset_sk_DJ p j j hf).1 κ hκ.1).2 d.2 (supportedInBidegrees_mono p ρ hκ (by rintro _ rfl; rfl))) k hf hk⟩

theorem np_mem_SK_and_maxGenEigenspace (hT : TlA p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : SupportedInBidegrees p ρ V {(1, 0)} l)
    {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j)) {k : ℂ_[p]} (hk : f ∈ T.maxGenEigenspace k) :
    CorrectedNilpotentPart T l f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j) ∧ CorrectedNilpotentPart T l f ∈ T.maxGenEigenspace k := by
  have e : CorrectedNilpotentPart T l f = (T - DifferenceContractionEnd l) f - k • f := by
    simp only [CorrectedNilpotentPart, LinearMap.sub_apply, hS k f hk]; abel
  obtain ⟨⟨a, b⟩, -⟩ := sub_lf_mem_SK_maxGenEigenspace_nilpotent p hT hl j j k hf hk
  rw [e]
  exact ⟨sub_smul_mem_quotientBidegreeFunctionals p hT j j a hf k, Submodule.sub_mem _ b (Submodule.smul_mem _ _ hk)⟩

theorem correctedNilpotentPart_sub_rightDefect_map_mul (hT : DerivativeWeightProps p ρ T V) {l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : Sup V l) {j : ℕ}
    (ih : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ z ∈ V, CorrectedNilpotentPart T l f z = RightDefectOperator y f z) {f : F → ℂ_[p]}
    (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j + 1) (j + 1))) (u v : V) :
    CorrectedNilpotentPart T l f (u * v) - RightDefectOperator y f (u * v) = CorrectedNilpotentPart T l f u - RightDefectOperator y f u + (CorrectedNilpotentPart T l f v - RightDefectOperator y f v) := by
  have a := ih _ (quotientBidegreeFunctionals_mono_bound le_rfl (Or.inr le_rfl) ((hT.st _ _ f hf).2.2.1 u u.2).2) v v.2
  have b : CorrectedNilpotentPart T l (tr (u : F) f) = tr (u : F) (CorrectedNilpotentPart T l f) := by
    simp only [CorrectedNilpotentPart, LinearMap.sub_apply (T - SemisimplePart T), map_sub (tr (u : F)), (hT.lin _ f (sk_DG_subset_sk_DJ p _ _ hf)).1 u u.2,
      (hT.functionalCondition _ f (sk_DG_subset_sk_DJ p _ _ hf).1 l hl).1 u u.2]
  have c : RightDefectOperator y (tr (u : F) f) v = RightDefectOperator y f (u * v) - RightDefectOperator y f u := by
    show y _ = y _ - y _
    rw [← map_sub]
    congr 1
    funext t
    show f (u * (v * t)) - f u - (f (u * v) - f u) - (f (u * t) - f u) =
      f (u * v * t) - f (u * v) - f t - (f (u * t) - f u - f t)
    rw [mul_assoc]; ring
  rw [map_sub, map_sub, b, Pi.sub_apply, Pi.sub_apply, c] at a
  have d : tr (u : F) (CorrectedNilpotentPart T l f) v = CorrectedNilpotentPart T l f (u * v) - CorrectedNilpotentPart T l f u := rfl
  linear_combination a - d

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
