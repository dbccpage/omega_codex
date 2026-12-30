import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.NilpotentPerturbations

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

def functionsVanishingOn₂ (C : Set F) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := {f | ∀ z ∈ C, f z = 0}
  add_mem' := fun {f g} hf hg z hz => by simp [hf z hz, hg z hz]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a f hf z hz => by simp [hf z hz]

theorem sk_DG_subset_sk_DJ (j b : ℕ) : QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ⊆ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) := quotientBidegreeFunctionals_mono p ρ V fun _ hd => hd.1

theorem quotientBidegreeFunctionals_degree_zero_eq_zero (b : ℕ) {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 0 b)) : f = 0 := by
  funext y
  have h := hf.1.2.2 y
  have hE : {h : V → ℂ_[p] | ∃ d ∈ TotalAndWeightOneDegreeBelow 0 b, h ∈ Mon p ρ V d} = ∅ := by
    ext h
    simp [TotalAndWeightOneDegreeBelow]
  rw [BidegreeSpan, hE, Submodule.span_empty] at h
  have h0 := congrFun ((Submodule.mem_bot ℂ_[p]).mp h) 1
  simpa [dy, hf.1.2.1] using h0

theorem sub_smul_mem_quotientBidegreeFunctionals (hT : TlA p ρ T V) (j b : ℕ) {f g : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b))
    (hg : g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) (a : ℂ_[p]) : f - a • g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) := by
  obtain ⟨S, -, hS⟩ := hT.sub j b
  rw [← hS] at hf hg ⊢
  exact S.sub_mem hf (S.smul_mem a hg)

theorem leftAction_mem_and_commute_derivative (hT : TlA p ρ T V) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (j b : ℕ)
    {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) :
    DifferenceContractionEnd l f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - 1) b) ∧ DifferenceContractionEnd l f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ∧ DifferenceContractionEnd l (T f) = T (DifferenceContractionEnd l f) := by
  have h1 := ((hT.st j b f hf).2.2.2 1 l (supportedInBidegrees_mono p ρ hl (by rintro _ rfl; simp))).1
  refine ⟨h1, quotientBidegreeFunctionals_mono p ρ V (D := TotalAndWeightOneDegreeBelow (j - 1) b) (D' := TotalAndWeightOneDegreeBelow j b) (fun d hd => ⟨by have := hd.1; omega, hd.2⟩) h1, ?_⟩
  simpa using (hT.functionalCondition j f (sk_DG_subset_sk_DJ p j b hf).1 l hl.1).2 0 (supportedInBidegrees_mono p ρ hl (by rintro _ rfl; simp))

theorem mem_maxGenEigenspace_sub_of_shift (S : Set (F → ℂ_[p])) (hS : ∀ f ∈ S, ∀ a : ℂ_[p], T f - a • f ∈ S) (L : Module.End ℂ_[p] (F → ℂ_[p]))
    (b : ℂ_[p]) (hL : ∀ f ∈ S, L (T f) = T (L f) + b • L f) (k : ℂ_[p]) {f : F → ℂ_[p]} (hf : f ∈ S)
    (hk : f ∈ T.maxGenEigenspace k) : L f ∈ T.maxGenEigenspace (k - b) := by
  rw [Module.End.mem_maxGenEigenspace] at hk ⊢
  obtain ⟨m, hm⟩ := hk
  refine ⟨m, ?_⟩
  induction m generalizing f with
  | zero => simp only [pow_zero, Module.End.one_apply] at hm ⊢; rw [hm, map_zero]
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply] at hm ⊢
    have := ih (hS f hf k) hm
    convert this using 2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hL f hf, sub_smul]
    abel

theorem sub_lf_mem_SK_maxGenEigenspace_nilpotent (hT : TlA p ρ T V) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (j b : ℕ) (k : ℂ_[p])
    {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) (hk : f ∈ T.maxGenEigenspace k) :
    ((T - DifferenceContractionEnd l) f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ∧ (T - DifferenceContractionEnd l) f ∈ T.maxGenEigenspace k) ∧
      ∃ m : ℕ, ((T - DifferenceContractionEnd l - k • 1) ^ m) f = 0 := by
  have hA : ∀ j : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), ∀ a : ℂ_[p], T f - a • f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) :=
    fun j f hf a => sub_smul_mem_quotientBidegreeFunctionals p hT j b (hT.st j b f hf).1 hf a
  refine ⟨⟨by simpa using sub_smul_mem_quotientBidegreeFunctionals p hT j b (hT.st j b f hf).1 (leftAction_mem_and_commute_derivative p hT hl j b hf).2.1 1, Submodule.sub_mem _ ?_ ?_⟩, ?_⟩
  · simpa using mem_maxGenEigenspace_sub_of_shift p _ (hA j) T 0 (fun f _ => by simp) k hf hk
  · simpa using mem_maxGenEigenspace_sub_of_shift p _ (hA j) (DifferenceContractionEnd l) 0 (fun f hf => by simpa using (leftAction_mem_and_commute_derivative p hT hl j b hf).2.2) k hf hk
  · rw [sub_right_comm]
    refine locallyNilpotent_sub_of_lowers_filtration (T - k • 1) (DifferenceContractionEnd l) (fun j => QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) (fun f hf => quotientBidegreeFunctionals_degree_zero_eq_zero p b hf)
      (fun j => quotientBidegreeFunctionals_mono p ρ V fun d hd => ⟨by have := hd.1; omega, hd.2⟩)
      (fun j f hf g hg => by simpa using sub_smul_mem_quotientBidegreeFunctionals p hT j b hf hg 1) (fun j f hf => hA j f hf k)
      (fun j f hf => (leftAction_mem_and_commute_derivative p hT hl (j + 1) b hf).1) (fun j f hf => ?_) j f hf
      (Module.End.mem_maxGenEigenspace _ _ _ |>.1 hk)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
      (leftAction_mem_and_commute_derivative p hT hl j b hf).2.2]

theorem derivative_mem_functionsVanishingOn_abelianisationKernel (hT : TlA p ρ T V) (hV : IsOpenNormalOverN V) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : Sup V l) (j b : ℕ)
    {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) (hz : f ∈ functionsVanishingOn₂ p (AbelianisationKernel p V)) :
    T f ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) ∧ (T - DifferenceContractionEnd l) f ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) := by
  have h1 : T f ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) := (hT.loc _ f (hT.st j b f hf).2.1 V hV.2.1 hV.2.2).2 hz
  exact ⟨h1, Submodule.sub_mem _ h1 fun z hz' => lf_apply_abelianisationKernel_eq_zero p ρ hf.1 hl hz hz'⟩

theorem squarefreeAnnihilatorOnKernel_of_senOperatorWeightFacts (hS : SemisimplePartExists) (hT : SenOperatorWeightFacts p) : SquarefreeAnnihilatorOnKernel p := by
  intro B c T hSt l hl V hV j b n hZ f hf
  have tl := hT B c T hSt V hV
  obtain ⟨S, -, hSS⟩ := tl.sub j b
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b) := fun g => by rw [← hSS]; rfl
  have key : ∀ e ∈ Submodule.span ℂ_[p] {e : c.F → ℂ_[p] | e ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b) ∧
      ∃ k : ℕ, k ≤ b ∧ k ≤ j ∧ e ∈ T.maxGenEigenspace (k : ℂ_[p])}, CorrectedNilpotentPart T l e ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) := by
    intro e he
    refine Submodule.span_le (p := (functionsVanishingOn₂ p (AbelianisationKernel p V)).comap (CorrectedNilpotentPart T l)) |>.2 ?_ he
    rintro e ⟨he, k, -, -, hk⟩
    have := (sub_smul_mem_of_fallingFactorial_mem_of_nilpotent (T - DifferenceContractionEnd l) k (S ⊓ T.maxGenEigenspace (k : ℂ_[p])) (functionsVanishingOn₂ p (AbelianisationKernel p V))
      (fun g hg => ⟨(mem _).2 (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) j b k ((mem g).1 hg.1) hg.2).1.1,
        (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) j b k ((mem g).1 hg.1) hg.2).1.2⟩)
      (fun g hg => (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) j b k ((mem g).1 hg.1) hg.2).2)
      (fun g hg hz => (derivative_mem_functionsVanishingOn_abelianisationKernel p tl.toTlA hV (hl V hV).1 j b ((mem g).1 hg.1) hz).2) n).1 e ⟨(mem e).2 he, hk⟩ (hZ e he)
    show CorrectedNilpotentPart T l e ∈ functionsVanishingOn₂ p (AbelianisationKernel p V)
    convert this using 1
    simp only [CorrectedNilpotentPart, LinearMap.sub_apply, hS _ _ T k e hk]
    abel
  exact key f (tl.memSpanWeights j b f hf)

end AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
