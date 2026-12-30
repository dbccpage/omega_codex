import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.CubicForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem degreeThreeFormVanishes_of_senOperatorWeightFacts_atEveryPrime (hT : SenOperatorWeightFactsAtEveryPrime p) (hU : AuxiliaryLinearStatementAtEveryPrime p) : DegreeThreeFormVanishesAtEveryPrime p := by
  intro B c T hSt l hl V hb hZ ⟨κ, hκ, hK⟩ f hf
  have hV := hb.1
  have tl := hT B c T hSt V hV
  have stab : ∀ (b n : ℕ), ∀ g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 b), PP (T - DifferenceContractionEnd l) n g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 b) := by
    intro b n g hg
    obtain ⟨S, -, hS⟩ := tl.sub 5 b
    rw [← hS] at hg ⊢
    refine pp_mem_of_invariant _ S (fun e he => ?_) n g hg
    rw [← SetLike.mem_coe, hS] at he ⊢
    simpa using sub_smul_mem_quotientBidegreeFunctionals p tl.toTlA 5 b (tl.st 5 b e he).1 (leftAction_mem_and_commute_derivative p tl.toTlA (hl V hV) 5 b he).2.1 1
  have h30 := hU B c V V hb hV le_rfl 3 κ hκ fun g hg z hz => by
    rw [← hK g (quotientBidegreeFunctionals_mono p c.ρ V (D := TotalAndWeightOneDegreeBelow 5 1) (D' := TotalAndWeightOneDegreeBelow 5 2) (fun d hd => ⟨hd.1, by have := hd.2; omega⟩) hg) z hz]
    have h1 : PP (T - DifferenceContractionEnd l) 2 g ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) := hZ g hg
    have h2 := Submodule.sub_mem _ (derivative_mem_functionsVanishingOn_abelianisationKernel p tl.toTlA hV (hl V hV).1 5 1 (stab 1 2 g hg) h1).2 (nsmul_mem h1 2)
    exact h2 z hz
  have hκ2 : SupportedInBidegrees p c.ρ V {d | d.1 + d.2 = 3 ∧ d ≠ (3, 0)} κ := ⟨hκ.1, fun d hd m hm => by
    by_cases e : d = (3, 0)
    · subst e; exact h30 m hm
    · exact hκ.2 d (fun h => hd ⟨h, e⟩) m hm⟩
  obtain ⟨κ', hκ', he⟩ := exists_form_bidegree_part p tl.toTlA (2, 1) κ hκ2
  have hL : ∀ g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 2), DifferenceContractionEnd κ g = DifferenceContractionEnd κ' g := fun g hg => funext fun y =>
    he (TotalAndWeightOneDegreeBelow 5 2) (by
      rintro ⟨a, b⟩ ⟨-, h2⟩ ⟨h3, h4⟩
      simp only [ne_eq, Prod.mk.injEq] at *
      omega) _ (hg.1.2.2 y)
  obtain ⟨S, -, hSS⟩ := tl.sub 5 2
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 2) := fun g => by rw [← hSS]; rfl
  have hA : ∀ g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 2), ∀ a : ℂ_[p], T g - a • g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 2) :=
    fun g hg a => sub_smul_mem_quotientBidegreeFunctionals p tl.toTlA 5 2 (tl.st 5 2 g hg).1 hg a
  have hAZ : ∀ g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 2), g ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) → ∀ a : ℂ_[p], T g - a • g ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) :=
    fun g hg hz a => Submodule.sub_mem _ (derivative_mem_functionsVanishingOn_abelianisationKernel p tl.toTlA hV (hl V hV).1 5 2 hg hz).1 (Submodule.smul_mem _ a hz)
  refine Submodule.span_le (p := (functionsVanishingOn₂ p (AbelianisationKernel p V)).comap (PP (T - DifferenceContractionEnd l) 3)) |>.2 ?_ (tl.memSpanWeights 5 2 f hf)
  rintro e ⟨he', k, -, -, hk⟩
  show PP (T - DifferenceContractionEnd l) 3 e ∈ functionsVanishingOn₂ p (AbelianisationKernel p V)
  have g1 : PP (T - DifferenceContractionEnd l) 3 e ∈ S ⊓ T.maxGenEigenspace (k : ℂ_[p]) :=
    pp_mem_of_invariant _ (S ⊓ T.maxGenEigenspace (k : ℂ_[p])) (fun g hg => ⟨(mem _).2 (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) 5 2 k ((mem g).1 hg.1) hg.2).1.1,
      (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) 5 2 k ((mem g).1 hg.1) hg.2).1.2⟩) 3 e ⟨(mem e).2 he', hk⟩
  have g2 := mem_maxGenEigenspace_sub_of_shift p _ hA (DifferenceContractionEnd κ') 1 (fun g hg => by
    simpa using (tl.functionalCondition 5 g (sk_DG_subset_sk_DJ p 5 2 hg).1 κ' hκ'.1).2 1 (supportedInBidegrees_mono p c.ρ hκ' (by rintro _ rfl; simp))) k he' hk
  have g3 : DifferenceContractionEnd κ' e ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 5 2) := ((tl.st 5 2 e he').2.2.2 0 κ' (supportedInBidegrees_mono p c.ρ hκ' fun _ _ => by simp)).1
  have g4 : PP (T - DifferenceContractionEnd l) 3 e - DifferenceContractionEnd κ' e ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) := fun z hz => by
    rw [Pi.sub_apply, hK e he' z hz, hL e he', sub_self]
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 g2
  generalize PP (T - DifferenceContractionEnd l) 3 e = a at g1 g4
  generalize DifferenceContractionEnd κ' e = a' at g3 g4 hm
  induction m generalizing a a' with
  | zero => simp only [pow_zero, Module.End.one_apply] at hm; simpa [hm] using g4
  | succ m ih =>
    have hE : ∀ (r : ℂ_[p]), ∀ g ∈ S ⊓ T.maxGenEigenspace (k : ℂ_[p]),
        T g - r • g ∈ S ⊓ T.maxGenEigenspace (k : ℂ_[p]) := fun r g hg =>
      ⟨(mem _).2 (hA g ((mem g).1 hg.1) r), Submodule.sub_mem _ (by
        simpa using mem_maxGenEigenspace_sub_of_shift p _ hA T 0 (fun f _ => by simp) k ((mem g).1 hg.1) hg.2) (Submodule.smul_mem _ _ hg.2)⟩
    refine mem_of_nilpotent_add_smul_mem (T - (k : ℂ_[p]) • 1) (S ⊓ T.maxGenEigenspace (k : ℂ_[p])) _ (hE k)
      (fun g hg => (Module.End.mem_maxGenEigenspace _ _ _).1 hg.2) (fun g hg hz => hAZ g ((mem g).1 hg.1) hz k)
      1 one_ne_zero a g1 ?_
    have := ih (T a - ((k : ℂ_[p]) - 1) • a) (hE _ a g1) (T a' - ((k : ℂ_[p]) - 1) • a') (hA a' g3 _) (by
      have := hAZ _ (by simpa using sub_smul_mem_quotientBidegreeFunctionals p tl.toTlA 5 2 ((mem a).1 g1.1) g3 1) g4 ((k : ℂ_[p]) - 1)
      convert this using 1
      rw [map_sub, smul_sub]; abel) (by rw [pow_succ, Module.End.mul_apply] at hm; exact hm)
    convert this using 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_smul]
    abel

end AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
