import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.KoszulHomology.KernelToModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem kernel_to_module_of_closedFamiliesAreBoundaries_atEveryPrime (p : ℕ) [Fact p.Prime] (hG : GenericOrGeneratorStatementAtEveryPrime p) (hT : SenOperatorWeightFactsAtEveryPrime p) (hK : KoszulClosedFamiliesAreBoundariesAtEveryPrime p) : HP_Cut_atEveryPrime p := by
  intro B c T hSt l hl V hV j b hY
  classical
  have tl := hT B c T hSt V hV.1
  have hl := hl V hV.1
  obtain ⟨⟨g, α, β, hg, hi⟩, -⟩ := hG B c V hV.1
  obtain ⟨S, hSf, hS⟩ := tl.sub j b
  have mem : ∀ f, f ∈ S ↔ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b) := fun f => by rw [← hS]; rfl
  obtain ⟨y, hy, hc, hyG⟩ := exists_supported_form_factor (V := V) (E := Fin g × Bool → S)
    (∑ r, (tr (gn α β r) - 1) ∘ₗ S.subtype ∘ₗ LinearMap.proj r)
    (∑ r, LinearMap.proj (gn α β r) ∘ₗ CorrectedNilpotentPart T l ∘ₗ S.subtype ∘ₗ LinearMap.proj r) fun e he => by
      obtain ⟨u, hu, heu⟩ := (hK B c V hV.1 g α β hg (by have := hV.2; omega) j b).2 (fun r => e r)
        (fun r => (mem _).1 (e r).2) fun v hv => by simpa [LinearMap.sum_apply] using he v hv
      simpa [LinearMap.sum_apply] using sum_correctedNilpotentPart_boundary_eq_zero tl hV.1 hl j b hY (generator_mem_subgroup α β) (fun r => (mem _).1 (e r).2) hu heu
  have h1 : ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), ∀ r, CorrectedNilpotentPart T l f (gn α β r) = RightDefectOperator y f (gn α β r) := fun f hf r => by
    have := hyG (Pi.single r ⟨f, (mem f).2 hf⟩)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp),
      Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)] at this
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, Submodule.subtype_apply] at this
    exact this
  have h2 : ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), CorrectedNilpotentPart T l f n = RightDefectOperator y f n := fun f hf n hn => by
    have h3 := np_mem_SK_DG tl hl j b hf
    rw [rf_apply_abelianisationKernel_eq_zero p c.ρ hf.1 y (mem_abelianisationKernel_of_mem_N p hV.1.2.2 hn), ← h3.1.2.1, ← h3.2 1 n hn, one_mul]
  have h4 : ∀ w ∈ V, (∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f w = RightDefectOperator y f w) → ∀ z : c.F,
      (∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f z = RightDefectOperator y f z) →
      ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f (w * z) = RightDefectOperator y f (w * z) := fun w hw h z hz f hf => by
    have h5 := hz _ ((tl.st j b f hf).2.2.1 w hw).1
    rw [np_tr_comm p tl hl.1 j (sk_DG_subset_sk_DJ p j b hf) hw, rf_tr_comm] at h5
    have h6 : CorrectedNilpotentPart T l f (w * z) - CorrectedNilpotentPart T l f w = RightDefectOperator y f (w * z) - RightDefectOperator y f w := h5
    linear_combination h6 + h f hf
  refine ⟨y, hy, fun f hf z hz => (hg.den {z | z ∈ V ∧ ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f z = RightDefectOperator y f z} ?_
    ⟨V.one_mem, fun f hf => h2 f hf 1 (Subgroup.one_mem _)⟩
    (fun w hw r => ⟨V.mul_mem hw.1 (generator_mem_subgroup α β r), h4 w hw.1 hw.2 _ fun f hf => h1 f hf r⟩)
    (fun w hw n hn => ⟨V.mul_mem hw.1 (hV.1.2.2 hn), h4 w hw.1 hw.2 _ fun f hf => h2 f hf n hn⟩) z hz).2 f hf⟩
  refine (V.isClosed_of_isOpen hV.1.2.1).inter ?_
  show IsClosed {z : c.F | ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), CorrectedNilpotentPart T l f z = RightDefectOperator y f z}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_eq (np_mem_SK_DG tl hl j b hf).1.1 (hc f hf.1.1)

end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
