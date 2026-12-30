import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.KernelSemisimplicity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

omit [TopologicalSpace F] [ClosedNormalSubgroupData F] in
theorem rf_tr_comm (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (w : F) (f : F → ℂ_[p]) : RightDefectOperator y (tr w f) = tr w (RightDefectOperator y f) := by
  funext z
  show y _ = y _ - y _
  rw [← map_sub]
  congr 1
  funext v
  simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, mul_assoc]
  ring

theorem np_tr_comm (hT : DerivativeWeightProps p ρ T V) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : Sup V l) (j : ℕ) {f : F → ℂ_[p]}
    (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j)) {w : F} (hw : w ∈ V) : CorrectedNilpotentPart T l (tr w f) = tr w (CorrectedNilpotentPart T l f) := by
  rw [CorrectedNilpotentPart, LinearMap.sub_apply, LinearMap.sub_apply (T - SemisimplePart T), (hT.lin j f hf).1 w hw,
    (hT.functionalCondition j f hf.1 l hl).1 w hw, map_sub]

theorem sum_translate_pow_surjective_on_functionals (hT : TlA p ρ T V) {v : F} (hv : v ∈ V) (n : ℕ) (hn : n ≠ 0) (b j : ℕ) :
    ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), ∃ f' ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), ∑ i ∈ Finset.range n, tr (v ^ i) f' = f := by
  induction j with
  | zero => intro f hf; exact ⟨f, hf, by simp [quotientBidegreeFunctionals_degree_zero_eq_zero p b hf]⟩
  | succ j ih =>
    intro f hf
    obtain ⟨S, -, hS⟩ := hT.sub j b
    obtain ⟨S', -, hS'⟩ := hT.sub (j + 1) b
    have h1 : ∑ i ∈ Finset.range n, (tr (v ^ i) f - f) ∈ S := S.sum_mem fun i _ => by
      rw [← SetLike.mem_coe, hS]
      exact ((hT.st _ b f hf).2.2.1 _ (V.pow_mem hv i)).2
    rw [← SetLike.mem_coe, hS] at h1
    obtain ⟨e, he, he'⟩ := ih _ h1
    have he2 : e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j + 1) b) :=
      quotientBidegreeFunctionals_mono p ρ V (D := TotalAndWeightOneDegreeBelow j b) (D' := TotalAndWeightOneDegreeBelow (j + 1) b) (fun d hd => ⟨by have := hd.1; omega, hd.2⟩) he
    refine ⟨(n : ℂ_[p])⁻¹ • (f - e), ?_, ?_⟩
    · rw [← hS'] at hf he2 ⊢
      exact S'.smul_mem _ (S'.sub_mem hf he2)
    · simp only [map_smul, map_sub, ← Finset.smul_sum, Finset.sum_sub_distrib, he', Finset.sum_const,
        Finset.card_range]
      rw [sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

theorem quotientBidegreeFunctionals_subset_of_le {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) {V V' : Subgroup c.F} (hV : IsOpenNormalOverN V) (h : V' ≤ V)
    (D : Set (ℕ × ℕ)) : QuotientBidegreeFunctionals p c.ρ V D ⊆ QuotientBidegreeFunctionals p c.ρ V' D := by
  rintro f ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨⟨h1, h2, fun y => ?_⟩, h4⟩
  have hq := (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p B.H0 c.F c.ρ (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c) V hV.1 hV.2.1).2.2.2.2.2.1 V' h
  have key : ∀ m ∈ BidegreeSpan p c.ρ V D, (fun v : V' => m ⟨v, h v.2⟩) ∈ BidegreeSpan p c.ρ V' D := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, hm⟩ := hm
      exact Submodule.subset_span ⟨d, hd, hq d m hm⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  exact key _ (h3 y)

theorem descentFromSubgroup_of_senOperatorWeightFacts (hT : SenOperatorWeightFacts p) : DescentStep₂ p := by
  intro B c T hSt l hl V V' hV hV' hle y j b hy
  have tl := hT B c T hSt V hV
  refine ⟨fun m hm => hy.1 m fun v hv => hm v (hle hv), fun f hf v hv => ?_⟩
  have := hV'.1
  have : Finite (c.F ⧸ V') := Subgroup.quotient_finite_of_isOpen _ hV'.2.1
  obtain ⟨f', hf', rfl⟩ := sum_translate_pow_surjective_on_functionals p tl.toTlA hv V'.index Subgroup.index_ne_zero_of_finite b j f hf
  have h0 := fun z hz => sub_eq_zero.2 (hy.2 f' (quotientBidegreeFunctionals_subset_of_le p c hV hle _ hf') z hz)
  rw [← sub_eq_zero, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  have e : ∀ i ∈ Finset.range V'.index, CorrectedNilpotentPart T l (tr (v ^ i) f') v - RightDefectOperator y (tr (v ^ i) f') v =
      (CorrectedNilpotentPart T l f' (v ^ (i + 1)) - RightDefectOperator y f' (v ^ (i + 1))) - (CorrectedNilpotentPart T l f' (v ^ i) - RightDefectOperator y f' (v ^ i)) := by
    intro i _
    rw [np_tr_comm p tl (hl V hV).1 j (sk_DG_subset_sk_DJ p j b hf') (V.pow_mem hv i), rf_tr_comm]
    simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, pow_succ]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun i => CorrectedNilpotentPart T l f' (v ^ i) - RightDefectOperator y f' (v ^ i)),
    h0 _ (V'.pow_index_mem v), h0 _ (by simp), sub_zero]

end AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
