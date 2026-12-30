import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiltrationInduction.FrameExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.WeightZeroForm.SemisimplePartQuotient

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Og
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule (boundedExponents bdeg_fst_add_snd)

theorem ts_apply_eq_mul_of_apply_eq_mul (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) {j : ℕ} {e : F → ℂ_[p]}
    (he : e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j)) {μ : ℂ_[p]} (h : ∀ v : V, T e v = μ * e v) (v : V) : SemisimplePart T e v = μ * e v :=
  sub_eq_zero.1 (semisimplePart_sub_smul_mem T (SemisimplePart T) (functionalsOfOrderLt hT.toTlA j) (functionsVanishingOn₂ p (V : Set F)) hS
    (fun e he => (mem_functionalsOfOrderLt _).2 (hT.st j j e ((mem_functionalsOfOrderLt _).1 he)).1)
    (fun e he => (hT.loc _ e (hT.st j j e ((mem_functionalsOfOrderLt _).1 he)).2.1 V hV.2.1 hV.2.2).1)
    (fun e he => (hT.locs j e (sk_DG_subset_sk_DJ p j j ((mem_functionalsOfOrderLt _).1 he)) V hV.2.1 hV.2.2).1)
    (fun e he => Submodule.span_mono (by rintro _ ⟨a, k, -, -, b⟩; exact ⟨(mem_functionalsOfOrderLt _).2 a, k, b⟩) (hT.memSpanWeights j j e ((mem_functionalsOfOrderLt _).1 he)))
    ((mem_functionalsOfOrderLt _).2 he) (fun z hz => sub_eq_zero.2 (h ⟨z, hz⟩)) v v.2)

open Classical in
theorem exists_form_weightZero_projection (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) {y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hy : Sup V y) :
    ∃ y0 : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], Sup V y0 ∧ ∀ j, ∀ e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ μ : ℂ_[p],
      e ∈ T.maxGenEigenspace μ → y0 e = if μ = 0 then y e else 0 := by
  obtain ⟨μ, hμ⟩ := exists_glue_linear_forms (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F)) (functionalsOfOrderLt hT.toTlA)
    (fun j => y.comp (weightZeroProjector (SemisimplePart T) j)) (fun i j h e he => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, (weightZeroProjection_stable_and_eq_ite hT hS h ((mem_functionalsOfOrderLt _).1 he)).2.1])
    fun j e he h0 => hy _ (weightZeroProjection_mem_SK_vanishes hT hV ((mem_functionalsOfOrderLt _).1 he) (fun z hz => congrFun h0 ⟨z, hz⟩) j).2
  refine ⟨μ.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F)), fun m hm => ?_, fun j e he k hk => ?_⟩
  · rw [LinearMap.comp_apply, show LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F) m = 0 from
      funext fun v => hm v v.2, map_zero]
  · rw [LinearMap.comp_apply, hμ j e ((mem_functionalsOfOrderLt _).2 he), LinearMap.comp_apply, (weightZeroProjection_stable_and_eq_ite hT hS le_rfl he).2.2 k hk]
    split_ifs <;> simp

theorem weightZeroForm_eq_zero_of_eigenvalue_ne_zero (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) {y0 : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hy : Sup V y0)
    (h0 : ∀ j, ∀ e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ μ : ℂ_[p], μ ≠ 0 → e ∈ T.maxGenEigenspace μ → y0 e = 0) {j : ℕ}
    {e : F → ℂ_[p]} (he : e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j)) {μ : ℂ_[p]} (hμ : μ ≠ 0) (h : ∀ v : V, T e v = μ * e v) :
    y0 e = 0 := by
  have a : y0 (SemisimplePart T e) = 0 := (Submodule.span_le (p := LinearMap.ker (y0.comp (SemisimplePart T)))).2 (by
    rintro f ⟨hf, k, -, -, hk⟩
    show y0 (SemisimplePart T f) = 0
    rw [hS _ f hk, map_smul]
    by_cases hk0 : (k : ℂ_[p]) = 0
    · rw [hk0, zero_smul]
    · rw [h0 j f hf k hk0 hk, smul_zero]) (hT.memSpanWeights j j e he)
  rw [form_congr_of_supported hy (m' := μ • e) fun v hv => ts_apply_eq_mul_of_apply_eq_mul hT hS hV he h ⟨v, hv⟩, map_smul] at a
  exact (smul_eq_zero.1 a).resolve_left hμ

theorem form_eq_zero_of_restrict_mem_span {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {S : Set (V → ℂ_[p])}
    (hS : ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ S → κ m = 0) {m : F → ℂ_[p]}
    (hm : (fun v : V => m v) ∈ Submodule.span ℂ_[p] S) : κ m = 0 := by
  let X := Function.ExtendByZero.linearMap ℂ_[p] (Subtype.val : V → F)
  have hX : ∀ (h : V → ℂ_[p]) (v : V), X h v = h v := fun h v => Subtype.val_injective.extend_apply h 0 v
  have h : Submodule.span ℂ_[p] S ≤ LinearMap.ker (κ ∘ₗ X) := Submodule.span_le.2 fun h hh =>
    hS (X h) (by simpa only [hX] using hh)
  exact (form_congr_of_supported hκ fun v hv => (hX (fun v : V => m v) ⟨v, hv⟩).symm).trans (h hm)

end
end AbsoluteGrothendieck.DepthThreeToAllJets.Og
