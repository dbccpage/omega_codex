import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiltrationInduction.WeightZeroProjection

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem form_congr_of_supported {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {m m' : F → ℂ_[p]} (h : ∀ v ∈ V, m v = m' v) :
    κ m = κ m' := by
  rw [← sub_eq_zero, ← map_sub]
  exact hκ _ fun v hv => sub_eq_zero.2 (h v hv)

open Classical in
theorem exists_uniform_form_weightZero (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    {ι : Type} [Fintype ι] (b : ι → F) (hb : ∀ r, b r ∈ V)
    (hK : ∀ j, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1), ∃ e : ι → F → ℂ_[p], (∀ r, e r ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j + 1) 1)) ∧
      ∀ v ∈ V, f v = ∑ r, (tr (b r) (e r) v - e r v))
    (y : ℕ → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (hy : ∀ j, PYy p ρ T l V (y j) (TotalAndWeightOneDegreeBelow j 2)) :
    ∃ y0 : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], Sup V y0 ∧ ∀ j, ∀ e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ μ : ℂ_[p],
      e ∈ T.maxGenEigenspace μ → y0 e = if μ = 0 then y (j + 1) e else 0 := by
  have agree : ∀ j n, j + 1 ≤ n → ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1), y n f = y (j + 1) f := by
    intro j n hn f hf
    obtain ⟨e, he, ee⟩ := hK j f hf
    have : ∀ m, j + 1 ≤ m → y m f = ∑ r, CorrectedNilpotentPart T l (e r) (b r) := fun m hm => by
      rw [form_congr_of_supported (hy m).1 (m' := ∑ r, (tr (b r) (e r) - e r)) (fun v hv => by rw [ee v hv, Finset.sum_apply]; rfl),
        map_sum]
      exact Finset.sum_congr rfl fun r _ => ((hy m).2 _ (quotientBidegreeFunctionals_mono_bound hm (by omega) (he r)) _ (hb r)).symm
    rw [this n hn, this _ le_rfl]
  obtain ⟨μ, hμ⟩ := exists_glue_linear_forms (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F)) (functionalsOfOrderLt hT.toTlA)
    (fun j => (y (j + 1)).comp (weightZeroProjector (SemisimplePart T) j)) (fun i j h e he => by
      obtain ⟨a, b, -⟩ := weightZeroProjection_stable_and_eq_ite hT hS h ((mem_functionalsOfOrderLt _).1 he)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← b, agree i (j + 1) (by omega) _ a])
    fun j e he h0 => (hy _).1 _ (weightZeroProjection_mem_SK_vanishes hT hV ((mem_functionalsOfOrderLt _).1 he) (fun z hz => congrFun h0 ⟨z, hz⟩) j).2
  refine ⟨μ.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F)), fun m hm => ?_, fun j e he k hk => ?_⟩
  · rw [LinearMap.comp_apply, show LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F) m = 0 from
      funext fun v => hm v v.2, map_zero]
  · rw [LinearMap.comp_apply, hμ j e ((mem_functionalsOfOrderLt _).2 he), LinearMap.comp_apply, (weightZeroProjection_stable_and_eq_ite hT hS le_rfl he).2.2 k hk]
    split_ifs <;> simp

theorem exists_eigenfunctional_of_bidegree (hT : TlA p ρ T V) (d : ℕ × ℕ) {m : V → ℂ_[p]} (hm : m ∈ BidegreeSpan p ρ V {d}) :
    ∃ e ∈ functionalsOfOrderLt hT (d.1 + d.2), (∀ v : V, e v = m v - m 1) ∧ ∀ v : V, T e v = (d.2 : ℂ_[p]) * e v := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨_, rfl, hm⟩ := hm
    obtain ⟨f, hf, h⟩ := hT.mon _ m hm
    refine ⟨f, (mem_functionalsOfOrderLt hT).2 (quotientBidegreeFunctionals_mono p ρ V (fun d' hd => ?_) hf), h⟩
    have h1 := Prod.lt_iff.1 hd
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq]
    omega
  | zero => exact ⟨0, Submodule.zero_mem _, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨e, he, e1, e2⟩ := ha
    obtain ⟨e', he', e1', e2'⟩ := hb
    exact ⟨e + e', Submodule.add_mem _ he he', fun v => by simp only [Pi.add_apply, e1, e1']; ring,
      fun v => by simp only [map_add, Pi.add_apply, e2, e2']; ring⟩
  | smul c a _ ha =>
    obtain ⟨e, he, e1, e2⟩ := ha
    exact ⟨c • e, Submodule.smul_mem _ c he, fun v => by simp only [Pi.smul_apply, smul_eq_mul, e1]; ring,
      fun v => by simp only [map_smul, Pi.smul_apply, smul_eq_mul, e2]; ring⟩

theorem eq_on_subgroup_of_weights_ne (hT : TlA p ρ T V) (hV : IsOpenNormalOverN V) (k : ℂ_[p]) {G a : F → ℂ_[p]} (hG : G ∈ ⨆ j, functionalsOfOrderLt hT j)
    (hk : G ∈ T.maxGenEigenspace k) (ha : a ∈ ⨆ j, functionalsOfOrderLt hT j) (hak : ∀ z ∈ V, T a z = k * a z)
    {ι : Type} (A : Finset ι) (r : ι → F → ℂ_[p]) (hr : ∀ i, r i ∈ ⨆ j, functionalsOfOrderLt hT j)
    (hn : ∀ i, ∃ μ, μ ≠ k ∧ ∀ z ∈ V, T (r i) z = μ * r i z) (h : ∀ z ∈ V, G z - a z = ∑ i ∈ A, r i z) :
    ∀ z ∈ V, G z = a z := by
  have := sum_mem_of_weights_ne T (⨆ j, functionalsOfOrderLt hT j) (functionsVanishingOn₂ p (V : Set F)) (fun e he => by
      obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_chain _ e).1 he
      exact Submodule.mem_iSup_of_mem j ((mem_functionalsOfOrderLt hT).2 (hT.st j j e ((mem_functionalsOfOrderLt hT).1 hj)).1))
    (fun e he h0 => by
      obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_chain _ e).1 he
      exact (hT.loc _ e (hT.st j j e ((mem_functionalsOfOrderLt hT).1 hj)).2.1 V hV.2.1 hV.2.2).1 h0)
    k hG hk ha (fun z hz => sub_eq_zero.2 (hak z hz)) A r hr
    (fun i => (hn i).imp fun μ h => ⟨h.1, fun z hz => sub_eq_zero.2 (h.2 z hz)⟩)
    fun z hz => by rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, h z hz, sub_self]
  intro z hz
  rw [← sub_eq_zero, h z hz, ← Finset.sum_apply]
  exact this z hz

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
