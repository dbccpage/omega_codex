import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.Products
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.WeightZeroForm.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorTraceBound (dif)
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas HasBilinearPart om)
open AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
  {g : ℕ} {α β : Fin g → V}
  {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} {κ : Fin R → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
  {n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → ℂ_[p])}

variable (cx : nilpotentPartDerivationHypotheses ρ T l y V g α β)
include cx

theorem exists_eigenfunction_eq_rightDefectOperator {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 2)) {k : ℕ} (hk : f ∈ T.maxGenEigenspace (k : ℂ_[p])) :
    ∃ e ∈ quotientFunctionsDegreeLT p V 4, (∀ v ∈ V, (T - (k : ℂ_[p]) • 1) e v = 0) ∧ ∀ v ∈ V, e v = RightDefectOperator y f v := by
  obtain ⟨R, x, w, κ, fr⟩ := of_fr cx.tl.toTlA
  let π : (F → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val
  let W := (quotientFunctionsDegreeLT p V 4 ⊓ LinearMap.ker (π ∘ₗ (T - (k : ℂ_[p]) • 1))).map π
  have hW : ∀ d : ℕ × ℕ, d.1 + d.2 ≤ 2 → d.2 = k → ∀ m ∈ Mon p ρ V d, m 1 = 0 → m ∈ W := by
    intro d h1 h2 m hm h3
    obtain ⟨e, e1, e2, e3⟩ := cx.tl.mon d m hm
    refine ⟨e, ⟨mem_boundedDegree_succ_of_mem_filtration cx (j := 3) (b := 3) (quotientBidegreeFunctionals_mono p ρ V (fun d' hd => ?_) e1), funext fun v => ?_⟩,
      funext fun v => (e2 v).trans (by rw [h3, sub_zero])⟩
    · have := le_of_lt (show d' < d from hd)
      have h4 : d'.1 ≤ d.1 := this.1
      have h5 : d'.2 ≤ d.2 := this.2
      simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq]; omega
    · show T e v - (k : ℂ_[p]) * e v = 0
      rw [e3, h2, sub_self]
  have x0 := fun i => padicHom_map_one₂ p (mem_hm_of_mem_hw p ρ (fr.hw i))
  have h : (∑ i, y (DifferenceContractionEnd (κ i) f) • x i + (2 : ℂ_[p])⁻¹ • ∑ i, ∑ j, y (DifferenceContractionEnd (κ j) (DifferenceContractionEnd (κ i) f)) • (x i * x j)) ∈ W := by
    refine W.add_mem (W.sum_mem fun i _ => ?_) (W.smul_mem _ (W.sum_mem fun i _ => W.sum_mem fun j _ => ?_))
    · have hi := fr.le i
      by_cases h : w i = k
      · exact W.smul_mem _ (hW _ (by simp only; omega) h _ (weightHom_mem_monomials hi (fr.hw i)) (x0 i))
      · rw [cx.yk _ (quotientBidegreeFunctionals_mono p ρ V (D' := TotalAndWeightOneDegreeBelow 2 2) (fun d hd => And.intro hd.1 (by have := hd.2; omega)) (of_C cx.tl.toTlA fr hf i)) _
          (sub_ne_zero.2 fun h' => h (Nat.cast_injective h').symm) (leftAction_frame_mem_maxGenEigenspace_sub cx fr hf hk i), zero_smul]
        exact W.zero_mem
    · have hi := fr.le i
      have hj := fr.le j
      by_cases h : w i + w j = k
      · exact W.smul_mem _ (hW _ (by simp only; omega) h _ (weightHom_mul_weightHom_mem_monomials hi hj (fr.hw i) (fr.hw j)) (by simp [x0]))
      · have h1 := of_C cx.tl.toTlA fr hf i
        rw [cx.yk _ (quotientBidegreeFunctionals_mono p ρ V (D' := TotalAndWeightOneDegreeBelow 2 2) (fun d hd => And.intro (by have := hd.1; omega) (by have := hd.2; omega))
          (of_C cx.tl.toTlA fr h1 j)) _ (by
            rw [sub_sub, ← Nat.cast_add]; exact sub_ne_zero.2 fun h' => h (Nat.cast_injective h').symm)
          (leftAction_frame_mem_maxGenEigenspace_sub cx fr h1 (leftAction_frame_mem_maxGenEigenspace_sub cx fr hf hk i) j), zero_smul]
        exact W.zero_mem
  obtain ⟨e, ⟨e1, e2⟩, e3⟩ := h
  refine ⟨e, e1, fun v hv => congrFun e2 ⟨v, hv⟩, fun v hv => (congrFun e3 ⟨v, hv⟩).trans ?_⟩
  show _ = y (tr v f - f)
  rw [of_tay cx.tl.toTlA fr hf ⟨v, hv⟩]
  simp [mul_comm]

theorem of_pos {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 2)) {k : ℕ} (h0 : k ≠ 0)
    (hk : f ∈ T.maxGenEigenspace (k : ℂ_[p])) : ∀ z ∈ V, of_E T y f z = 0 := by
  obtain ⟨e, e1, e2, e3⟩ := exists_eigenfunction_eq_rightDefectOperator cx hf hk
  have hP := mem_boundedDegree_succ_of_mem_filtration cx hf
  have hl : SupportedInBidegrees p ρ V {d | d.2 = 0} l := supportedInBidegrees_mono p ρ cx.hl (by rintro _ rfl; rfl)
  have eN : CorrectedNilpotentPart T l f = (T - (k : ℂ_[p]) • 1) f - DifferenceContractionEnd l f := by simp [CorrectedNilpotentPart, cx.ts _ f hk]
  have h1 : CorrectedNilpotentPart T l f ∈ quotientFunctionsDegreeLT p V 4 := eN ▸ Submodule.sub_mem _ (sub_smul_one_mem_quotientFunctionsDegreeLT cx hP _)
    (mem_boundedDegree_succ_of_mem_filtration cx ((cx.tl.st 3 2 f hf).2.2.2 0 l (supportedInBidegrees_mono p ρ hl fun _ _ => Nat.zero_le _)).1)
  have h2 : CorrectedNilpotentPart T l f ∈ T.maxGenEigenspace (k : ℂ_[p]) := eN ▸ Submodule.sub_mem _
    (Submodule.sub_mem _ (Module.End.mapsTo_maxGenEigenspace_of_comm rfl _ hk) (Submodule.smul_mem _ _ hk))
    (by simpa using of_ge cx.tl.toTlA hl hf hk)
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 h2
  have h3 : ∀ z ∈ V, (CorrectedNilpotentPart T l f - e) z = of_E T y f z := fun z hz => by
    rw [of_Esk cx (quotientBidegreeFunctionals_mono p ρ V (fun d hd => hd.1) hf), Pi.sub_apply, e3 z hz]
  have h4 := Submodule.sub_mem _ h1 e1
  have h5 : (fun v : V => (CorrectedNilpotentPart T l f - e) v) ∈ HomsKillingCusps p V := ⟨⟨h4.1.1.comp continuous_subtype_val, fun u v => by
    simp only [h3 _ (u * v).2, h3 _ u.2, h3 _ v.2]; exact correctedDerivation_mul_of_degree_lt_four cx hP u.2 v.2⟩, fun r hr => by
    simp only [h3 _ r.2]; exact correctedDerivation_eq_zero_of_mem_normalSubgroup cx hP hr⟩
  have h6 := mem_weightSpace_zero_or_one_of_eigenvalue_ne cx (j := 2) h4 h5 (c := k) (n := m + 1) fun v hv => by
    rw [map_sub, Pi.sub_apply, pow_succ' _ m, Module.End.mul_apply, hm, map_zero, ← pow_succ', pow_succ,
      Module.End.mul_apply, pow_sub_smul_one_vanishes_on_subgroup cx _ m _ (sub_smul_one_mem_quotientFunctionsDegreeLT cx e1 _) e2 v hv, Pi.zero_apply, sub_zero]
  have h7 : (fun v : V => (CorrectedNilpotentPart T l f - e) v) = 0 := by
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨n, hn⟩ := of_n cx
      refine of_inj cx h5 (homsKillingCuspsSubmodule p V).zero_mem (intersectionFormOnCoords_nondegenerate fun a => ?_)
      obtain ⟨b, hb, c, hc, rfl⟩ := of_dec cx a
      rw [intersectionFormOnCoords_add_right, of_iso cx (Or.inr rfl) _ ⟨_, h6.2.1 (by simp), rfl⟩ c hc, add_zero,
        ← of_perp cx hn hf (by simpa using hk) b hb]
      congr 1
      funext r
      exact h3 _ (surfaceGenerator_mem_subgroup α β r)
    · exact h6.2.2 (Nat.cast_ne_zero.2 h0) (by exact_mod_cast hk1)
  exact fun z hz => (h3 z hz).symm.trans (congrFun h7 ⟨z, hz⟩)

theorem of_all : PYy p ρ T l V y (TotalAndWeightOneDegreeBelow 3 2) := by
  refine ⟨cx.y2.1, fun f hf z hz => ?_⟩
  have h : f ∈ LinearMap.ker (of_ev z ∘ₗ (CorrectedNilpotentPart T l - RightDefectOperator y)) := by
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (of_ev z ∘ₗ (CorrectedNilpotentPart T l - RightDefectOperator y))) (cx.tl.memSpanWeights 3 2 f hf)
    rintro e ⟨he, k, -, -, hk⟩
    show CorrectedNilpotentPart T l e z - RightDefectOperator y e z = 0
    have h3 := quotientBidegreeFunctionals_mono p ρ V (D' := TotalDegreeBelow 3) (fun d hd => hd.1) he
    by_cases h0 : k = 0
    · subst h0
      exact sub_eq_zero.2 (cx.y31.2 e (cx.tl.low 3 0 e h3 hk) z hz)
    · rw [← of_Esk cx h3, of_pos cx he h0 hk z hz]
  exact sub_eq_zero.1 h

omit cx in
theorem depthFour_of_nilpotentPartIsDerivation (p : ℕ) [Fact p.Prime] (hS : SemisimplePartExists) (hT : SenOperatorWeightFacts p) (hG : GenericOrGeneratorStatement p) (hR : LeadingFormRealization p)
    (hD : DerivationStep p) : DepthFourInner p := by
  intro B c T st l hl V hV h2 h4
  obtain ⟨g, α, β, gen, -⟩ := (hG B c V hV.1).1
  obtain ⟨y, -, y31, y2, yk, yq⟩ := Og.exists_weightZeroForm_depthFour (hT B c T st V hV.1) (hS _ _ T) hV.1 (hl V hV.1) h2 h4
  exact ⟨y, of_all ⟨hV.1, hT B c T st V hV.1, basicProperties_derivative_of_prime p B c T st.2 V hV.1, gen, hS _ _ T,
    fun j f h1 h2 => (hD B c T st V hV.1 j f h1 h2).2.2, hR B c V hV.1 g α β gen, hl V hV.1, y31, y2, yk 2, yq⟩⟩

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
