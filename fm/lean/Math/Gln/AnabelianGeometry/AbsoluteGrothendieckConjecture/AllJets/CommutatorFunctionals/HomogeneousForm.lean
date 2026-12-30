import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps pv adjointDualOperator IsInnerNilpotentPart O3)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F}

theorem exists_extend_vanishing_on_submodule {K E : Type} [Field K] [AddCommGroup E] [Module K E] (Q Z : Submodule K E) (k : Q →ₗ[K] K)
    (h : ∀ q : Q, (q : E) ∈ Z → k q = 0) : ∃ κ : E →ₗ[K] K, (∀ q : Q, κ q = k q) ∧ ∀ z ∈ Z, κ z = 0 := by
  let f : E →ₗ.[K] K := ⟨Q, k⟩
  let f0 : E →ₗ.[K] K := ⟨Z, 0⟩
  have hc : ∀ (x : f.domain) (y : f0.domain), (x : E) = y → f x = f0 y := fun x y e => h x (e ▸ y.2)
  obtain ⟨κ, hκ⟩ := LinearMap.exists_extend (f.sup f0 hc).toFun
  refine ⟨κ, fun q => ?_, fun z hz => ?_⟩
  · have h1 := LinearMap.congr_fun hκ ⟨q, Submodule.mem_sup_left q.2⟩
    exact h1.trans ((LinearPMap.left_le_sup f f0 hc).2 (x := q) rfl).symm
  · have h1 := LinearMap.congr_fun hκ ⟨z, Submodule.mem_sup_right hz⟩
    exact h1.trans ((LinearPMap.right_le_sup f f0 hc).2 (x := ⟨z, hz⟩) rfl).symm

theorem exists_homogeneous_form_eq_mul {a b : ℕ} (hinf : ∀ D D2, BidegreeSpan p ρ V D ⊓ BidegreeSpan p ρ V D2 = BidegreeSpan p ρ V (D ∩ D2))
    {A : Type} (n : A → (V → ℂ_[p]) → ℂ_[p]) (d : A → ℂ_[p])
    (hadd : ∀ x, ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b), ∀ h2 ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b), n x (h + h2) = n x h + n x h2)
    (hsm : ∀ x, ∀ c : ℂ_[p], ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b), n x (c • h) = c * n x h)
    (h0 : ∀ x, ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow a b), n x h = 0)
    (hκ : ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b), ∃ κ : ℂ_[p], ∀ x, n x h = κ * d x) :
    ∃ κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ h ∈ BidegreeSpan p ρ V {d | d.1 + d.2 ≠ a}, κ h = 0) ∧
      SupportedInBidegrees p ρ V {d | d.1 + d.2 = a} (κ ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val) ∧
      ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b), ∀ x, n x h = κ h * d x := by
  have main : ∃ κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ h ∈ BidegreeSpan p ρ V {d | d.1 + d.2 ≠ a}, κ h = 0) ∧
      ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b), ∀ x, n x h = κ h * d x := by
    by_cases e : ∃ x, d x ≠ 0
    · obtain ⟨x0, hx0⟩ := e
      let k : BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b) →ₗ[ℂ_[p]] ℂ_[p] :=
        { toFun := fun q => n x0 q / d x0
          map_add' := fun q q2 => by rw [Submodule.coe_add, hadd x0 _ q.2 _ q2.2, add_div]
          map_smul' := fun c q => by rw [Submodule.coe_smul, hsm x0 c _ q.2, RingHom.id_apply, smul_eq_mul, mul_div_assoc] }
      obtain ⟨κ, h1, h2⟩ := exists_extend_vanishing_on_submodule _ (BidegreeSpan p ρ V {d | d.1 + d.2 ≠ a}) k fun q hq => by
        have h3 : (q : V → ℂ_[p]) ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b ∩ {d | d.1 + d.2 ≠ a}) := hinf _ _ ▸ ⟨q.2, hq⟩
        show n x0 q / d x0 = 0
        rw [h0 x0 _ (FirstOrderJetsCompleteCurves.U.bidegreeSpan_mono p ρ V (D' := TotalAndWeightOneDegreeBelow a b) (fun d hd => ⟨lt_of_le_of_ne (Nat.lt_succ_iff.1 hd.1.1) hd.2, hd.1.2⟩) h3),
          zero_div]
      refine ⟨κ, h2, fun h hh x => ?_⟩
      obtain ⟨c, hc⟩ := hκ h hh
      rw [h1 ⟨h, hh⟩, hc]
      show _ = n x0 h / d x0 * d x
      rw [hc, mul_div_cancel_right₀ _ hx0]
    · push Not at e
      refine ⟨0, fun _ _ => rfl, fun h hh x => ?_⟩
      obtain ⟨c, hc⟩ := hκ h hh
      rw [hc, e, mul_zero, mul_zero]
  obtain ⟨κ, h1, h2⟩ := main
  refine ⟨κ, h1, ⟨fun m hm => ?_, fun d hd m hm => h1 _ (Submodule.subset_span ⟨d, hd, hm⟩)⟩, h2⟩
  show κ (fun v : V => m v) = 0
  rw [show (fun v : V => m v) = 0 from funext fun v => hm v v.2, map_zero]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
