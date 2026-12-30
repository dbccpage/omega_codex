import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.PrescribedDifferences

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}

variable {k n a b : ℕ} {f : F → ℂ_[p]} {g : ℕ} {α β : Fin g → V} {γ : Fin g × Bool → V}
  {O : Module.End ℂ_[p] (F → ℂ_[p])}

theorem exists_factor_of_ker_le_on_submodule {K E E' : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
    (S : Submodule K E) (δ : E →ₗ[K] E') (l : E →ₗ[K] K) (h : ∀ f ∈ S, δ f = 0 → l f = 0) :
    ∃ Λ : E' →ₗ[K] K, ∀ f ∈ S, Λ (δ f) = l f := by
  have h1 : l ∘ₗ S.subtype ∈ (LinearMap.ker (δ ∘ₗ S.subtype)).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun f hf => h f f.2 hf
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
  obtain ⟨Λ, e⟩ := h1
  exact ⟨Λ, fun f hf => LinearMap.congr_fun e ⟨f, hf⟩⟩

def leftTranslate (w : V) (ψ : V → ℂ_[p]) : V → ℂ_[p] := fun u => ψ (w * u)

theorem S_D (w : V) (r : Fin g × Bool) (ψ : V → ℂ_[p]) : generatorDifference γ r (leftTranslate w ψ) = leftTranslate w (generatorDifference γ r ψ) := by
  funext u
  show ψ (w * (u * γ r)) - _ = ψ (w * u * γ r) - _
  rw [mul_assoc]; rfl

theorem curlComponent_leftTranslate (w : V) (r s t : Fin g × Bool) (ψ : V → ℂ_[p]) :
    curlComponent γ r s t (leftTranslate w ψ) = leftTranslate w (curlComponent γ r s t ψ) := by
  have h : ∀ s, relatorCoordinate γ s (leftTranslate w ψ) = leftTranslate w (relatorCoordinate γ s ψ) := fun s => by
    rw [relatorCoordinate_eq_smul, LinearMap.smul_apply, S_D]; rfl
  unfold curlComponent
  split_ifs <;> simp only [LinearMap.sub_apply, h] <;> rfl

theorem leftTranslate_eq_rightTranslationEnd {D : Set (ℕ × ℕ)} {ψ : V → ℂ_[p]} (h : ψ ∈ piecewisePolynomials ρ V k D) (w : V) : leftTranslate w ψ = rightTranslationEnd w ψ :=
  funext fun u => piecewisePolynomials_eq_of_hom_eq h fun φ hφ => by rw [hφ.1.2, hφ.1.2, add_comm]

theorem exists_functional_differences_eq_operator (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r) (hO : IsFiniteOrderOperator p ρ V a b O)
    (z : F) (hz : z ∈ AbelianisationKernel p V) : ∃ Λ : (Fin g × Bool → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
      ∀ k n : ℕ, ∀ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b), Λ (differencesAlongGenerators γ f) = O f z ∧
        ∀ w : V, Λ (fun r => leftTranslate w (differencesAlongGenerators γ f r)) = O f (w * z * (w : F)⁻¹) := by
  obtain ⟨Λ, h⟩ := exists_factor_of_ker_le_on_submodule (allLevelFunctions ρ V b) (differencesAlongGenerators γ) (LinearMap.proj z ∘ₗ O) (by
    rintro f ⟨k, n, hf⟩ h0
    refine hO.loc n k f hf (fun y hy => eq_zero_of_invariant_generators hV hG hγ (fun v => f v) (hf.1.comp continuous_subtype_val) hf.2.1
      (fun w m hm => hf.2.2.1 w m hm) (fun w r => sub_eq_zero.1 (congrFun (congrFun h0 r) w)) ⟨y, hy.1⟩) z hz)
  refine ⟨Λ, fun k n f hf => ⟨h f ⟨k, n, hf⟩, fun w => ?_⟩⟩
  rw [← hO.lin n k f hf w w.2 z hz]
  refine Eq.trans (congrArg Λ ?_) (h _ ⟨k, n, translate_mem_level_functions hV.1 hf w⟩)
  funext r u
  show f (w * u * γ r) - f (w * u) = f (w * (u * γ r)) - f w - (f (w * u) - f w)
  rw [mul_assoc]; ring

theorem finiteOrderOperator_commutator_swap (hO : IsFiniteOrderOperator p ρ V a b O) (hf : f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b)) {u v : F} (hu : u ∈ V) (hv : v ∈ V) {w : F}
    (hw : w ∈ V) : O f (w * cm v u * w⁻¹) = -O f (w * cm u v * w⁻¹) := by
  obtain ⟨-, h1, h2⟩ := hO.add n k f hf
  have := h1 _ (conj_mem_abelianisationKernel p (commutator_mem_abelianisationKernel p hv hu) hw) _ (conj_mem_abelianisationKernel p (commutator_mem_abelianisationKernel p hu hv) hw)
  rw [show w * cm v u * w⁻¹ * (w * cm u v * w⁻¹) = 1 by simp only [cm]; group, h2 1 (one_mem _)] at this
  linear_combination -this

theorem finiteOrderOperator_commutator_jacobi (hO : IsFiniteOrderOperator p ρ V a b O) (hf : f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b)) {x y z : F} (hx : x ∈ V) (hy : y ∈ V)
    (hz : z ∈ V) : O f (z * cm x y * z⁻¹) - O f (cm x y) + (O f (x * cm y z * x⁻¹) - O f (cm y z)) +
      (O f (y * cm z x * y⁻¹) - O f (cm z x)) = 0 := by
  obtain ⟨-, h1, -⟩ := hO.add n k f hf
  have c1 := commutator_mem_abelianisationKernel p hx hy
  have c2 := commutator_mem_abelianisationKernel p hx hz
  have c3 := commutator_mem_abelianisationKernel p hy hz
  have e : cm x y * (y * cm x z * y⁻¹) * cm y z = x * cm y z * x⁻¹ * cm x z * (z * cm x y * z⁻¹) := by
    simp only [cm]; group
  have a1 := congrArg (O f) e
  rw [h1 _ (mul_mem_abelianisationKernel p c1 (conj_mem_abelianisationKernel p c2 hy)) _ c3, h1 _ c1 _ (conj_mem_abelianisationKernel p c2 hy),
    h1 _ (mul_mem_abelianisationKernel p (conj_mem_abelianisationKernel p c3 hx) c2) _ (conj_mem_abelianisationKernel p c1 hz), h1 _ (conj_mem_abelianisationKernel p c3 hx) _ c2] at a1
  have a2 := finiteOrderOperator_commutator_swap hO hf hx hz hy
  have a3 := finiteOrderOperator_commutator_swap hO hf hx hz V.one_mem
  simp only [one_mul, inv_one, mul_one] at a3
  linear_combination -a1 + a2 - a3

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
