import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetImplications
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Polynomial.MonomialDifferences

namespace AbsoluteGrothendieck.DepthThreeToAllJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem padicHom_map_one₂ {V : Subgroup F} {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) : φ 1 = 0 := by
  have := h.1.2 1 1
  rw [mul_one] at this
  simpa using this

theorem padicHom_map_inv₂ {V : Subgroup F} {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) (v : V) : φ v⁻¹ = -φ v := by
  have := h.1.2 v v⁻¹
  rw [mul_inv_cancel, padicHom_map_one₂ p h] at this
  linear_combination -this

theorem mem_of_mem_abelianisationKernel {V : Subgroup F} {z : F} (h : z ∈ AbelianisationKernel p V) : z ∈ V := h.1

theorem conj_mem_abelianisationKernel {V : Subgroup F} {z w : F} (h : z ∈ AbelianisationKernel p V) (hw : w ∈ V) : w * z * w⁻¹ ∈ AbelianisationKernel p V := by
  obtain ⟨hz, h⟩ := h
  refine ⟨V.mul_mem (V.mul_mem hw hz) (V.inv_mem hw), fun φ hφ => ?_⟩
  have e : (⟨w * z * w⁻¹, V.mul_mem (V.mul_mem hw hz) (V.inv_mem hw)⟩ : V) = ⟨w, hw⟩ * ⟨z, hz⟩ * (⟨w, hw⟩ : V)⁻¹ := rfl
  rw [e, hφ.1.2, hφ.1.2, h φ hφ, padicHom_map_inv₂ p hφ]
  ring

theorem mul_mem_abelianisationKernel {V : Subgroup F} {z z' : F} (h : z ∈ AbelianisationKernel p V) (h' : z' ∈ AbelianisationKernel p V) : z * z' ∈ AbelianisationKernel p V := by
  obtain ⟨hz, h⟩ := h
  obtain ⟨hz', h'⟩ := h'
  refine ⟨V.mul_mem hz hz', fun φ hφ => ?_⟩
  have e : (⟨z * z', V.mul_mem hz hz'⟩ : V) = ⟨z, hz⟩ * ⟨z', hz'⟩ := rfl
  rw [e, hφ.1.2, h φ hφ, h' φ hφ, add_zero]

theorem mem_abelianisationKernel_of_mem_N {V : Subgroup F} (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) {n : F} (hn : n ∈ (ClosedNormalSubgroupData.N : Subgroup F)) :
    n ∈ AbelianisationKernel p V := ⟨hN hn, fun _ hφ => hφ.2 ⟨n, hN hn⟩ hn⟩

theorem commutator_mem_abelianisationKernel {V : Subgroup F} {a b : F} (ha : a ∈ V) (hb : b ∈ V) : cm a b ∈ AbelianisationKernel p V := by
  refine ⟨V.mul_mem (V.mul_mem (V.mul_mem ha hb) (V.inv_mem ha)) (V.inv_mem hb), fun φ hφ => ?_⟩
  have e : (⟨cm a b, V.mul_mem (V.mul_mem (V.mul_mem ha hb) (V.inv_mem ha)) (V.inv_mem hb)⟩ : V) =
    ⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : V)⁻¹ * (⟨b, hb⟩ : V)⁻¹ := rfl
  rw [e, hφ.1.2, hφ.1.2, hφ.1.2, padicHom_map_inv₂ p hφ, padicHom_map_inv₂ p hφ]
  ring

theorem mem_hm_of_mem_hw {V : Subgroup F} {k : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V k) : φ ∈ HomsKillingCusps p V :=
  ⟨FirstOrderJetsCompleteCurves.U.isHom_of_mem_weightHomsKillingCusps p ρ V h, h.2⟩

theorem list_prod_mul_left_of_mem_abelianisationKernel {V : Subgroup F} (l : List (V → ℂ_[p])) (hl : ∀ φ ∈ l, φ ∈ HomsKillingCusps p V) (z v : V)
    (hz : (z : F) ∈ AbelianisationKernel p V) : l.prod (z * v) = l.prod v := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    have h := hl φ (by simp)
    rw [List.prod_cons, Pi.mul_apply, Pi.mul_apply, ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ), h.1.2,
      hz.2 φ h, zero_add]

theorem polynomial_apply_kernel_mul {V : Subgroup F} {D : Set (ℕ × ℕ)} {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V D) (z v : V)
    (hz : (z : F) ∈ AbelianisationKernel p V) : h (z * v) = h v := by
  induction hh using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, -, l0, l1, -, -, h0, h1, rfl⟩ := hm
    rw [Pi.mul_apply, Pi.mul_apply, list_prod_mul_left_of_mem_abelianisationKernel p l0 (fun φ hφ => mem_hm_of_mem_hw p ρ (h0 φ hφ)) z v hz,
      list_prod_mul_left_of_mem_abelianisationKernel p l1 (fun φ hφ => mem_hm_of_mem_hw p ρ (h1 φ hφ)) z v hz]
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
  | smul a x _ hx => simp only [Pi.smul_apply, hx]

theorem map_mul_of_mem_abelianisationKernel {V : Subgroup F} {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D) {z : F}
    (hz : z ∈ AbelianisationKernel p V) (y : F) : f (z * y) = f z + f y := by
  have := polynomial_apply_kernel_mul p ρ (hf.2.2 y) ⟨z, hz.1⟩ 1 hz
  simp only [dy, mul_one, OneMemClass.coe_one, one_mul, hf.2.1] at this
  linear_combination this

theorem map_mul_sub_eq_map_conj {V : Subgroup F} {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D) {z w : F}
    (hz : z ∈ AbelianisationKernel p V) (hw : w ∈ V) : f (w * z) - f w = f (w * z * w⁻¹) := by
  have := map_mul_of_mem_abelianisationKernel p ρ hf (conj_mem_abelianisationKernel p hz hw) w
  rw [inv_mul_cancel_right] at this
  linear_combination this

theorem lf_apply_abelianisationKernel_eq_zero {V : Subgroup F} {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D)
    {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) (h0 : ∀ z ∈ AbelianisationKernel p V, f z = 0) {z : F} (hz : z ∈ AbelianisationKernel p V) :
    DifferenceContractionEnd κ f z = 0 :=
  hκ _ fun w hw => (map_mul_sub_eq_map_conj p ρ hf hz hw).trans (h0 _ (conj_mem_abelianisationKernel p hz hw))

theorem rf_apply_abelianisationKernel_eq_zero {V : Subgroup F} {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D)
    (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) {z : F} (hz : z ∈ AbelianisationKernel p V) : RightDefectOperator y f z = 0 := by
  have e : (fun w : F => f (z * w) - f z - f w) = 0 := by
    funext w
    rw [map_mul_of_mem_abelianisationKernel p ρ hf hz]
    simp
  show y (fun w : F => f (z * w) - f z - f w) = 0
  rw [e, map_zero]

theorem supportedInBidegrees_mono {V : Subgroup F} {S S' : Set (ℕ × ℕ)} {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (h : SupportedInBidegrees p ρ V S κ)
    (hS : S ⊆ S') : SupportedInBidegrees p ρ V S' κ := ⟨h.1, fun d hd => h.2 d fun h' => hd (hS h')⟩

end AbsoluteGrothendieck.DepthThreeToAllJets
