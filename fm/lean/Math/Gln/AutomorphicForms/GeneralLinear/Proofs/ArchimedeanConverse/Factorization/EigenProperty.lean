import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.KernelAtPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq upperBlock_archEmbedding)
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm act_cont moderateGrowth_act)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem act_tr (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (x : GL (Fin n) ℝ) {μ : G k n →₀ ℂ} (hμ : ∀ y ∈ μ.support, glInfiniteComponent y = 1) (Θ : G k n → ℂ) :
    act μ (fun g => Θ (g * jA A τ x)) = fun g => act μ Θ (g * jA A τ x) := by
  funext g
  rw [act_eq, act_eq]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mul_assoc, mul_assoc, comm hc (Or.inl (hμ y hy)) fun v => Or.inr (localComponent_placeEmbed hc A τ x v)]

theorem act_sub2 {H : Type} [Group H] (μ : H →₀ ℂ) (c1 c2 : ℂ) (φ ψ : H → ℂ) :
    act μ (fun g => c1 * φ g - c2 * ψ g) = fun g => c1 * act μ φ g - c2 * act μ ψ g := by
  funext g
  simp only [act_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem act_inv {μ : G k n →₀ ℂ} {Θ : G k n → ℂ} (h : IsInvariantRationalUnipotentFromRow n Θ) : IsInvariantRationalUnipotentFromRow n (act μ Θ) := by
  intro γ g hγ
  rw [act_eq, act_eq]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, h γ _ hγ]

theorem act_cen {μ : G k n →₀ ℂ} {Θ : G k n → ℂ} {ω : (Ad k)ˣ → ℂ} (h : ∀ z g, Θ (blockScalarDiagonal n z * g) = ω z * Θ g) (z g) : act μ Θ (blockScalarDiagonal n z * g) = ω z * act μ Θ g := by
  rw [act_eq, act_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, h]; ring

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem cq_act_of_lev (K : AdelicBasicFacts) (hW : GodementJacquetEquationOfWhittaker) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {S : Finset (Pl k)} {M M' a β ω r} {Θ : G k (m + 1) → ℂ} {μ : G k (m + 1) →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y)
    (h : GlobalWhittakerConditions A S M a β ω r Θ) (hl : Lev Set.univ M' (act μ Θ)) : GlobalWhittakerConditions A S M' a β ω r (act μ Θ) :=
  ⟨moderateGrowth_act K.ht μ h.1, act_inv h.2.1, act_cen h.2.2.1, fun u hu => GeneralLinearForms.Proofs₂.TestVectorFinitePlaces.o_sat K.cmp K.cos hμ hu (h.2.2.2.1 u hu),
    fun τ => (hW k A (m + 1) r τ _ Θ h.1 (h.2.2.2.2.1 τ)).2 μ fun y hy => (hμ y hy).1, hl⟩

theorem van (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : MirabolicExpansion.St_co1) {S : Finset (Pl k)} {Ξ Ξ₁ : G k (m + 1) → ℂ} {ω : (Ad k)ˣ → ℂ} {aS : G k m → ℂ} {Sh : G k (m + 1) → ℂ}
    (hc : Continuous Ξ) (hi : IsInvariantRationalUnipotentFromRow (m + 1) Ξ) (hz : ∀ z g, Ξ (blockScalarDiagonal (m + 1) z * g) = ω z * Ξ g)
    (hcut : ∀ h y, IsTrivialOffPlaces S h → Ofs S y → co 1 0 Ξ (uh h * y) = aS h * co 1 0 Ξ₁ y)
    (hSh : ∀ y x, (∀ u ∉ S, gv u y = 1) → EisensteinSums.IsTrivialAtInfinityAndOn S x → co 1 0 Ξ₁ (y * x) = co 1 0 Ξ₁ y * Sh x)
    (h0 : ∀ x, co 1 0 Ξ₁ (uh (jE x)) = 0) : ∀ g ∈ CentreMirabolicLocus S, co 1 0 Ξ g = 0 := by
  intro g hg
  obtain ⟨z, y, h, x, y', hy, hh, hy', rfl⟩ := exists_iwasawa_decomposition_on_off K.cmp K.mat hg
  have e : ∀ u, gv u (uh (jE x : G k m)) = 1 := fun u => by
    show gv u (up m.le_succ (jE x : G k m)) = 1
    rw [localComponent_upperBlock K.mat, ((K.cmp k m).jE x).2, map_one]
  rw [(h1 k (m + 1) 1).cen 0 Ξ z _ (hz z), (hC k (m + 1) 1 Ξ (m + 1) hc hi 0 (Nat.zero_le _)).2.2.1 _ _ (((K.mat _ _).z0 _).2.2.1.1 hy),
    hcut h _ hh (fun u hu => by rw [map_mul, e, hy'.2 u hu, one_mul]), hSh _ _ (fun u _ => e u) hy', h0]
  simp

theorem update_mul_whittaker_kernel (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : MirabolicExpansion.St_co1) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {ω : (Ad k)ˣ → ℂ} {Θ : G k (m + 1) → ℂ} {r' : ℕ} (hc : Continuous Θ)
    (hi : IsInvariantRationalUnipotentFromRow (m + 1) Θ) (hz : ∀ z g, Θ (blockScalarDiagonal (m + 1) z * g) = ω z * Θ g) (hb : ∀ g : G k (m + 1), ∃ C : ℝ, ∀ τ x, ‖co 1 0 Θ (g * jA A τ x)‖ ≤ C * bn x ^ r')
    {κ : GL (Fin (m + 1)) ℝ → ℂ} {b : GL (Fin (m + 1)) ℝ → ℝ} {a : GL (Fin m) ℝ → ℂ} (ha : a 1 = 1)
    (hco : ∀ g, co 1 0 (cJ A τ κ Θ) g = GeneralLinearIntegral volume fun x => co 1 0 Θ (g * jA A τ x) * κ x)
    (hk : ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ) (ω : ℝˣ → ℂ), Continuous W → (∀ y g, Uni y → W (y * g) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) * W g) → (∀ x, ‖W x‖ ≤ C * bn x ^ r') →
      (∀ z g, W (blockScalarDiagonal (m + 1) z * g) = ω z * W g) → ∀ h, cvR W κ (up m.le_succ h) = a h * GeneralLinearIntegral volume fun x => W x * b x)
    (ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) (hE : ∀ i, i ≠ τ → ∀ h g, gA A i g = 1 → co 1 0 Θ (jA A i (up m.le_succ h) * g) = ai i h * co 1 0 Θ g) :
    (∀ g, gA A τ g = 1 → co 1 0 (cJ A τ κ Θ) g = GeneralLinearIntegral volume fun t => co 1 0 Θ (g * jA A τ t) * b t) ∧
    ∀ i h g, gA A i g = 1 → co 1 0 (cJ A τ κ Θ) (jA A i (up m.le_succ h) * g) = Function.update ai τ a i h * co 1 0 (cJ A τ κ Θ) g := by
  have kv : ∀ g, gA A τ g = 1 → co 1 0 (cJ A τ κ Θ) g = GeneralLinearIntegral volume fun t => co 1 0 Θ (g * jA A τ t) * b t := by
    intro g hg
    have := coeff_placeConvolution_eq_integral K hC h1 A τ hc hi hz hb hco hk hg 1
    rwa [map_one, map_one, one_mul, ha, one_mul] at this
  refine ⟨kv, fun i h g hg => ?_⟩
  by_cases e : i = τ
  · subst e
    rw [Function.update_self, coeff_placeConvolution_eq_integral K hC h1 A i hc hi hz hb hco hk hg h, kv g hg]
  · rw [Function.update_of_ne e, hco, hco, mul_comm, ← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    congr 1
    funext t
    rw [mul_assoc, hE i e h _ (by rw [map_mul, hg, placeComponent_placeEmbed K.cmp, if_neg e, one_mul])]
    ring

end

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
