import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.EigenProperty

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm act_cont moderateGrowth_act)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

def InductionStepProperty (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n r r' : ℕ) : Prop := ∀ (S : Finset (Pl k)) M a β ω (Θ : G k n → ℂ), GlobalWhittakerConditions A S M a β ω r Θ →
  (∀ τ x₀, GlobalWhittakerConditions A S M a β ω r fun g : G k n => Θ (g * jA A τ x₀)) ∧ (∀ g : G k n, ∃ C : ℝ, ∀ τ x, ‖co 1 0 Θ (g * jA A τ x)‖ ≤ C * bn x ^ r') ∧
  ∀ τ (κ₁ : GL (Fin n) ℝ → ℂ), Measurable κ₁ → IGc volume (fun x => κ₁ x * (bn x ^ r' : ℝ)) → GlobalWhittakerConditions A S M a β ω r (cJ A τ κ₁ Θ) ∧
    (∀ g, co 1 0 (cJ A τ κ₁ Θ) g = GeneralLinearIntegral volume fun x => co 1 0 Θ (g * jA A τ x) * κ₁ x) ∧
    ∀ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, glInfiniteComponent y = 1) → cJ A τ κ₁ (act μ Θ) = act μ (cJ A τ κ₁ Θ)

theorem step (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : MirabolicExpansion.St_co1) (hUq : EigenvectorFromZeros.St_uniq) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {S : Finset (Pl k)} {M M' a β ω r r'} {Θ₁ : G k (m + 1) → ℂ}
    {ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ} (J : InductionStepProperty A (m + 1) r r') (hM' : IsModulus₂ S M') (hC1 : GlobalWhittakerConditions A S M a β ω r Θ₁)
    (hE : ∀ τ h g, gA A τ g = 1 → co 1 0 Θ₁ (jA A τ (up m.le_succ h) * g) = ai τ h * co 1 0 Θ₁ g)
    {μ : G k (m + 1) →₀ ℂ} {aS : G k m → ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y)
    (hcut : ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → Lev Set.univ M' (act μ Θ) ∧ ColumnMeansVanishOn 1 {g | ∀ u ∈ S, HasLastRowZeroOffDiagonal (gv u g)} (act μ Θ) ∧
      ∀ h y, IsTrivialOffPlaces S h → Ofs S y → co 1 0 (act μ Θ) (uh h * y) = aS h * co 1 0 Θ y)
    {Sh : G k (m + 1) → ℂ} (hSh : ∀ Φ : G k (m + 1) → ℂ, Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → (∀ u ∉ S, Sat u Φ (a u)) → ∀ y x, (∀ u ∉ S, gv u y = 1) → EisensteinSums.IsTrivialAtInfinityAndOn S x →
      co 1 0 Φ (y * x) = co 1 0 Φ y * Sh x)
    {κ : GL (Fin (m + 1)) ℝ → ℂ} {b : GL (Fin (m + 1)) ℝ → ℝ} {a' : GL (Fin m) ℝ → ℂ} (κm : Measurable κ) (κi : IGc volume (fun x => κ x * (bn x ^ r' : ℝ))) (ha : a' 1 = 1)
    (hk : ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ) (ω : ℝˣ → ℂ), Continuous W → (∀ y g, Uni y → W (y * g) = ek (((1 : ℤ) : ℝ) * SymmetricFunctions.sup 0 y) * W g) → (∀ x, ‖W x‖ ≤ C * bn x ^ r') →
      (∀ z g, W (blockScalarDiagonal (m + 1) z * g) = ω z * W g) → ∀ h, cvR W κ (up m.le_succ h) = a' h * GeneralLinearIntegral volume fun x => W x * b x)
    (τ : k →+* ℂ) (x : GL (Fin (m + 1)) ℝ) (y : G k (m + 1)) :
    co 1 0 (cJ A τ κ Θ₁) 1 * co 1 0 (cJ A τ κ fun g => act μ Θ₁ (g * jA A τ x)) y =
      co 1 0 (cJ A τ κ fun g => Θ₁ (g * jA A τ x)) 1 * co 1 0 (cJ A τ κ (act μ Θ₁)) y := by
  have hμ0 : ∀ y ∈ μ.support, glInfiniteComponent y = 1 := fun y hy => (hμ y hy).1
  have J1 := J S M a β ω Θ₁ hC1
  have hCx := J1.1 τ x
  have Jx := J S M a β ω _ hCx
  obtain ⟨qb, cob, cmb⟩ := J1.2.2 τ κ κm κi
  obtain ⟨qa, coa, cma⟩ := Jx.2.2 τ κ κm κi
  set Θx : G k (m + 1) → ℂ := fun g => Θ₁ (g * jA A τ x) with hΘx
  set Θa := cJ A τ κ Θx with hΘa
  set Θb := cJ A τ κ Θ₁ with hΘb
  have hEx : ∀ i, i ≠ τ → ∀ h g, gA A i g = 1 → co 1 0 Θx (jA A i (up m.le_succ h) * g) = ai i h * co 1 0 Θx g := by
    intro i hi h g hg
    rw [hΘx, (h1 k (m + 1) 1).rt, (h1 k (m + 1) 1).rt, mul_assoc, hE i h _ (by rw [map_mul, hg, placeComponent_placeEmbed K.cmp, if_neg hi, one_mul])]
  have Ea := (update_mul_whittaker_kernel K hC h1 A τ hCx.1.1 hCx.2.1 hCx.2.2.1 Jx.2.1 ha coa hk ai hEx).2
  have Eb := (update_mul_whittaker_kernel K hC h1 A τ hC1.1.1 hC1.2.1 hC1.2.2.1 J1.2.1 ha cob hk ai fun i _ => hE i).2
  set c1 := co 1 0 Θb 1 with hc1
  set c2 := co 1 0 Θa 1 with hc2
  set Ξ₁ : G k (m + 1) → ℂ := fun g => c1 * Θa g - c2 * Θb g with hΞ₁
  have coΞ : ∀ g, co 1 0 Ξ₁ g = c1 * co 1 0 Θa g - c2 * co 1 0 Θb g := co_sub2 K 0 c1 c2 qa.1.1 qb.1.1
  have cΞ : Continuous Ξ₁ := (continuous_const.mul qa.1.1).sub (continuous_const.mul qb.1.1)
  have iΞ : IsInvariantRationalUnipotentFromRow (m + 1) Ξ₁ := fun γ g hγ => by simp only [hΞ₁]; rw [qa.2.1 γ g hγ, qb.2.1 γ g hγ]
  have lΞ : Lev Set.univ M Ξ₁ := fun y g hy => by simp only [hΞ₁]; rw [qa.2.2.2.2.2 y g hy, qb.2.2.2.2.2 y g hy]
  have zΞ : ∀ z g, Ξ₁ (blockScalarDiagonal (m + 1) z * g) = ω z * Ξ₁ g := fun z g => by simp only [hΞ₁]; rw [qa.2.2.1, qb.2.2.1]; ring
  obtain ⟨lev', z00, cut⟩ := hcut Ξ₁ cΞ iΞ lΞ
  have h0 : ∀ x', co 1 0 Ξ₁ (uh (jE x')) = 0 := by
    intro x'
    rw [coΞ, apply_eq_prod_places_mul K.cmp K.mat A _ _ Ea Finset.univ x' (fun i hi => absurd (Finset.mem_univ i) hi),
      apply_eq_prod_places_mul K.cmp K.mat A _ _ Eb Finset.univ x' (fun i hi => absurd (Finset.mem_univ i) hi)]
    ring
  have sΞ : ∀ y x, (∀ u ∉ S, gv u y = 1) → EisensteinSums.IsTrivialAtInfinityAndOn S x → co 1 0 Ξ₁ (y * x) = co 1 0 Ξ₁ y * Sh x := by
    intro y x hy hx
    rw [coΞ, coΞ, hSh _ qa.1.1 qa.2.1 qa.2.2.2.1 y x hy hx, hSh _ qb.1.1 qb.2.1 qb.2.2.2.1 y x hy hx]; ring
  have hv := van K hC h1 (act_cont μ cΞ) (act_inv iΞ) (act_cen zΞ) cut sΞ h0
  have hz : act μ Ξ₁ = 0 := hUq k m S M' 1 _ one_ne_zero hM' (act_cont μ cΞ) (act_inv iΞ) lev'
    (fun p hp hp' g hg => z00 p hp hp' g hg.2) hv
  have e1 : act μ Θa = cJ A τ κ fun g => act μ Θ₁ (g * jA A τ x) := by rw [← act_tr K.cmp A τ x hμ0, cma μ hμ0]
  have e2 : act μ Θb = cJ A τ κ (act μ Θ₁) := (cmb μ hμ0).symm
  have e3 : co 1 0 (act μ Ξ₁) y = c1 * co 1 0 (act μ Θa) y - c2 * co 1 0 (act μ Θb) y := by
    rw [hΞ₁, act_sub2]
    exact co_sub2 K 0 c1 c2 (act_cont μ qa.1.1) (act_cont μ qb.1.1) y
  have e4 : co 1 0 (act μ Ξ₁) y = 0 := by
    rw [hz]
    have := co_sub2 K 0 0 0 (continuous_const : Continuous fun _ : G k (m + 1) => (0 : ℂ)) (continuous_const : Continuous fun _ : G k (m + 1) => (0 : ℂ)) y
    simp only [zero_mul, sub_self] at this
    exact this
  rw [← e1, ← e2]
  exact sub_eq_zero.1 (e3.symm.trans e4)

end

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
