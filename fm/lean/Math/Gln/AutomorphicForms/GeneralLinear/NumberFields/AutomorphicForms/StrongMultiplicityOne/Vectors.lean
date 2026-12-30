import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.TranslateSpan
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]

namespace Vcs
open TranslateOrthogonality BipolarTranslateSpan
theorem ev2 (hr : St_reg k n) (x x' : G k n) (c : ℂ) : ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = w x - c * w x' := by
  obtain ⟨Λ, r, e⟩ := hr.1 Bool Measure.count (fun b => cond b 1 (-c)) (fun b => cond b x x') .of_finite (measurable_of_finite _)
  exact ⟨Λ, r, fun w => by rw [e, integral_count]; simp [sub_eq_add_neg]⟩
end Vcs
open TranslateOrthogonality BipolarTranslateSpan Vcs in
theorem vcs (hn : 0 < n) (hi : St_inv k n) (hr : St_reg k n) (hp : St_perp k n) (hb : BipolarKernelExistence k n) : St_vecs k n := by
  intro φ hφ hZ
  have := fin (k := k) hn
  have cusp := GeneralLinearForms.Main.Top.adelicAnalysis_cusp_holds k n
  have hA : ({φ} : Set (AdelicBoundedContinuous k n)) ⊆ CentralInvariantCuspForms := Set.singleton_subset_iff.2 ⟨(cusp φ).1 hφ, hZ⟩
  obtain ⟨η, hη, cη, -⟩ := (GeneralLinearForms.Main.Top.adelic_analysis_character_statement k).1 ⟨n, hn, φ, hφ⟩
  obtain ⟨μ, c, hμ, c0, hc⟩ := hi
  have gV : IsCarrierOfGoodSubmodule (perp (perp {φ})) := (hp _ (perp_subset_centralInvariantCuspForms _)).1
  have sub := sub_perp_perp hn hA
  have B := (hb _ (perp_subset_centralInvariantCuspForms _) gV).2 {φ} sub (by rw [Set.inter_comm]; exact inter_perp hn _)
  have fe : fns {φ} = {⇑φ} := Set.image_singleton
  have cen : ∀ w ∈ perp (perp {φ}), ∀ z (c : ℂ), (∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) → ∀ g, w (blockScalarDiagonal n z * g) = c * w g := fun w hw z c h g => by
    obtain ⟨Λ, r, e⟩ := ev2 hr (blockScalarDiagonal n z * g) g c
    rw [← sub_eq_zero, ← e]
    refine (B w hw).1 Λ r ?_
    rintro _ rfl
    funext y
    rw [cf, e, rightTranslate_apply₃, rightTranslate_apply₃, mul_assoc, h, sub_self]; rfl
  have l2 : ∀ u ∈ perp (perp {φ}), ∀ w : AdelicBoundedContinuous k n, IsInvariantRationalUnipotentFromRow n w → (∀ z g, w (blockScalarDiagonal n z * g) = η z * w g) →
      ∫ y, ‖u y.out⁻¹ - w y.out⁻¹‖ ^ 2 ∂μ = c * n2 ⇑(u - w) := fun u hu w i h => by
    have i' : IsInvariantRationalUnipotentFromRow n ⇑(u - w) := fun γ g hγ => by
      show u _ - w _ = u _ - w _
      rw [hu.1.1.1 γ g hγ, i γ g hγ]
    have h' : ∀ z g, (u - w) (blockScalarDiagonal n z * g) = η z * (u - w) g := fun z g => by
      show u _ - w _ = _ * (u _ - w _)
      rw [cen u hu z _ (cη z), h, mul_sub]
    have := hc η _ _ hη i' i' fun z g => ⟨h' z g, h' z g⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← inner_self_eq_normSq, ← this, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  have main : generatedCuspForms ⇑φ = fns (perp (perp {φ}) \ {0}) := by
    ext ψ
    constructor
    · rintro ⟨hψ, h1, h2⟩
      obtain ⟨C, hC⟩ := hψ.bdd
      obtain ⟨ψ, rfl⟩ : ∃ w : AdelicBoundedContinuous k n, ⇑w = ψ := ⟨.ofNormedAddCommGroup ψ hψ.cont C hC, rfl⟩
      have z : ψ ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n)) := ⟨(cusp ψ).1 hψ, fun x g => by
        rw [h1 _ 1 (fun g => by rw [hZ, one_mul]), one_mul]⟩
      have key : ∀ p ∈ perp {φ}, ip ψ p = 0 := fun p hq => by
        obtain ⟨Λ, -, e⟩ := exists_regular_functional_eq_inner hn hr p
        have np : 0 ≤ n2 p := by rw [n2J]; positivity
        have : ‖ip ψ p‖ ^ 2 ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
          obtain ⟨u, hu, d⟩ := h2 μ ((hμ μ).2 rfl) (c * (ε / (n2 p + 1))) (by positivity)
          obtain ⟨u, hu', rfl⟩ := exists_mem_boundedTranslateSpan_coe_eq (fe ▸ hu)
          have uV := boundedTranslateSpan_subset gV sub hu'
          rw [l2 u uV ψ z.1.1 fun z => h1 z _ (cη z)] at d
          have d' := (lt_div_iff₀ (by positivity)).1 (lt_of_mul_lt_mul_left d c0.le)
          have s := cs (u - ψ) p
          have nu : 0 ≤ n2 ⇑(u - ψ) := by rw [n2J]; positivity
          rw [← e, map_sub, e, e, inner_eq_zero_of_mem_perp uV hq, zero_sub, norm_neg] at s
          nlinarith
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (by positivity)))
      refine ⟨ψ, ⟨⟨z, fun p hq y => ?_⟩, fun h0 => hψ.ne (by rw [show ψ = 0 from h0]; rfl)⟩, rfl⟩
      rw [ip_rightTranslate_left hn z hq.1]
      exact key _ (rightTranslate_mem_perp hq _)
    · rintro ⟨w, ⟨hw, w0⟩, rfl⟩
      refine ⟨(cusp w).2 w.continuous hw.1.1 (fun z => ⟨_, cen w hw z _ (cη z)⟩) ⟨_, w.norm_coe_le_norm⟩
        (fun h => w0 (by ext g; exact congrFun h g)), cen w hw, fun μ' h' ε hε => ?_⟩
      obtain rfl := (hμ μ').1 h'
      obtain ⟨u, hu, d⟩ := (B w hw).2.2 (ε / c) (by positivity)
      refine ⟨u, fe ▸ hu, ?_⟩
      obtain ⟨u, hu', rfl⟩ := exists_mem_boundedTranslateSpan_coe_eq hu
      show ∫ y, ‖u y.out⁻¹ - w y.out⁻¹‖ ^ 2 ∂μ' < ε
      rw [l2 u (boundedTranslateSpan_subset gV sub hu') w hw.1.1.1 fun z => cen w hw z _ (cη z), mul_comm]
      exact (lt_div_iff₀ c0).1 d
  refine ⟨main, fun ψ h => ?_⟩
  rw [main] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact fe ▸ (B w hw.1).2.1

end GeneralLinearForms.MultOne
