import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Steps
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

namespace irr
theorem mul_app {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a b : H ≃ₗᵢ[ℂ] H) (x : H) : (a * b) x = a (b x) := rfl
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : G k n →* H ≃ₗᵢ[ℂ] H)

omit [AdeleTopologyProperties k] [CompleteSpace H] in
theorem adj (g : G k n) (D ξ : H) : ⟪D, U g ξ⟫_ℂ = ⟪U g⁻¹ D, ξ⟫_ℂ := by
  rw [← (U g).inner_map_map (U g⁻¹ D), ← mul_app, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem smooth (hU : ∀ η, Continuous fun g => U g η) {α : G k n → ℝ} (hα : Continuous α) (hc : HasCompactSupport α)
    (W : Submodule ℂ H) (hW : IsClosed (W : Set H)) (hs : ∀ g, ∀ η ∈ W, U g η ∈ W) {D : H} (hD : D ∈ W) :
    ∃ D' ∈ W, ∀ ξ, cv α (cv α fun g => ⟪D, U g ξ⟫_ℂ) 1 = ⟪D', ξ⟫_ℂ := by
  have hα' : Continuous fun y => (α y : ℂ) := Complex.continuous_ofReal.comp hα
  have hc' : HasCompactSupport fun y => (α y : ℂ) := hc.comp_left Complex.ofReal_zero
  have i1 : ∀ ξ, Integrable (fun y => (α y : ℂ) • U y ξ) (Measure.haar : Measure (G k n)) := fun ξ =>
    (hα'.smul (hU ξ)).integrable_of_hasCompactSupport hc'.smul_right
  have i2 : ∀ ξ, Integrable (fun y => (α y : ℂ) • U y⁻¹ ξ) (Measure.haar : Measure (G k n)) := fun ξ =>
    (hα'.smul ((hU ξ).comp continuous_inv)).integrable_of_hasCompactSupport hc'.smul_right
  obtain ⟨A, hA⟩ : ∃ A : H → H, ∀ D ξ, ⟪D, A ξ⟫_ℂ = ∫ y, (α y : ℂ) * ⟪D, U y ξ⟫_ℂ ∂Measure.haar :=
    ⟨_, fun D ξ => by rw [← integral_inner (i1 ξ)]; simp only [inner_smul_right]⟩
  obtain ⟨B, hB⟩ : ∃ B : H → H, ∀ D ξ, ⟪B D, ξ⟫_ℂ = ∫ y, (α y : ℂ) * ⟪U y⁻¹ D, ξ⟫_ℂ ∂Measure.haar :=
    ⟨_, fun D ξ => by
      rw [← inner_conj_symm, ← integral_inner (i2 D), ← integral_conj]
      simp only [inner_smul_right, map_mul, inner_conj_symm, Complex.conj_ofReal]⟩
  have AB : ∀ D ξ, ⟪D, A ξ⟫_ℂ = ⟪B D, ξ⟫_ℂ := fun D ξ => by simp only [hA, hB, adj U _ D]
  have BW : ∀ D ∈ W, B D ∈ W := fun D hD => by
    have : CompleteSpace W := hW.completeSpace_coe
    rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal']
    intro ξ hξ
    rw [hB]
    simp only [fun y : G k n => (W.mem_orthogonal ξ).1 hξ _ (hs y⁻¹ D hD), mul_zero, integral_zero]
  have cA : ∀ ξ, cv α (fun g => ⟪D, U g ξ⟫_ℂ) = fun g => ⟪D, U g (A ξ)⟫_ℂ := fun ξ => funext fun g => by
    rw [adj U g, hA, cv]
    simp only [← adj U g, map_mul, mul_app]
  refine ⟨B (B D), BW _ (BW _ hD), fun ξ => ?_⟩
  rw [cA, cA, ← AB, ← AB]
  simp only [map_one]
  rfl
end

def IsHilbertSpaceCoefficient (c : G k n → ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : G k n →* H ≃ₗᵢ[ℂ] H) (ξ : H),
    (∀ η, Continuous fun g => U g η) ∧ (∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g, ∀ η ∈ W, U g η ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ g, ⟪ξ, U g ξ⟫_ℂ = c g

omit [AdeleTopologyProperties k] in
theorem twist {c χ : G k n → ℂ} (h : IsHilbertSpaceCoefficient c) (hc : Continuous χ) (h1 : ∀ g, ‖χ g‖ = 1) (hm : ∀ a b, χ (a * b) = χ a * χ b) :
    IsHilbertSpaceCoefficient fun g => χ g * c g := by
  obtain ⟨H, _, _, _, U, ξ, a, b, e⟩ := h
  have h0 : ∀ g, χ g ≠ 0 := fun g e => by simpa [e] using h1 g
  obtain ⟨U0, hU⟩ : ∃ U0 : G k n → H ≃ₗᵢ[ℂ] H, ∀ g η, U0 g η = χ g • U g η :=
    ⟨fun g => (U g).trans ⟨LinearEquiv.smulOfNeZero ℂ H (χ g) (h0 g), fun x => by
      rw [LinearEquiv.smulOfNeZero_apply, norm_smul, h1, one_mul]⟩, fun g η => rfl⟩
  let U' : G k n →* H ≃ₗᵢ[ℂ] H := MonoidHom.mk' U0 fun a b => LinearIsometryEquiv.ext fun x => by
    rw [mul_app, hU, hU, hU, hm, map_mul, mul_app, LinearIsometryEquiv.map_smul, mul_smul]
  have hU' : ∀ g η, U' g η = χ g • U g η := hU
  refine ⟨H, _, _, inferInstance, U', ξ, fun η => ?_, fun W hW hs => b W hW fun g η hη => ?_, fun g => ?_⟩
  · simp only [hU']
    exact hc.smul (a η)
  · exact (W.smul_mem_iff (h0 g)).1 (hU' g η ▸ hs g η hη)
  · rw [hU', inner_smul_right, e]

theorem zi (hperp : St_perp k n) (hbip : BipolarKernelExistence k n) (hvecs : St_vecs k n) (hhil : HilbertSpaceRealization₂ k n) (φ : AdelicBoundedContinuous k n) (hφ : Irr ⇑φ) (hz : IsPositiveScalarInvariant φ)
    (c : ℝ) (hc : 0 < c) : IsHilbertSpaceCoefficient fun g => c * ip (RightTranslationOperator₂ g φ) φ := by
  have pz : ∀ A : Set (AdelicBoundedContinuous k n), perp A ⊆ CentralInvariantCuspForms := fun A w hw => hw.1
  have φz : φ ∈ CentralInvariantCuspForms := ⟨(Main.Top.adelicAnalysis_cusp_holds k n φ).1 hφ.1, hz⟩
  have hG := (hperp _ (pz {φ})).1
  have hB := (hbip _ (pz _) hG).1
  have hv := (hvecs φ hφ.1 hz).1
  have φV : φ ∈ perp (perp {φ}) := (hperp {φ} (Set.singleton_subset_iff.2 φz)).2.1 rfl
  obtain ⟨V, hV, e⟩ := hG
  have Vz : (V : Set (AdelicBoundedContinuous k n)) ⊆ CentralInvariantCuspForms := e ▸ pz _
  rw [e] at hB hv φV
  obtain ⟨H, _, _, _, U, J, hd, hU, hi, hD⟩ := hhil V Vz hV
  have UJ : ∀ y (w : V), U y (J w) = J ⟨RightTranslationOperator₂ y w.1, hV.2.1 _ w.2 y⟩ := fun y w => (hi w _).2 y rfl
  have ext : ∀ D D' : H, (∀ w, ⟪D, J w⟫_ℂ = ⟪D', J w⟫_ℂ) → D = D' := fun D D' h => ext_inner_right ℂ fun x =>
    hd.induction_on x (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) h
  have K : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g, ∀ η ∈ W, U g η ∈ W) → W ≠ ⊥ → ∃ p : V, p.1 ≠ 0 ∧ J p ∈ W := fun W hW hs hne => by
    obtain ⟨D, hDW, hD0⟩ := W.ne_bot_iff.1 hne
    obtain ⟨Λ, h1, h2⟩ := hD D
    obtain ⟨M, α, hα, p, pV, p0, hp⟩ := hB Λ h1 (by
      by_contra hh
      exact hD0 (ext D 0 fun w => by
        rw [inner_zero_left, ← h2]
        by_contra h0
        exact hh ⟨w.1, w.2, h0⟩))
    obtain ⟨D', a, b⟩ := smooth U hU hα.cont hα.cpt W hW hs hDW
    refine ⟨⟨p, pV⟩, p0, ?_⟩
    rw [ext (J ⟨p, pV⟩) D' fun w => ?_]
    · exact a
    · rw [(hi w _).1, ← b, hp w.1 w.2]
      congr 2
      funext g
      rw [UJ, ← h2]
      rfl
  refine ⟨H, _, _, inferInstance, U, ((√c : ℝ) : ℂ) • J ⟨φ, φV⟩, hU, fun W hW hs => ?_, fun g => ?_⟩
  · by_contra hh
    rw [not_or] at hh
    have : CompleteSpace W := hW.completeSpace_coe
    have hs' : ∀ g, ∀ η ∈ Wᗮ, U g η ∈ Wᗮ := fun g η hη => (W.mem_orthogonal _).2 fun x hx => by
      rw [adj]
      exact (W.mem_orthogonal _).1 hη _ (hs _ x hx)
    obtain ⟨p, p0, hp⟩ := K W hW hs hh.1
    obtain ⟨p', p0', hp'⟩ := K Wᗮ W.isClosed_orthogonal hs' fun e => hh.2 (W.orthogonal_eq_bot_iff.1 e)
    have m : ∀ p : V, p.1 ≠ 0 → ⇑p.1 ∈ generatedCuspForms ⇑φ := fun p h => hv ▸ ⟨p.1, ⟨p.2, h⟩, rfl⟩
    have h1 : p'.1 ∈ perp {p.1} := ⟨Vz p'.2, fun a ha y => by
      rw [ha, ← (hi ⟨RightTranslationOperator₂ y p'.1, hV.2.1 _ p'.2 y⟩ p).1, ← UJ]
      exact (W.mem_orthogonal _).1 (hs' y _ hp') _ hp⟩
    have h2 := m p' p0'
    rw [← hφ.2 _ (m p p0), (hvecs p.1 (m p p0).1 (Vz p.2).2).1] at h2
    obtain ⟨q, hq, e'⟩ := h2
    have e'' : q = p'.1 := DFunLike.coe_injective e'
    exact p0' ((hperp _ (pz {p.1})).2.2.1 ⟨h1, e'' ▸ hq.1⟩)
  · rw [LinearIsometryEquiv.map_smul, inner_smul_left, inner_smul_right, UJ, (hi _ _).1, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
end irr

open irr in
theorem irr (hn : 0 < n) (hinv : St_inv k n) (hperp : St_perp k n) (hbip : BipolarKernelExistence k n) (hvecs : St_vecs k n) (hmain : St_main k n)
    (hhil : HilbertSpaceRealization₂ k n) : St_irr k n := by
  intro φ μ hφ hμ
  obtain ⟨μ0, c, hu, hc, hf⟩ := hinv
  obtain rfl := (hu μ).1 hμ
  obtain ⟨u, hz⟩ : ∃ u : ℝ, IsPositiveScalarInvariant (tw u φ) := Main.Top.s_ClassicalMaassForms_twistFixedByPositiveScalars k ⟨n, hn, φ, hφ.1⟩
  have hI : Irr (tw u φ) := ⟨(Main.Top.s_ClassicalMaassForms_St_Etw k n u φ).2.2.2.1 hφ.1, fun ψ hψ => by
    rw [hmain.1 φ u hφ.1] at hψ ⊢
    obtain ⟨ψ₀, h0, rfl⟩ := hψ
    rw [hmain.1 ψ₀ u h0.1, hφ.2 ψ₀ h0]⟩
  obtain ⟨w, hw⟩ := Proofs₂.GlobalArchimedeanVectors_cjC.exists_boundedContinuous_of_cuspForm hI.1
  obtain ⟨η, hη, descentField1, -⟩ := (Main.Top.adelic_analysis_character_statement k).1 ⟨n, hn, _, hI.1⟩
  have hcen' : ∀ z g, w (blockScalarDiagonal n z * g) = η z * w g := hw ▸ descentField1
  have hq : IsInvariantRationalUnipotentFromRow n w := hw ▸ ((Main.Top.adelicAnalysis_cusp_holds k n _).1 hI.1).1
  have L := Main.Top.adelic_analysis_logarithm_statement k
  have lm : ∀ a b : G k n, RankinSelbergDefinitions.lnd (a * b) = RankinSelbergDefinitions.lnd a + RankinSelbergDefinitions.lnd b := fun a b => by
    unfold RankinSelbergDefinitions.lnd
    rw [map_mul, L.mul]
  have lc : Continuous (RankinSelbergDefinitions.lnd : G k n → ℝ) := L.cont.comp GeneralLinearGroup.continuous_det
  have := twist (χ := fun g => Complex.exp ((-(u * RankinSelbergDefinitions.lnd g) : ℝ) * Complex.I)) (zi hperp hbip hvecs hhil w (hw ▸ hI) (hw ▸ hz) c hc)
    (by fun_prop) (fun g => Complex.norm_exp_ofReal_mul_I _) fun a b => by
      rw [← Complex.exp_add, lm]
      congr 1
      push_cast
      ring
  show IsHilbertSpaceCoefficient fun g => ∫ y, φ (y.out⁻¹ * g) * star (φ y.out⁻¹) ∂μ
  convert this using 2 with g
  rw [← hf η (RightTranslationOperator₂ g w) w hη (fun γ x e => (congrArg w (mul_assoc _ _ _)).trans (hq γ (x * g) e)) hq
    fun z x => ⟨(congrArg w (mul_assoc _ _ _)).trans (hcen' z (x * g)), hcen' z x⟩, ← integral_const_mul]
  congr 1
  funext y
  show _ = _ * (w (y.out⁻¹ * g) * _)
  generalize y.out⁻¹ = x
  have e : Complex.exp ((-(u * RankinSelbergDefinitions.lnd g) : ℝ) * Complex.I) * Complex.exp (u * RankinSelbergDefinitions.lnd (x * g) * Complex.I) * star (Complex.exp (u * RankinSelbergDefinitions.lnd x * Complex.I)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, lm, ← Complex.exp_zero]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hw, tw, tw, star_mul']
  linear_combination (-(φ (x * g) * star (φ x))) * e

end GeneralLinearForms.MultOne
