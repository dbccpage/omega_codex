import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.FibrewiseSums
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.KernelSpectralExpansion
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂ Gam AdelicUnipotentRadicals Triv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace KernelTestFunction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} {μ : Measure (G K n)} {D : Set (G K n)} {σ : Cusp K (Fin n)}
theorem closedInv (s : IsHaarFundamentalDomainSetting c μ D) (hσ : Cen σ.1 0) : SymplecticTransfer.ClosedInv (Gam K n c) (AdelicUnipotentRadicals K n) μ D σ.1 := by
  obtain ⟨hn, hc, hμ, hD⟩ := s
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.cnt c
  have := S.uhA μ hμ
  obtain ⟨b1, -⟩ := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n c μ D hD hn hc
  exact ((b1 _).2 ⟨σ, rfl, ⟨0, hσ, by simp⟩⟩).1
theorem isKernelOn_unique (s : IsHaarFundamentalDomainSetting c μ D) (hσ : Cen σ.1 0) {h : G K n → ℂ} {k k' : G K n → G K n → ℂ}
    (h₁ : IsKernelOn μ D σ h k) (h₂ : IsKernelOn μ D σ h k') : k = k' := by
  have hc := closedInv s hσ
  obtain ⟨hn, -, hμ, hD⟩ := s
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.cnt c
  have := S.uhA μ hμ
  exact funext fun x => ker_unique hc hD (h₁ x).1 (h₂ x).1 fun φ hφ => ((h₁ x).2 φ hφ).trans ((h₂ x).2 φ hφ).symm
theorem cc_h {ν : Measure (ArchimedeanGL₃ K n)} (hμ : μ.IsHaarMeasure) (hν : ν.IsHaarMeasure) {υ α β : ArchimedeanGL₃ K n → ℂ} (hυ : SimpleTraceFormula.SmI υ) (hα : SimpleTraceFormula.SmI α) (hβ : SimpleTraceFormula.SmI β)
    {w : Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType w n) {A : GF K n → ℂ} (lA : IsLocallyConstantCompactSupport₂ A) (hA : ∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL w j).2) = conj (t.χ j) * A g) :
    DedekindConjecture.LatticeSpectralExpansion.IsContinuousCompactSupport₇ (tf (hI ν υ α β) A) := by
  obtain ⟨U, B, oU, cU, aB, hr, jB, lB, hB, cB⟩ := TwoVariableKernelExpansion.ex_B t lA hA
  obtain ⟨A', lA', e⟩ := TwoVariableKernelExpansion.fac hμ hν oU cU aB hr jB lA υ α β
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.uhA μ hμ
  have c1 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hυ lA'
  have c2 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hυ lB
  have c3 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hα lB
  have c4 := DedekindConjecture.LatticeSpectralExpansion.compactlySupported_tensorFunction hβ lB
  exact e ▸ (c1.cv c3).cv (TwoVariableKernelExpansion.cc_adj (c2.cv c4))
theorem integrable_mul_translate₂ (hμ : μ.IsHaarMeasure) {h φ : G K n → ℂ} (hh : DedekindConjecture.LatticeSpectralExpansion.IsContinuousCompactSupport₇ h) (hφ : Continuous φ) (x : G K n) :
    Integrable (fun g => h g * φ (x * g)) μ := by
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  exact (hh.1.mul (hφ.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hh.2.mul_right
theorem isKernelOn_add (s : IsHaarFundamentalDomainSetting c μ D) (hσ : Cen σ.1 0) {h h₁ h₂ : G K n → ℂ} {k₁ k₂ : G K n → G K n → ℂ}
    (i₁ : IsKernelOn μ D σ h₁ k₁) (i₂ : IsKernelOn μ D σ h₂ k₂) (c₁ : DedekindConjecture.LatticeSpectralExpansion.IsContinuousCompactSupport₇ h₁) (c₂ : DedekindConjecture.LatticeSpectralExpansion.IsContinuousCompactSupport₇ h₂) (e : ∀ g, h g = h₁ g + h₂ g) :
    IsKernelOn μ D σ h fun x y => k₁ x y + k₂ x y := by
  have hc := closedInv s hσ
  obtain ⟨hn, -, hμ, hD⟩ := s
  intro x
  refine ⟨σ.1.add_mem (i₁ x).1 (i₂ x).1 |> (by convert · using 1; ext y; simp), fun φ hφ => ?_⟩
  have mφ : MemLp φ 2 (μ.restrict D) := (hc.1 hφ).2.2.1
  have m₁ : MemLp (k₁ x) 2 (μ.restrict D) := ms (hc.1 (i₁ x).1).2.2.1
  have m₂ : MemLp (k₂ x) 2 (μ.restrict D) := ms (hc.1 (i₂ x).1).2.2.1
  have j₁ : Integrable (fun y => k₁ x y * φ y) (μ.restrict D) := m₁.integrable_mul mφ
  have j₂ : Integrable (fun y => k₂ x y * φ y) (μ.restrict D) := m₂.integrable_mul mφ
  simp only [add_mul]
  rw [integral_add j₁ j₂, (i₁ x).2 φ hφ, (i₂ x).2 φ hφ]
  simp only [RightConvolution₄, e, add_mul]
  rw [integral_add (integrable_mul_translate₂ hμ c₁ (hc.1 hφ).1 x) (integrable_mul_translate₂ hμ c₂ (hc.1 hφ).1 x)]
theorem isKernelOn_const_mul {h h' : G K n → ℂ} {k : G K n → G K n → ℂ} (a : ℂ) (i : IsKernelOn μ D σ h k) (e : ∀ g, h' g = a * h g) :
    IsKernelOn μ D σ h' fun x y => a * k x y := by
  intro x
  refine ⟨σ.1.smul_mem (conj a) (i x).1 |> (by convert · using 1; ext y; simp), fun φ hφ => ?_⟩
  simp only [mul_assoc]
  rw [integral_const_mul, (i x).2 φ hφ]
  simp only [RightConvolution₄, e, mul_assoc]
  rw [integral_const_mul]
theorem isKernelOn_translate (s : IsHaarFundamentalDomainSetting c μ D) (hσ : Cen σ.1 0) {h h' : G K n → ℂ} {k : G K n → G K n → ℂ} (T T' : G K n)
    (i : IsKernelOn μ D σ h k) (e : ∀ g, h' (T * g * T'⁻¹) = h g) : IsKernelOn μ D σ h' fun z y => k (z * T) (y * T') := by
  have hc := closedInv s hσ
  obtain ⟨hn, -, hμ, hD⟩ := s
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.cnt c
  have := S.uhA μ hμ
  intro z
  refine ⟨hc.2.1 T' _ (i (z * T)).1, fun φ hφ => ?_⟩
  have m : SymplecticTransfer.rt T'⁻¹ φ ∈ σ.1 := hc.2.1 _ _ hφ
  have r1 : RightConvolution₄ μ h' φ z = RightConvolution₄ μ h (SymplecticTransfer.rt T'⁻¹ φ) (z * T) := by
    simp only [RightConvolution₄, SymplecticTransfer.rt]
    rw [← integral_mul_left_eq_self _ T, ← integral_mul_right_eq_self _ T'⁻¹]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have e' := e g
    rw [mul_assoc] at e'
    simp only [e', mul_assoc]
  rw [r1, ← (i (z * T)).2 _ m]
  have inv : ∀ γ ∈ Gam K n c, ∀ g, k (z * T) (γ * g) = k (z * T) g := fun γ hγ g => by
    have := (hc.1 (i (z * T)).1).2.1 γ hγ g
    exact (starRingEnd ℂ).injective this
  have := integral_fundamentalDomain_mul_right₂ hD (f := fun y => k (z * T) y * SymplecticTransfer.rt T'⁻¹ φ y) (fun γ hγ g => by
    simp only [SymplecticTransfer.rt]
    rw [inv γ hγ, mul_assoc, (hc.1 hφ).2.1 γ hγ]) T'
  simp only [SymplecticTransfer.rt, mul_inv_cancel_right] at this ⊢
  exact this
theorem locallyConstantCompactSupport_translate₂ {v : Pl K} {φ : GLv (Fin n) v → ℂ} (h : IsLocallyConstantCompactSupport₂ φ) (x t : GLv (Fin n) v) : IsLocallyConstantCompactSupport₂ fun g => φ (x⁻¹ * g * t) := by
  have := (SimpleTraceFormula.soft K n).hasCompactOpenSubgroupBasis_local v
  let e : GLv (Fin n) v ≃ₜ GLv (Fin n) v := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight t)
  have h2 : (fun g => φ (x⁻¹ * g * t)) = φ ∘ e := rfl
  rw [h2]
  exact ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩
end KernelTestFunction
open KernelTestFunction in
theorem kernelLocalLinearity_of_expansion (h : KernelSpectralExpansionStatement) : KernelLocalLinearity := by
  intro K _ _ n hn c μ D ν υ α β A v w t σ s hν hυ hα hβ hwv hA hAt hσ0 hσU
  have hμ := s.2.2.1
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.uhA μ hμ
  have lAf : ∀ φ : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ φ → IsLocallyConstantCompactSupport₂ fun g => φ (cp v g) * A g := hA.2
  have eqv : ∀ φ : GLv (Fin n) v → ℂ, ∀ j ∈ t.J, ∀ g, φ (cp v (g * (finitePlaceEmbeddingGL w j).2)) * A (g * (finitePlaceEmbeddingGL w j).2) =
      conj (t.χ j) * (φ (cp v g) * A g) := fun φ j hj g => by
    rw [map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ hwv.symm, mul_one, hAt j hj, mul_left_comm]
  have key : ∀ φ : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ φ → ∃ k, HasSmoothVectorExpansion μ σ k ∧ IsKernelOn μ D σ (tf (hI ν υ α β) fun g => φ (cp v g) * A g) k := fun φ hφ => by
    obtain ⟨ι, π, f, f', e, hi, hk⟩ := h K n hn c μ D ν υ α β _ w t s hν hυ hα hβ (lAf φ hφ) (eqv φ)
    refine ⟨_, ⟨{i // π i = σ}, fun i => f i.1, fun i => f' i.1, ?_, fun i => ?_⟩, hk σ hσ0⟩
    · obtain ⟨cι, ⟨U, oU, hU⟩, hS, hH⟩ := e
      refine ⟨inferInstance, ⟨U, oU, fun i => hU i.1⟩, fun m => ?_, fun x y => ?_⟩
      · obtain ⟨a, b, h1, h2, h3⟩ := hS m
        exact ⟨fun i => a i.1, fun i => b i.1, fun i => h1 i.1, h2.subtype _, h3.subtype _⟩
      · exact ((hH x y).summable.subtype _).hasSum
    · have := hi i.1
      rw [i.2] at this
      exact ⟨this.2.2.1, this.2.2.2.1⟩
  choose! 𝒦 hG hK using key
  have cc : ∀ φ : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ φ → DedekindConjecture.LatticeSpectralExpansion.IsContinuousCompactSupport₇ (tf (hI ν υ α β) fun g => φ (cp v g) * A g) := fun φ hφ =>
    cc_h hμ hν hυ hα hβ t (lAf φ hφ) (eqv φ)
  have lin1 : ∀ φ₁ φ₂ : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ φ₁ → IsLocallyConstantCompactSupport₂ φ₂ → IsLocallyConstantCompactSupport₂ (φ₁ + φ₂) := fun φ₁ φ₂ a b => ⟨a.1.add b.1, a.2.add b.2⟩
  have lin2 : ∀ (a : ℂ) (φ : GLv (Fin n) v → ℂ), IsLocallyConstantCompactSupport₂ φ → IsLocallyConstantCompactSupport₂ (a • φ) := fun a φ b => ⟨(IsLocallyConstant.const a).mul b.1, b.2.mul_left⟩
  have add : ∀ φ₁ φ₂ : GLv (Fin n) v → ℂ, ∀ a : IsLocallyConstantCompactSupport₂ φ₁, ∀ b : IsLocallyConstantCompactSupport₂ φ₂, 𝒦 (φ₁ + φ₂) = fun x y => 𝒦 φ₁ x y + 𝒦 φ₂ x y := fun φ₁ φ₂ a b =>
    isKernelOn_unique s hσ0 (hK _ (lin1 _ _ a b)) (isKernelOn_add s hσ0 (hK _ a) (hK _ b) (cc _ a) (cc _ b) fun g => by
      simp only [tf, Pi.add_apply]; ring)
  have smul : ∀ (a : ℂ) (φ : GLv (Fin n) v → ℂ), IsLocallyConstantCompactSupport₂ φ → 𝒦 (a • φ) = fun x y => a * 𝒦 φ x y := fun a φ b =>
    isKernelOn_unique s hσ0 (hK _ (lin2 a _ b)) (isKernelOn_const_mul a (hK _ b) fun g => by
      simp only [tf, Pi.smul_apply, smul_eq_mul]; ring)
  have exk : ∀ φ : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ φ → ExK (𝒦 φ) := fun φ hφ => by
    obtain ⟨ι, f, f', e, -⟩ := hG φ hφ
    exact ⟨ι, f, f', e⟩
  refine ⟨𝒦, fun φ hφ => ⟨hG φ hφ, fun k hk => isKernelOn_unique s hσ0 hk (hK φ hφ), fun x t' z y => ?_⟩, fun b z y => ?_⟩
  · have e := isKernelOn_unique s hσ0 (hK _ (locallyConstantCompactSupport_translate₂ hφ x t')) (isKernelOn_translate s hσ0 (finitePlaceEmbeddingGL v x) (finitePlaceEmbeddingGL v t') (hK φ hφ) fun g => ?_)
    · exact congrFun (congrFun e z) y
    · have e1 : (finitePlaceEmbeddingGL v x * g * (finitePlaceEmbeddingGL v t')⁻¹).1 = g.1 := by
        have e0 : ∀ y : GLv (Fin n) v, (finitePlaceEmbeddingGL v y).1 = 1 := fun _ => rfl
        simp only [Prod.fst_mul, Prod.fst_inv, e0, one_mul, inv_one, mul_one]
      have e2 : (finitePlaceEmbeddingGL v x * g * (finitePlaceEmbeddingGL v t')⁻¹).2 = (finitePlaceEmbeddingGL v x).2 * g.2 * (finitePlaceEmbeddingGL v t').2⁻¹ := rfl
      have e3 : A ((finitePlaceEmbeddingGL v x).2 * g.2 * (finitePlaceEmbeddingGL v t').2⁻¹) = A g.2 := by
        have i : ((finitePlaceEmbeddingGL v t').2)⁻¹ = (finitePlaceEmbeddingGL v t'⁻¹).2 := by rw [map_inv]; rfl
        rw [i, (hA.1 _ _).1, (hA.1 _ _).2]
      simp only [tf]
      rw [e1, e2, e3, map_mul, map_mul, map_inv, AutomorphicRepresentationsGL.Loc.cp_jF_snd, AutomorphicRepresentationsGL.Loc.cp_jF_snd]
      simp [mul_assoc]
  · let L : Submodule ℂ (GLv (Fin n) v → ℂ) :=
      { carrier := {φ | IsLocallyConstantCompactSupport₂ φ}
        add_mem' := fun a b => lin1 _ _ a b
        zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
        smul_mem' := fun a φ b => lin2 a φ b }
    let f : L →ₗ[ℂ] ℂ :=
      { toFun := fun φ => WW b (𝒦 φ.1) z y
        map_add' := fun φ₁ φ₂ => by
          show WW b (𝒦 (φ₁.1 + φ₂.1)) z y = _
          rw [add _ _ φ₁.2 φ₂.2, doubleWhittakerCoefficient_add b (exk _ φ₁.2) (exk _ φ₂.2)]
        map_smul' := fun a φ => by
          show WW b (𝒦 (a • φ.1)) z y = _
          rw [smul a _ φ.2, doubleWhittakerCoefficient_const_mul]
          rfl }
    obtain ⟨B, hB⟩ := LinearMap.exists_extend f
    exact ⟨B, fun φ hφ => LinearMap.congr_fun hB ⟨φ, hφ⟩⟩
end CyclicBaseChange.E.S
