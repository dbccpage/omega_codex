import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.SchwartzMajorant

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (continuous_detUnit₄ cmr m_pos)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (ch0)
variable {n : ℕ}

lemma Fk_add_left (a b : Mx n ℝ → ℂ) (s : ℂ) (y : GL (Fin n) ℝ) : GodementJacquetKernel (a + b) s y = GodementJacquetKernel a s y + GodementJacquetKernel b s y := by
  show (a y.val + b y.val) * _ = a y.val * _ + b y.val * _
  ring

lemma Fk_smul_left (c : ℂ) (a : Mx n ℝ → ℂ) (s : ℂ) (y : GL (Fin n) ℝ) : GodementJacquetKernel (c • a) s y = c * GodementJacquetKernel a s y := by
  show (c * a y.val) * _ = c * (a y.val * _)
  ring

lemma Fk_zero_left (s : ℂ) (y : GL (Fin n) ℝ) : GodementJacquetKernel (0 : Mx n ℝ → ℂ) s y = 0 := by
  show (0 : ℂ) * _ = 0
  exact zero_mul _

lemma continuous_godementJacquetKernel (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) {Ψ : Mx n ℝ → ℂ} (hΨ : Continuous Ψ) (s : ℂ) : Continuous (GodementJacquetKernel Ψ s) := by
  unfold GodementJacquetKernel
  have h1 : Continuous fun y : GL (Fin n) ℝ => (y.val : Mx n ℝ) := Units.continuous_val
  exact (hΨ.comp h1).mul ((((hch ℝ).2.2.2.1 (0, s)).1.comp continuous_detUnit₄).mul (cmr _))

lemma norm_Fk_eq (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (Ψ : Mx n ℝ → ℂ) (s : ℂ) (y : GL (Fin n) ℝ) :
    ‖GodementJacquetKernel Ψ s y‖ = ‖Ψ y.val‖ * md (dt y).val ^ (s.re + ((n : ℝ) - 1) / 2) := by
  unfold GodementJacquetKernel
  have hD := m_pos y
  rw [norm_mul, norm_mul, (((hch ℝ).2.2.2.1 (0, s)).2.2 (dt y) 1).2.2.2.2.1, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hD.le _), ← Real.rpow_add hD]

lemma Fk_lt_of_norm_det_eq_one (Ψ : Mx n ℝ → ℂ) (s : ℂ) (κ y : GL (Fin n) ℝ) (hκ : ‖κ.val.det‖ = 1) : GodementJacquetKernel (lt κ Ψ) s y = GodementJacquetKernel Ψ s (κ * y) := by
  unfold GodementJacquetKernel
  have h1 : (dt (κ * y)).val = κ.val.det * (dt y).val := by
    show (κ.val * y.val).det = κ.val.det * y.val.det
    exact Matrix.det_mul _ _
  have h2 : md (dt (κ * y)).val = md (dt y).val := by rw [h1]; simp [md, hκ]
  rw [ch0, ch0, h2]
  unfold mp
  rw [h2]
  rfl

lemma zetaIntegral_eq_groupIntegral_kernel {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (w : H → ℂ) (Ψ : Mx n ℝ → ℂ) (s : ℂ) (g : H) :
    LocalGodementJacquetZeta volume j Ψ w s g = GeneralLinearIntegral volume fun y => GodementJacquetKernel Ψ s y * w (g * j y) := by
  rw [← GeneralLinearForms.Proofs₂.GodementJacquetSchwartzFunctions.ZL_volume_eq_Zt]
  unfold GodementJacquetIntegralLeft GodementJacquetKernel
  congr 1; funext y; ring

def BCt {H : Type} [TopologicalSpace H] (ψ : H → ℂ) : Prop := Continuous ψ ∧ ∃ C : ℝ, ∀ g, ‖ψ g‖ ≤ C

lemma boundedContinuous_of_mem_span {H : Type} [TopologicalSpace H] (S : Set (H → ℂ)) (h : ∀ ψ ∈ S, BCt ψ) : ∀ ψ ∈ Submodule.span ℂ S, BCt ψ := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨continuous_const, 0, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, C1, b1⟩ := hx
    obtain ⟨c2, C2, b2⟩ := hy
    exact ⟨c1.add c2, C1 + C2, fun g => (norm_add_le _ _).trans (add_le_add (b1 g) (b2 g))⟩
  | smul a x _ hx =>
    obtain ⟨c1, C1, b1⟩ := hx
    exact ⟨c1.const_smul a, ‖a‖ * C1, fun g => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (b1 g) (norm_nonneg _)⟩

lemma IGc_Fk_of_mem_span (s : ℂ) (S : Set (Mx n ℝ → ℂ)) (h : ∀ a ∈ S, IGc volume (GodementJacquetKernel a s)) : ∀ a ∈ Submodule.span ℂ S, IGc volume (GodementJacquetKernel a s) := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero =>
    have : GodementJacquetKernel (0 : Mx n ℝ → ℂ) s = fun x => (0 : ℂ) * GodementJacquetKernel (0 : Mx n ℝ → ℂ) s x := by funext y; rw [Fk_zero_left]; simp
    unfold IGc
    have e : (fun x : Mx n ℝ => ex0 (GodementJacquetKernel (0 : Mx n ℝ → ℂ) s) x / md (of x).det ^ n) = fun _ => 0 := by
      funext x; unfold ex0; split_ifs <;> simp [Fk_zero_left]
    rw [e]; exact integrable_zero _ _ _
  | add x y _ _ hx hy =>
    have : GodementJacquetKernel (x + y) s = fun z => GodementJacquetKernel x s z + GodementJacquetKernel y s z := funext fun z => Fk_add_left x y s z
    rw [this]; exact IGc_volume_add hx hy
  | smul c x _ hx =>
    have : GodementJacquetKernel (c • x) s = fun z => c * GodementJacquetKernel x s z := funext fun z => Fk_smul_left c x s z
    rw [this]; exact IGc_volume_const_mul c hx

section bil
variable {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H] (j : GL (Fin n) ℝ →* H) (hj : Continuous j)
  (P : Submodule ℂ (Mx n ℝ → ℂ)) (Q : Submodule ℂ (H → ℂ)) (s : ℂ) (g : H)

include hj in
lemma IGc_Fk_mul_translate (hP : ∀ a ∈ P, IGc volume (GodementJacquetKernel a s)) (hQ : ∀ b ∈ Q, BCt b) (a : P) (b : Q) : IGc volume fun x => GodementJacquetKernel a.1 s x * b.1 (g * j x) := by
  obtain ⟨c, C, hb⟩ := hQ b.1 b.2
  exact groupIntegrable_mul_of_bounded₂ (hP a.1 a.2) (c.comp (continuous_const.mul hj)) C fun x => hb _

def KernelIntegralBilinearForm (hP : ∀ a ∈ P, IGc volume (GodementJacquetKernel a s)) (hQ : ∀ b ∈ Q, BCt b) : P →ₗ[ℂ] Q →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun a b => GeneralLinearIntegral volume fun x => GodementJacquetKernel a.1 s x * b.1 (g * j x))
    (fun a a' b => by
      simp only [Submodule.coe_add, Fk_add_left, add_mul]
      exact groupIntegral_add_real (IGc_Fk_mul_translate j hj P Q s g hP hQ a b) (IGc_Fk_mul_translate j hj P Q s g hP hQ a' b))
    (fun c a b => by
      simp only [Submodule.coe_smul, Fk_smul_left, mul_assoc, smul_eq_mul]
      exact groupIntegral_const_mul_real c _)
    (fun a b b' => by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact groupIntegral_add_real (IGc_Fk_mul_translate j hj P Q s g hP hQ a b) (IGc_Fk_mul_translate j hj P Q s g hP hQ a b'))
    (fun c a b => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      exact groupIntegral_const_mul_real c _)

def Tm {O : Type} (p : O → P) (q : O → Q) : (P →ₗ[ℂ] Q →ₗ[ℂ] ℂ) →ₗ[ℂ] (O → ℂ) where
  toFun β := fun o => β (p o) (q o)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end bil

end GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability
