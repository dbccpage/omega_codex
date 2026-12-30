import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.BoundedContinuous
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

lemma IGc_volume_zero : IGc volume (fun _ : GL (Fin n) ℝ => (0 : ℂ)) := by
  unfold IGc
  have e : (fun x : Mx n ℝ => ex0 (fun _ : GL (Fin n) ℝ => (0 : ℂ)) x / md (of x).det ^ n) = fun _ => 0 := by
    funext x; unfold ex0; split_ifs <;> simp
  rw [e]; exact integrable_zero _ _ _

def Rep (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (φ v : G k n → ℂ) : Prop := ∃ F, Continuous F ∧ IGc volume F ∧ v = cJ volume A τ F φ

lemma rep_span (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (φ : G k n → ℂ) (hφ : BCt φ) (S : Set (G k n → ℂ)) (h : ∀ v ∈ S, Rep A τ φ v) :
    ∀ v ∈ Submodule.span ℂ S, Rep A τ φ v := by
  obtain ⟨c, C, hb⟩ := hφ
  have hi : ∀ F, IGc volume F → ∀ g, IGc volume fun x => F x * φ (g * jA A τ x) := fun F hF g =>
    groupIntegrable_mul_of_bounded₂ hF (c.comp (continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A τ))) C fun x => hb _
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨fun _ => 0, continuous_const, IGc_volume_zero, funext fun g => by
      show (0 : ℂ) = GeneralLinearIntegral volume fun x => (0 : ℂ) * φ (g * jA A τ x)
      rw [groupIntegral_const_mul_real, zero_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, F1, F2, rfl⟩ := hx
    obtain ⟨F', F1', F2', rfl⟩ := hy
    refine ⟨fun x => F x + F' x, F1.add F1', IGc_volume_add F2 F2', funext fun g => ?_⟩
    show GeneralLinearIntegral volume _ + GeneralLinearIntegral volume _ = GeneralLinearIntegral volume fun x => (F x + F' x) * φ (g * jA A τ x)
    rw [← groupIntegral_add_real (hi F F2 g) (hi F' F2' g)]
    congr 1; funext x; ring
  | smul a x _ hx =>
    obtain ⟨F, F1, F2, rfl⟩ := hx
    refine ⟨fun x => a * F x, continuous_const.mul F1, IGc_volume_const_mul a F2, funext fun g => ?_⟩
    show a * GeneralLinearIntegral volume _ = GeneralLinearIntegral volume fun x => (a * F x) * φ (g * jA A τ x)
    rw [← groupIntegral_const_mul_real]
    congr 1; funext x; ring

def HasCompactTypeIn (𝒯 : Submodule ℂ (GL (Fin n) (EE k) → ℂ)) (v : G k n → ℂ) : Prop :=
  ∀ g : G k n, ∃ θ ∈ 𝒯, ∀ o : GL (Fin n) (EE k), transposeInverse₃ o = o → v (g * jE o) = θ o

lemma hasCompactTypeIn_of_mem_span (𝒯 : Submodule ℂ (GL (Fin n) (EE k) → ℂ)) (S : Set (G k n → ℂ)) (h : ∀ v ∈ S, HasCompactTypeIn 𝒯 v) :
    ∀ v ∈ Submodule.span ℂ S, HasCompactTypeIn 𝒯 v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact fun g => ⟨0, 𝒯.zero_mem, fun o _ => rfl⟩
  | add x y _ _ hx hy =>
    intro g
    obtain ⟨θ, t1, t2⟩ := hx g
    obtain ⟨θ', t1', t2'⟩ := hy g
    exact ⟨θ + θ', 𝒯.add_mem t1 t1', fun o ho => by rw [Pi.add_apply, Pi.add_apply, t2 o ho, t2' o ho]⟩
  | smul a x _ hx =>
    intro g
    obtain ⟨θ, t1, t2⟩ := hx g
    exact ⟨a • θ, 𝒯.smul_mem a t1, fun o ho => by rw [Pi.smul_apply, Pi.smul_apply, t2 o ho]⟩

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_gi → CuspFormAdmissibility → IntegrableKernelPreservesClass → GodementJacquet.St_lcR → ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → ZetaIntegralSpanFiniteDimensional := by
  intro hch _ hadm hcl hlc higi k _ _ _ _ A f hP τ Ψ hΨ
  obtain ⟨hOO, L⟩ := hlc
  obtain ⟨Ψ', hΨ'⟩ := GeneralLinearForms.Proofs₂.GodementJacquetSchwartzFunctions.exists_schwartzMap_eq hΨ
  obtain ⟨hΨc, -, -, -, hfinP⟩ := L.dec f.n Ψ hΨ
  obtain ⟨M, hMd, hLev⟩ := hP.2.1
  have hfinQ := hP.2.2
  have hcl0 : InCuspidalClass f f.φ := ⟨f.cusp, hP.1.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩, hP.2.1⟩
  set P := Submodule.span ℂ {Ψ' | ∃ κ ∈ OO f.n, Ψ' = lt κ Ψ} with hPd
  set Q := Submodule.span ℂ {ψ : G k f.n → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => f.φ (g * jE o)} with hQd
  have hφ : BCt f.φ := ⟨f.cusp.cont, f.cusp.bdd⟩
  have hdet : ∀ κ ∈ OO f.n, ‖κ.val.det‖ = 1 := fun κ hκ => ((L.cpt f.n).2 κ hκ).2.1
  have hI : ∀ s : ℂ, ((f.n : ℝ) + 1) / 2 < s.re → IGc volume (GodementJacquetKernel Ψ s) := fun s hs =>
    integrableGL_of_le_schwartz_mul_det_pow Ψ' _ (continuous_godementJacquetKernel hch hΨc s) (s.re + ((f.n : ℝ) - 1) / 2) (by linarith) (fun x => by rw [norm_Fk_eq hch]; exact le_of_eq (by have := hΨ' x.val; rw [this]))
  have hIP : ∀ s : ℂ, ((f.n : ℝ) + 1) / 2 < s.re → ∀ a ∈ P, IGc volume (GodementJacquetKernel a s) := fun s hs => IGc_Fk_of_mem_span s _ (by
    rintro _ ⟨κ, hκ, rfl⟩
    have : GodementJacquetKernel (lt κ Ψ) s = fun y => GodementJacquetKernel Ψ s (κ * y) := funext fun y => Fk_lt_of_norm_det_eq_one Ψ s κ y (hdet κ hκ)
    rw [this]
    exact ((higi ℝ volume inferInstance f.n (GodementJacquetKernel Ψ s) κ).2.2.1).2 (hI s hs))
  have hQ : ∀ b ∈ Q, BCt b := boundedContinuous_of_mem_span _ (by
    rintro _ ⟨o, -, rfl⟩
    obtain ⟨C, hC⟩ := f.cusp.bdd
    exact ⟨f.cusp.cont.comp (continuous_id.mul continuous_const), C, fun g => hC _⟩)
  have hκm : ∀ o : GL (Fin f.n) (EE k), transposeInverse₃ o = o → (A.gI τ o)⁻¹ ∈ OO f.n := fun o h =>
    (OO f.n).inv_mem ((hOO f.n _).2 (transposeInv_placeComponent_of_fixed A τ h))
  set p : GL (Fin f.n) (EE k) → P := fun o => if h : transposeInverse₃ o = o then
    ⟨lt (A.gI τ o)⁻¹ Ψ, Submodule.subset_span ⟨_, hκm o h, rfl⟩⟩ else 0 with hp
  set q : GL (Fin f.n) (EE k) → Q := fun o => if h : transposeInverse₃ o = o then
    ⟨fun g => f.φ (g * jE (rest A τ o)), Submodule.subset_span ⟨_, transposeInv_rest_eq_self A τ h, rfl⟩⟩ else 0 with hq
  have i1 : FiniteDimensional ℂ P := hfinP
  have i2 : FiniteDimensional ℂ Q := hfinQ
  have hT : FiniteDimensional ℂ (LinearMap.range (Tm P Q p q)) := inferInstance
  have hj := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := f.n) A τ
  refine ⟨((f.n : ℝ) + 1) / 2, hadm k f M _ hT _ fun v hv => ?_⟩
  have rep : Rep A τ f.φ v := rep_span A τ f.φ hφ _ (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨GodementJacquetKernel Ψ s, continuous_godementJacquetKernel hch hΨc s, hI s hs, funext fun g => zetaIntegral_eq_groupIntegral_kernel _ _ _ _ _⟩) v hv
  have kt : HasCompactTypeIn (LinearMap.range (Tm P Q p q)) v := hasCompactTypeIn_of_mem_span _ _ (by
    rintro _ ⟨s, hs, rfl⟩ g
    refine ⟨_, ⟨KernelIntegralBilinearForm (jA A τ) hj P Q s g (hIP s hs) hQ, rfl⟩, fun o ho => ?_⟩
    set κ := A.gI τ o with hκ
    have e1 : Tm P Q p q (KernelIntegralBilinearForm (jA A τ) hj P Q s g (hIP s hs) hQ) o =
        GeneralLinearIntegral volume fun x => GodementJacquetKernel (lt κ⁻¹ Ψ) s x * f.φ (g * jA A τ x * jE (rest A τ o)) := by
      show KernelIntegralBilinearForm (jA A τ) hj P Q s g (hIP s hs) hQ (p o) (q o) = _
      simp only [hp, hq, dif_pos ho]
      rfl
    rw [e1, zetaIntegral_eq_groupIntegral_kernel, ← (higi ℝ volume inferInstance f.n (fun x => GodementJacquetKernel (lt κ⁻¹ Ψ) s x * f.φ (g * jA A τ x * jE (rest A τ o))) κ).1]
    congr 1; funext y
    rw [Fk_lt_of_norm_det_eq_one Ψ s κ⁻¹ _ (hdet _ (hκm o ho)), inv_mul_cancel_left, mul_assoc g, split, mul_assoc]) v hv
  obtain ⟨F, F1, F2, rfl⟩ := rep
  have := hcl k ℝ volume (k →+* ℂ) A f τ F inferInstance F1 F2 f.φ hcl0
  exact ⟨this.1, this.2 M hLev, kt⟩

end GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability
