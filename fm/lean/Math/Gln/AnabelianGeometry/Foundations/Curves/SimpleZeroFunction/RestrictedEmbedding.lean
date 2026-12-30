import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.Interpolation
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Ac)
namespace GaloisActionOnValues
variable {l : ℕ} [Fact l.Prime]

theorem mul_apply (σ σ' : Au l) (z : ℂ_[l]) : (σ * σ') z = σ (σ' z) := rfl

theorem fixesField_mul {k : FinitePadicSubfield l} {σ σ' : Au l} (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun z => by rw [mul_apply, h.1, h'.1], fun a ha => by rw [mul_apply, h'.2 a ha, h.2 a ha]⟩

theorem fixesField_one (k : FinitePadicSubfield l) : IsIsometryFixingField k (1 : Au l) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem fixesField_inv {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ := by
  refine ⟨fun z => ?_, fun a ha => ?_⟩
  · have h1 := h.1 (σ⁻¹ z)
    rw [← mul_apply, mul_inv_cancel] at h1
    exact h1.symm
  · have h2 : σ⁻¹ (σ a) = a := by rw [← mul_apply, inv_mul_cancel]; rfl
    rw [h.2 a ha] at h2; exact h2

theorem fixesField_mono {k k' : FinitePadicSubfield l} (hk : k.1 ≤ k'.1) {σ : Au l} (h : IsIsometryFixingField k' σ) : IsIsometryFixingField k σ :=
  ⟨h.1, fun a ha => h.2 a (hk ha)⟩

theorem sup_ex (k k' : FinitePadicSubfield l) : ∃ k'' : FinitePadicSubfield l, k.1 ≤ k''.1 ∧ k'.1 ≤ k''.1 := by
  have := k.2; have := k'.2
  exact ⟨⟨k.1 ⊔ k'.1, inferInstance⟩, le_sup_left, le_sup_right⟩

def rs (k' : FinitePadicSubfield l) (σ : Au l) : k'.1 →ₐ[ℚ_[l]] ℂ_[l] :=
  if h : ∀ q : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q then
    { (σ.toRingHom.comp k'.1.val.toRingHom) with commutes' := fun q => by simpa using h q }
  else k'.1.val

theorem fixesField_algebraMap_padic {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) (q : ℚ_[l]) :
    σ (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q :=
  h.2 _ (k.1.algebraMap_mem q)

theorem restrictEmbedding_apply {k : FinitePadicSubfield l} (k' : FinitePadicSubfield l) {σ : Au l} (h : IsIsometryFixingField k σ) (x : k'.1) : rs k' σ x = σ x := by
  unfold rs; rw [dif_pos (fixesField_algebraMap_padic h)]; rfl

theorem fixesField_inv_mul_of_restrictEmbedding_eq {k k' : FinitePadicSubfield l} {σ σ' : Au l} (hσ : IsIsometryFixingField k σ) (hσ' : IsIsometryFixingField k σ')
    (he : rs k' σ = rs k' σ') : IsIsometryFixingField k' (σ⁻¹ * σ') := by
  refine ⟨(fixesField_mul (fixesField_inv hσ) hσ').1, fun a ha => ?_⟩
  have h1 := congrArg (fun e => e ⟨a, ha⟩) he
  simp only [restrictEmbedding_apply k' hσ, restrictEmbedding_apply k' hσ'] at h1
  rw [mul_apply, ← h1, ← mul_apply, inv_mul_cancel]; rfl

theorem restrictEmbedding_mul_left_iff {k : FinitePadicSubfield l} (k' : FinitePadicSubfield l) {g σ σ' : Au l} (hg : IsIsometryFixingField k g) (hσ : IsIsometryFixingField k σ) (hσ' : IsIsometryFixingField k σ') :
    rs k' (g * σ) = rs k' (g * σ') ↔ rs k' σ = rs k' σ' := by
  constructor
  · intro h; ext x
    have h1 := congrArg (fun e => e x) h
    simp only [restrictEmbedding_apply k' (fixesField_mul hg hσ), restrictEmbedding_apply k' (fixesField_mul hg hσ'), mul_apply] at h1
    rw [restrictEmbedding_apply k' hσ, restrictEmbedding_apply k' hσ']; exact g.injective h1
  · intro h; ext x
    have h1 := congrArg (fun e => e x) h
    simp only [restrictEmbedding_apply k' hσ, restrictEmbedding_apply k' hσ'] at h1
    rw [restrictEmbedding_apply k' (fixesField_mul hg hσ), restrictEmbedding_apply k' (fixesField_mul hg hσ'), mul_apply, mul_apply, h1]

instance fin_emb (k' : FinitePadicSubfield l) : Finite (k'.1 →ₐ[ℚ_[l]] ℂ_[l]) := by
  have := k'.2; infer_instance


theorem fin_of {k : FinitePadicSubfield l} (k' : FinitePadicSubfield l) {X : Type} (P : Au l → X)
    (hP : ∀ σ σ', IsIsometryFixingField k σ → IsIsometryFixingField k σ' → IsIsometryFixingField k' (σ⁻¹ * σ') → P σ = P σ') :
    {x | ∃ σ, IsIsometryFixingField k σ ∧ P σ = x}.Finite := by
  refine (Set.finite_range fun e : k'.1 →ₐ[ℚ_[l]] ℂ_[l] =>
    if h : ∃ σ, IsIsometryFixingField k σ ∧ rs k' σ = e then P h.choose else P 1).subset ?_
  rintro x ⟨σ, hσ, rfl⟩
  refine ⟨rs k' σ, ?_⟩
  have h : ∃ σ', IsIsometryFixingField k σ' ∧ rs k' σ' = rs k' σ := ⟨σ, hσ, rfl⟩
  simp only [dif_pos h]
  exact hP _ _ h.choose_spec.1 hσ (fixesField_inv_mul_of_restrictEmbedding_eq h.choose_spec.1 hσ h.choose_spec.2)

theorem exists_sum_embedding_ne_zero (k' : FinitePadicSubfield l) (S : Finset (k'.1 →ₐ[ℚ_[l]] ℂ_[l])) (μ : (k'.1 →ₐ[ℚ_[l]] ℂ_[l]) → ℂ_[l])
    (hμ : ∀ e ∈ S, μ e ≠ 0) (hS : S.Nonempty) : ∃ x : k'.1, ∑ e ∈ S, μ e * e x ≠ 0 := by
  by_contra h
  push Not at h
  let φ : (k'.1 →ₐ[ℚ_[l]] ℂ_[l]) → (k'.1 →* ℂ_[l]) := fun e => (e : k'.1 →+* ℂ_[l]).toMonoidHom
  have hφ : Function.Injective φ := by
    intro e e' h'
    ext x
    exact DFunLike.congr_fun h' x
  have li := (linearIndependent_monoidHom k'.1 ℂ_[l]).comp φ hφ
  rw [linearIndependent_iff'] at li
  obtain ⟨e, he⟩ := hS
  refine hμ e he (li S μ ?_ e he)
  funext x
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact h x

section AC
variable {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem tau_one {j : Ω →+* ℂ_[l]} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac j k τ) (x : F) :
    (τ 1).σ x = x := by
  have h := hA.mul 1 1 (fixesField_one k) (fixesField_one k)
  rw [mul_one] at h
  have h2 : (τ 1).σ = 1 := by
    have h3 : (τ 1).σ * (τ 1).σ = (τ 1).σ * 1 := by rw [mul_one]; exact h.symm
    exact mul_left_cancel h3
  rw [h2]; rfl

theorem tau_mul {j : Ω →+* ℂ_[l]} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac j k τ) {σ σ' : Au l}
    (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') (x : F) : (τ (σ * σ')).σ x = (τ σ).σ ((τ σ').σ x) := by
  rw [hA.mul σ σ' h h']; rfl

theorem tau_inv {j : Ω →+* ℂ_[l]} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac j k τ) {σ : Au l}
    (h : IsIsometryFixingField k σ) (x : F) : (τ σ⁻¹).σ x = (τ σ).σ.symm x := by
  apply (τ σ).σ.injective
  rw [RingEquiv.apply_symm_apply, ← tau_mul hA h (fixesField_inv h), mul_inv_cancel, tau_one hA]

end AC

end GaloisActionOnValues
end PadicSections.G.LocalCurveModels
