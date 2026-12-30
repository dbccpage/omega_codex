import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.OrderOfImage
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Ac IsPrincipalDivisorOf)
namespace GaloisActionOnValues

section M
variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem stab_ex {j : Ω →+* ℂ_[l]} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac j k τ) (Q : HPlace Ω F) :
    ∃ k1 : FinitePadicSubfield l, k.1 ≤ k1.1 ∧ ∀ σ, IsIsometryFixingField k1 σ → HPlace.push (τ σ) Q = Q := by
  have := hA.ff.1
  obtain ⟨-, hu, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base Ω F hA.ff.2.1
  obtain ⟨f0, E0, hf0, hQ0, hV0⟩ := exists_function_single_pole hA.ff.2.1 Q
  obtain ⟨k0, hk0⟩ := hA.smooth₅ f0
  obtain ⟨k1, h1, h2⟩ := sup_ex k k0
  exact ⟨k1, h1, fun σ hσ => stab hu hf0 hQ0 hV0 _ (hk0 σ (fixesField_mono h2 hσ))⟩

theorem orb_fin {j : Ω →+* ℂ_[l]} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac j k τ) (Q : HPlace Ω F) :
    {x | ∃ σ, IsIsometryFixingField k σ ∧ HPlace.push (τ σ) Q = x}.Finite := by
  obtain ⟨k1, hkk1, hk1⟩ := stab_ex hA Q
  refine fin_of k1 (fun σ => HPlace.push (τ σ) Q) (fun σ σ' hσ hσ' h' => ?_)
  have hs : ∀ f, (τ σ').σ f = (τ σ).σ ((τ (σ⁻¹ * σ')).σ f) := fun f => by
    have h3 := tau_mul hA hσ (fixesField_mono hkk1 h') f
    rw [mul_inv_cancel_left] at h3; exact h3
  show HPlace.push (τ σ) Q = HPlace.push (τ σ') Q
  rw [push_comp hs, hk1 _ h']

def rep (k k' : FinitePadicSubfield l) (e : k'.1 →ₐ[ℚ_[l]] ℂ_[l]) : Au l :=
  if h : ∃ σ, IsIsometryFixingField k σ ∧ rs k' σ = e then h.choose else 1

theorem rep_spec {k k' : FinitePadicSubfield l} {e : k'.1 →ₐ[ℚ_[l]] ℂ_[l]} (h : ∃ σ, IsIsometryFixingField k σ ∧ rs k' σ = e) :
    IsIsometryFixingField k (rep k k' e) ∧ rs k' (rep k k' e) = e := by
  unfold rep; rw [dif_pos h]; exact h.choose_spec

def RestrictedEmbeddings (k k' : FinitePadicSubfield l) : Finset (k'.1 →ₐ[ℚ_[l]] ℂ_[l]) :=
  (Set.toFinite {e : k'.1 →ₐ[ℚ_[l]] ℂ_[l] | ∃ σ, IsIsometryFixingField k σ ∧ rs k' σ = e}).toFinset

theorem mem_restrictedEmbeddings {k k' : FinitePadicSubfield l} {e : k'.1 →ₐ[ℚ_[l]] ℂ_[l]} : e ∈ RestrictedEmbeddings k k' ↔ ∃ σ, IsIsometryFixingField k σ ∧ rs k' σ = e := by
  unfold RestrictedEmbeddings; rw [Set.Finite.mem_toFinset]; rfl

theorem wd {j : Ω →+* ℂ_[l]} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac j k τ) (hkk' : k.1 ≤ k'.1)
    {z : F} (hz : ∀ σ, IsIsometryFixingField k' σ → (τ σ).σ z = z) {σ : Au l} (hσ : IsIsometryFixingField k σ) :
    (τ σ).σ z = (τ (rep k k' (rs k' σ))).σ z := by
  obtain ⟨hρ, hρs⟩ := rep_spec (k := k) (k' := k') ⟨σ, hσ, rfl⟩
  have h1 := fixesField_inv_mul_of_restrictEmbedding_eq hρ hσ hρs
  have h3 := tau_mul hA hρ (fixesField_mono hkk' h1) z
  rw [mul_inv_cancel_left, hz _ h1] at h3
  exact h3

theorem inv_T {j : Ω →+* ℂ_[l]} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac j k τ) (hkk' : k.1 ≤ k'.1)
    {z : F} (hz : ∀ σ, IsIsometryFixingField k' σ → (τ σ).σ z = z) {g : Au l} (hg : IsIsometryFixingField k g) :
    (τ g).σ (∑ e ∈ RestrictedEmbeddings k k', (τ (rep k k' e)).σ z) = ∑ e ∈ RestrictedEmbeddings k k', (τ (rep k k' e)).σ z := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun e => rs k' (g * rep k k' e)) (fun e => rs k' (g⁻¹ * rep k k' e))
    ?_ ?_ ?_ ?_ ?_
  · intro e he; exact mem_restrictedEmbeddings.2 ⟨_, fixesField_mul hg (rep_spec (mem_restrictedEmbeddings.1 he)).1, rfl⟩
  · intro e he; exact mem_restrictedEmbeddings.2 ⟨_, fixesField_mul (fixesField_inv hg) (rep_spec (mem_restrictedEmbeddings.1 he)).1, rfl⟩
  · intro e he
    obtain ⟨h1, h2⟩ := rep_spec (mem_restrictedEmbeddings.1 he)
    have hm : ∃ σ, IsIsometryFixingField k σ ∧ rs k' σ = rs k' (g * rep k k' e) := ⟨_, fixesField_mul hg h1, rfl⟩
    obtain ⟨h3, h4⟩ := rep_spec hm
    show rs k' (g⁻¹ * rep k k' (rs k' (g * rep k k' e))) = e
    refine ((restrictEmbedding_mul_left_iff k' hg (fixesField_mul (fixesField_inv hg) h3) h1).1 ?_).trans h2
    rw [mul_inv_cancel_left, h4]
  · intro e he
    obtain ⟨h1, h2⟩ := rep_spec (mem_restrictedEmbeddings.1 he)
    have hm : ∃ σ, IsIsometryFixingField k σ ∧ rs k' σ = rs k' (g⁻¹ * rep k k' e) := ⟨_, fixesField_mul (fixesField_inv hg) h1, rfl⟩
    obtain ⟨h3, h4⟩ := rep_spec hm
    show rs k' (g * rep k k' (rs k' (g⁻¹ * rep k k' e))) = e
    refine ((restrictEmbedding_mul_left_iff k' (fixesField_inv hg) (fixesField_mul hg h3) h1).1 ?_).trans h2
    rw [inv_mul_cancel_left, h4]
  · intro e he
    show (τ g).σ ((τ (rep k k' e)).σ z) = (τ (rep k k' (rs k' (g * rep k k' e)))).σ z
    rw [← tau_mul hA hg (rep_spec (mem_restrictedEmbeddings.1 he)).1]
    exact wd hA hkk' hz (fixesField_mul hg (rep_spec (mem_restrictedEmbeddings.1 he)).1)

end M

end GaloisActionOnValues
end PadicSections.G.LocalCurveModels
