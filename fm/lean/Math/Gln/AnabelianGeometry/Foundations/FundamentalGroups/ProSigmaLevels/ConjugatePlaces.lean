import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.TraceOnFixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.FixedFieldTower

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace SigmaPlaceStabilizerConj

open ProSigmaTower B ValuationSubringFixedField

theorem memConj {G : Type} [Group G] (g x : G) (K : Subgroup G) :
    x ∈ MulAut.conj g • K ↔ g⁻¹ * x * g ∈ K := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]

variable {k L A : Type} [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] {Si : Set ℕ}
  {S0 : Set (HPlace k L)}

def sigmaPlaceMap (σ : sigmaGaloisGroup k L A Si S0) (W : sigmaTowerPlace k L A Si S0) : sigmaTowerPlace k L A Si S0 :=
  ⟨mv σ W.1, fun h => W.2.1 (by
      rw [← mv_inv σ W.1, h]; ext x
      exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩),
    fun c => by
      change σ.symm _ ∈ W.1
      rw [AlgEquiv.commutes]; exact W.2.2 c⟩

theorem mem_stab (W : sigmaTowerPlace k L A Si S0) (τ : sigmaGaloisGroup k L A Si S0) :
    τ ∈ sigmaPlaceStabilizer W ↔ ∀ a, τ a ∈ W.1 ↔ a ∈ W.1 := Iff.rfl

theorem stab_sigmaPlaceMap (σ τ : sigmaGaloisGroup k L A Si S0) (W : sigmaTowerPlace k L A Si S0) :
    τ ∈ sigmaPlaceStabilizer (sigmaPlaceMap σ W) ↔ σ⁻¹ * τ * σ ∈ sigmaPlaceStabilizer W := by
  rw [mem_stab, mem_stab]
  constructor
  · intro h b
    have := h (σ b)
    change σ.symm (τ (σ b)) ∈ W.1 ↔ σ.symm (σ b) ∈ W.1 at this
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h a
    have := h (σ.symm a)
    change σ.symm (τ (σ (σ.symm a))) ∈ W.1 ↔ σ.symm a ∈ W.1 at this
    rw [AlgEquiv.apply_symm_apply] at this
    exact this

theorem stab_of_mv (t : sigmaGaloisGroup k L A Si S0) (W : sigmaTowerPlace k L A Si S0) (h : mv t W.1 = W.1) : t ∈ sigmaPlaceStabilizer W := by
  intro a
  have := congrArg (fun V : ValuationSubring _ => t a ∈ V) h
  simp only [eq_iff_iff] at this
  rw [mem_mv, AlgEquiv.symm_apply_apply] at this
  exact this.symm

theorem mv_of_stab (t : sigmaGaloisGroup k L A Si S0) (W : sigmaTowerPlace k L A Si S0) (h : t ∈ sigmaPlaceStabilizer W) : mv t W.1 = W.1 := by
  ext a
  rw [mem_mv]
  have := h (t.symm a)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

variable {E : Type} [Group E] [TopologicalSpace E] {F : Subgroup E}

theorem stab_iff (al : sigmaGaloisGroup k L A Si S0 ≃ₜ* F) (W : sigmaTowerPlace k L A Si S0) (f : F) (Z : Subgroup F)
    (hW : (sigmaPlaceStabilizer W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • Z) (τ : sigmaGaloisGroup k L A Si S0) :
    τ ∈ sigmaPlaceStabilizer W ↔ f⁻¹ * al τ * f ∈ Z := by
  rw [← memConj, ← hW, Subgroup.mem_map_equiv]
  simp

theorem stab_conj (al : sigmaGaloisGroup k L A Si S0 ≃ₜ* F) (W : sigmaTowerPlace k L A Si S0) (f w : F) (Z : Subgroup F)
    (hW : (sigmaPlaceStabilizer W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • Z) :
    ((sigmaPlaceStabilizer (sigmaPlaceMap (al.symm (w * f⁻¹)) W)).map al.toMulEquiv.toMonoidHom).map F.subtype =
      MulAut.conj (w : E) • Z.map F.subtype := by
  have hal : ∀ τ, al ((al.symm (w * f⁻¹))⁻¹ * τ * al.symm (w * f⁻¹)) = (w * f⁻¹)⁻¹ * al τ * (w * f⁻¹) := by
    intro τ; simp only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
  ext e
  rw [memConj]
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    rw [stab_sigmaPlaceMap, stab_iff al W f Z hW, hal] at hτ
    refine ⟨w⁻¹ * al.toMulEquiv.toMonoidHom τ * w, by
      have : f⁻¹ * ((w * f⁻¹)⁻¹ * al τ * (w * f⁻¹)) * f = w⁻¹ * al τ * w := by group
      rw [this] at hτ; exact hτ, ?_⟩
    simp
  · rintro ⟨z, hz, hze⟩
    refine ⟨w * z * w⁻¹, ⟨al.symm (w * z * w⁻¹), ?_, by show al (al.symm (w * z * w⁻¹)) = _; exact al.apply_symm_apply _⟩, ?_⟩
    · rw [stab_sigmaPlaceMap, stab_iff al W f Z hW, hal, ContinuousMulEquiv.apply_symm_apply]
      have : f⁻¹ * ((w * f⁻¹)⁻¹ * (w * z * w⁻¹) * (w * f⁻¹)) * f = z := by group
      rw [this]; exact hz
    · simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv] at hze ⊢
      rw [hze]; group

end SigmaPlaceStabilizerConj
end G
end PadicSections
