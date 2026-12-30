import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B
open Pointwise

section D6a

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def placeTranslate (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap (g.symm : twT k L A l S →+* twT k L A l S), by
    intro h
    apply W.2.1
    rw [eq_top_iff]
    intro a _
    have : g a ∈ W.1.comap (g.symm : twT k L A l S →+* twT k L A l S) := by rw [h]; trivial
    rw [ValuationSubring.mem_comap] at this
    simpa using this, by
    intro c
    rw [ValuationSubring.mem_comap]
    show g.symm _ ∈ W.1
    rw [AlgEquiv.commutes]
    exact W.2.2 c⟩

theorem placeTranslate_mem (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    ∀ a, a ∈ (placeTranslate g W).1 ↔ g.symm a ∈ W.1 := fun _ => Iff.rfl

end D6a

section D6b

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def normalConjMulEquiv (F : Subgroup E) (hN : F.Normal) (h : E) : F ≃* F where
  toFun x := ⟨h * x * h⁻¹, hN.conj_mem _ x.2 h⟩
  invFun x := ⟨h⁻¹ * x * h, by simpa using hN.conj_mem _ x.2 h⁻¹⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]

def normalConjContinuousMulEquiv (F : Subgroup E) (hN : F.Normal) (h : E) : F ≃ₜ* F :=
  { normalConjMulEquiv F hN h with
    continuous_toFun :=
      Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
    continuous_invFun :=
      Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _ }

theorem normalConjContinuousMulEquiv_apply (F : Subgroup E) (hN : F.Normal) (h : E) (x : F) :
    ((normalConjContinuousMulEquiv F hN h x : F) : E) = h * x * h⁻¹ := rfl

theorem normalConjContinuousMulEquiv_cls (F : Subgroup E) (hN : F.Normal) (f w : E) (hf : f ∈ F) (C : Subgroup F)
    (hw : ∃ f' : F, (fun z : F => w * (z : E) * w⁻¹) '' (C : Set F) =
      (fun z : F => (f' : E) * z * (f' : E)⁻¹) '' (C : Set F)) (y : F) :
    ∃ y₂ : F, (MulAut.conj y • C).map (normalConjContinuousMulEquiv F hN (f * w)).toMulEquiv.toMonoidHom =
      MulAut.conj y₂ • C := by
  obtain ⟨f', hf'⟩ := hw
  have hwy : w * (y : E) * w⁻¹ ∈ F := hN.conj_mem _ y.2 w
  refine ⟨⟨f, hf⟩ * ⟨_, hwy⟩ * f', ?_⟩
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, hz, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_smul_pointwise_iff_exists] at hz
    obtain ⟨c₀, hc₀, rfl⟩ := hz
    have hm : w * ((c₀ : F) : E) * w⁻¹ ∈ (fun z : F => (f' : E) * z * (f' : E)⁻¹) '' (C : Set F) := by
      rw [← hf']; exact ⟨c₀, hc₀, rfl⟩
    obtain ⟨c₁, hc₁, he⟩ := hm
    refine ⟨c₁, hc₁, ?_⟩
    apply Subtype.ext
    show ((f : E) * (w * y * w⁻¹) * f') * c₁ * ((f : E) * (w * y * w⁻¹) * f')⁻¹ =
      (f * w) * ((y : E) * c₀ * (y : E)⁻¹) * (f * w)⁻¹
    have he' : (f' : E) * c₁ * (f' : E)⁻¹ = w * c₀ * w⁻¹ := he
    calc ((f : E) * (w * y * w⁻¹) * f') * c₁ * ((f : E) * (w * y * w⁻¹) * f')⁻¹
        = (f : E) * (w * y * w⁻¹) * ((f' : E) * c₁ * (f' : E)⁻¹) * (w * y * w⁻¹)⁻¹ * (f : E)⁻¹ := by group
      _ = (f : E) * (w * y * w⁻¹) * (w * c₀ * w⁻¹) * (w * y * w⁻¹)⁻¹ * (f : E)⁻¹ := by rw [he']
      _ = _ := by group
  · rintro ⟨c₁, hc₁, rfl⟩
    have hm : (f' : E) * ((c₁ : F) : E) * (f' : E)⁻¹ ∈
        (fun z : F => w * (z : E) * w⁻¹) '' (C : Set F) := by
      rw [hf']; exact ⟨c₁, hc₁, rfl⟩
    obtain ⟨c₀, hc₀, he⟩ := hm
    refine ⟨MulAut.conj y c₀, ⟨c₀, hc₀, rfl⟩, ?_⟩
    apply Subtype.ext
    show (f * w) * ((y : E) * c₀ * (y : E)⁻¹) * (f * w)⁻¹ =
      ((f : E) * (w * y * w⁻¹) * f') * c₁ * ((f : E) * (w * y * w⁻¹) * f')⁻¹
    have he' : w * (c₀ : E) * w⁻¹ = (f' : E) * c₁ * (f' : E)⁻¹ := he
    calc (f * w) * ((y : E) * (c₀ : E) * (y : E)⁻¹) * (f * w)⁻¹
        = (f : E) * (w * y * w⁻¹) * (w * c₀ * w⁻¹) * (w * y * w⁻¹)⁻¹ * (f : E)⁻¹ := by group
      _ = (f : E) * (w * y * w⁻¹) * ((f' : E) * c₁ * (f' : E)⁻¹) * (w * y * w⁻¹)⁻¹ * (f : E)⁻¹ := by
          rw [he']
      _ = _ := by group

end D6b

end HR
end G
end PadicSections
