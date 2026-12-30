import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Part02
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV5
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {A : Type} [AddCommGroup A]
def divisorReadingHom₂ (ψ : HPlace Ω L → A) : HDiv Ω L →+ A := Finsupp.liftAddHom fun Q => (smulAddHom ℤ A).flip (ψ Q)
theorem divisorEval_eq (ψ : HPlace Ω L → A) (D : HDiv Ω L) : divisorEval ψ D = divisorReadingHom₂ ψ D := by
  unfold divisorEval divisorReadingHom₂
  rw [Finsupp.liftAddHom_apply]
  rfl
theorem divisorEval_add (ψ : HPlace Ω L → A) (D₁ D₂ : HDiv Ω L) :
    divisorEval ψ (D₁ + D₂) = divisorEval ψ D₁ + divisorEval ψ D₂ := by
  simp only [divisorEval_eq, map_add]
theorem divisorEval_sub (ψ : HPlace Ω L → A) (D₁ D₂ : HDiv Ω L) :
    divisorEval ψ (D₁ - D₂) = divisorEval ψ D₁ - divisorEval ψ D₂ := by
  simp only [divisorEval_eq, map_sub]
theorem divisorEval_zsmul (ψ : HPlace Ω L → A) (m : ℤ) (D : HDiv Ω L) : divisorEval ψ (m • D) = m • divisorEval ψ D := by
  simp only [divisorEval_eq, map_zsmul]
theorem divisorEval_single (ψ : HPlace Ω L → A) (Q : HPlace Ω L) (m : ℤ) :
    divisorEval ψ (Finsupp.single Q m) = m • ψ Q := by
  unfold divisorEval; rw [Finsupp.sum_single_index (by simp)]
theorem divisorEval_sum {ι : Type} (ψ : HPlace Ω L → A) (s : Finset ι) (D : ι → HDiv Ω L) :
    divisorEval ψ (∑ i ∈ s, D i) = ∑ i ∈ s, divisorEval ψ (D i) := by
  simp only [divisorEval_eq, map_sum]
theorem divisorEval_mod (H : AddSubgroup A) (ψ₁ ψ₂ : HPlace Ω L → A) (D : HDiv Ω L)
    (h : ∀ Q ∈ D.support, ψ₁ Q - ψ₂ Q ∈ H) : divisorEval ψ₁ D - divisorEval ψ₂ D ∈ H := by
  unfold divisorEval Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  exact AddSubgroup.sum_mem _ fun Q hQ => by rw [← smul_sub]; exact AddSubgroup.zsmul_mem _ (h Q hQ) _
theorem divisorEval_congr (ψ₁ ψ₂ : HPlace Ω L → A) (D : HDiv Ω L) (h : ∀ Q ∈ D.support, ψ₁ Q = ψ₂ Q) :
    divisorEval ψ₁ D = divisorEval ψ₂ D := by
  unfold divisorEval; exact Finsupp.sum_congr fun Q hQ => by rw [h Q hQ]
end PXsV5
section DivisorReadingHom
variable {Ω F E : Type} [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E] {A : Type} [AddCommGroup A]
theorem divisorEval_pushforward (q : F →ₐ[Ω] E) {D' : HDiv Ω E} {D'' : HDiv Ω F} (hP : ZarhinThetaJacobians.IsDivisorPushforward q D' D'')
    (g : HPlace Ω E → HPlace Ω F) (hg : ∀ W ∈ D'.support, (g W).1 = W.1.comap q.toRingHom) (ψ : HPlace Ω F → A) :
    divisorEval ψ D'' = divisorEval (fun W => ψ (g W)) D' := by
  have hc : ∀ V : HPlace Ω F, D'' V = ∑ W ∈ D'.support, if g W = V then D' W else 0 := by
    intro V
    rw [hP V, Finsupp.sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    have : (W.1.comap q.toRingHom = V.1) ↔ g W = V := by
      rw [← hg W hW]; exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
    simp only [this]
  have hsub : D''.support ⊆ D'.support.image g := by
    intro V hV
    rw [Finsupp.mem_support_iff, hc V] at hV
    obtain ⟨W, hW, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hV
    refine Finset.mem_image.mpr ⟨W, hW, ?_⟩
    by_contra h; exact hne (if_neg h)
  unfold divisorEval
  rw [Finsupp.sum_of_support_subset D'' hsub (fun Q n => n • ψ Q) (fun _ _ => zero_smul _ _)]
  simp only [hc, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm, Finsupp.sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_image_of_mem g hW)]
end DivisorReadingHom
end PadicSections.G.LocalCurveModels
