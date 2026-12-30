import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.SemilinearImage
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Part01

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem lift_algEquiv_smul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hC : C.IsCurveModel)
    (σ : Ω ≃ₐ[K] Ω) (a : Ω) (x : C.F) : (C.lift σ).σ (a • x) = σ.toEquiv a • (C.lift σ).σ x := by
  rw [Algebra.smul_def, map_mul, (hC.2.2.2.2.2.2.1 σ).1 a, ← Algebra.smul_def]
  rfl

theorem functionSpace_galois_smul_eq_image (hAc : PlaceDivisorThirdStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (X : C.Dv) :
    (C.RiemannRochProductSpace (C.gs σ X) : Set C.F) = (C.lift σ).σ '' (C.RiemannRochProductSpace X : Set C.F) := by
  obtain ⟨-, -, hAσ⟩ := hAc p K k Ω hp hU C hC
  obtain ⟨hL, -, hfix⟩ := hAσ σ
  set τ := (C.lift σ).σ with hτdef
  have hτ : ∀ (a : Ω) (x : C.F), τ (a • x) = σ.toEquiv a • τ x := lift_algEquiv_smul C hC σ
  have hLS : ∀ D : C.Dv, B.LSp (C.gs σ D) = Submodule.span Ω (τ '' (B.LSp D : Set C.F)) := by
    intro D
    apply SetLike.ext'
    rw [SpanImage.img_sub σ.toEquiv τ hτ]
    ext y
    constructor
    · intro hy
      refine ⟨τ.symm y, ((hL D).2.2 (τ.symm y)).2 (by simpa using hy), τ.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((hL D).2.2 x).1 hx
  have hinf : C.gp σ C.inf = C.inf :=
    hfix ⊥ C.inf hC.2.2.2.2.2.2.2.1 (fun c hc => by
      obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 hc
      exact σ.commutes c')
  have hgsN : ∀ N : ℤ, C.gs σ (C.nInf N) = C.nInf N := by
    intro N
    show B.HDiv.push (C.lift σ) (N • Finsupp.single C.inf 1) = N • Finsupp.single C.inf 1
    rw [map_zsmul]
    congr 1
    show Finsupp.mapDomain (B.HPlace.push (C.lift σ)) (Finsupp.single C.inf 1) = _
    rw [Finsupp.mapDomain_single]
    exact congrArg (fun V => Finsupp.single V (1 : ℤ)) hinf
  have hadd : ∀ D₁ D₂ : C.Dv, C.gs σ (D₁ + D₂) = C.gs σ D₁ + C.gs σ D₂ :=
    fun D₁ D₂ => map_add (B.HDiv.push (C.lift σ)) D₁ D₂
  have hsub : ∀ D₁ D₂ : C.Dv, C.gs σ (D₁ - D₂) = C.gs σ D₁ - C.gs σ D₂ :=
    fun D₁ D₂ => map_sub (B.HDiv.push (C.lift σ)) D₁ D₂
  have hrX : C.rX (C.gs σ X) = C.rX X := by
    unfold Cv.rX
    congr 1
    ext r
    simp only [Set.mem_setOf_eq]
    rw [show C.gs σ X + C.nInf r = C.gs σ (X + C.nInf r) by rw [hadd, hgsN], (hL _).2.1]
  unfold Cv.RiemannRochProductSpace
  rw [hrX]
  have e1 : C.gs σ X + C.nInf (C.rX X) = C.gs σ (X + C.nInf (C.rX X)) := by rw [hadd, hgsN]
  have e2 : C.nInf (3 * (C.g : ℤ) - C.rX X) - C.gs σ X =
      C.gs σ (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) := by rw [hsub, hgsN]
  rw [e1, e2, hLS, hLS, ← SpanImage.img_mul σ.toEquiv τ hτ, SpanImage.img_sub σ.toEquiv τ hτ]

namespace DivisorFromRiemannRochSpace

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

theorem sub_le {A A' : B.HDiv Ω F} {V : B.HPlace Ω F} (hlt : A' V < A V) (heq : B.LSp A = B.LSp A') :
    B.LSp A ≤ B.LSp (A - Finsupp.single V 1) := by
  intro f hf
  have hf' : f ∈ B.LSp A' := heq ▸ hf
  rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅] at hf hf' ⊢
  intro W t ht
  by_cases hWV : W = V
  · subst hWV
    refine (hf' W t ht).trans ((RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht).2 ?_)
    simp only [Finsupp.sub_apply, Finsupp.single_eq_same]
    omega
  · have : (A - Finsupp.single V (1 : ℤ) : B.HDiv Ω F) W = A W := by
      simp [Finsupp.sub_apply, Finsupp.single_apply, Ne.symm hWV]
    rw [this]
    exact hf W t ht

theorem det (hF : B.IsFunField Ω F) {g : ℕ} (hg : B.IsGenus Ω F g) {A A' : B.HDiv Ω F}
    (hA : 2 * (g : ℤ) ≤ A.deg) (hA' : 2 * (g : ℤ) ≤ A'.deg) (h : B.LSp A = B.LSp A') : A = A' := by
  by_contra hne
  obtain ⟨V, hV⟩ := DFunLike.ne_iff.1 hne
  rcases lt_or_gt_of_ne hV with hlt | hlt
  · exact DivisorClassFieldPart01.bpf hF hg hA' V (sub_le hlt h.symm)
  · exact DivisorClassFieldPart01.bpf hF hg hA V (sub_le hlt h)

end DivisorFromRiemannRochSpace

end PadicSections.G.ThetaVarieties
