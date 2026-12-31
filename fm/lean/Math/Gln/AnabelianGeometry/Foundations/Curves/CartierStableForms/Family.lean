import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.GaloisTransport

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem tensor_map_semilinear {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (c : TensorFunctionField C C →+ TensorFunctionField C C) (g : C.F → C.F) (τ : Ω → Ω) (ω : Ω)
    (hg : ∀ x : C.F, g (ω • x) = τ ω • g x) (hc : ∀ x x' : C.F, c (x ⊗ₜ[Ω] x') = g x ⊗ₜ[Ω] g x') :
    ∀ t : TensorFunctionField C C, c (ω • t) = τ ω • c t := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x x' => rw [TensorProduct.smul_tmul', hc, hc, hg, TensorProduct.smul_tmul']
  | add t t' h1 h2 => rw [smul_add, map_add, map_add, h1, h2, smul_add]

theorem tensor_map_mem_span_tmul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (c : TensorFunctionField C C →+ TensorFunctionField C C) (g : C.F → C.F) (τ : Ω → Ω)
    (hg : ∀ (ω : Ω) (x : C.F), g (ω • x) = τ ω • g x) (hc : ∀ x x' : C.F, c (x ⊗ₜ[Ω] x') = g x ⊗ₜ[Ω] g x')
    (A A' B B' : Submodule Ω C.F) (hA : ∀ x ∈ A, g x ∈ B) (hA' : ∀ x ∈ A', g x ∈ B') :
    ∀ t ∈ Submodule.span Ω {t | ∃ x ∈ A, ∃ x' ∈ A', t = x ⊗ₜ[Ω] x'},
      c t ∈ Submodule.span Ω {t | ∃ x ∈ B, ∃ x' ∈ B', t = x ⊗ₜ[Ω] x'} := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, x', hx', rfl⟩ := ht
    rw [hc]
    exact Submodule.subset_span ⟨_, hA x hx, _, hA' x' hx', rfl⟩
  | zero => simp
  | add t t' _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul ω t _ h => rw [tensor_map_semilinear c g τ ω (hg ω) hc]; exact Submodule.smul_mem _ _ h

theorem twoFormFamilyAlongNeg_of_galoisMovesForms (hCa0 : CartierOperatorStatement) (hgal : GaloisMovesForms) : TwoFormFamilyAlongNeg := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hπ a D ha hK
  have hca := hCa0 p K k Ω hp hU C hC.1 Δ
  refine ⟨le_refl _, fun y _ => rfl, ?_, ?_, ?_⟩
  · intro f f' E hf hf' hE₁ hE₂ t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, hx, x', hx', rfl⟩ := ht
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      refine Submodule.subset_span ⟨f * x, ?_, f' * x', ?_, rfl⟩
      · have := mul_mem_LSp_sub f _ _ hE₁ x hx
        show f * x ∈ B.LSp (Δ.K₀ + (D - E).1)
        rwa [Prod.fst_sub, ← add_sub_assoc]
      · have := mul_mem_LSp_sub f' _ _ hE₂ x' hx'
        show f' * x' ∈ B.LSp (Δ.K₀ + (D - E).2)
        rwa [Prod.snd_sub, ← add_sub_assoc]
    | zero => rw [mul_zero]; exact zero_mem _
    | add t t' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul ω t _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
  · intro σ hσk t ht
    unfold TensorGaloisAction
    split_ifs with hh
    · have hc := Classical.choose_spec hh
      have hg : ∀ (ω : Ω) (x : C.F), (C.lift σ).σ (ω • x) = σ ω • (C.lift σ).σ x := by
        intro ω x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, (hC.1.2.2.2.2.2.2.1 σ).1]
      exact tensor_map_mem_span_tmul _ _ _ hg hc _ _ _ _
        (fun x hx => hgal p K k Ω hp hU C hC Δ σ hσk D.1 x hx)
        (fun x hx => hgal p K k Ω hp hU C hC Δ σ hσk D.2 x hx) t ht
    · simp
  · intro t ht
    unfold C2
    split_ifs with hh
    · have hc := Classical.choose_spec hh
      have : IsAlgClosed Ω := hU.2.2.1
      have hroot : ∀ ω : Ω, ∃ r : Ω, r ^ p = ω := fun ω => IsAlgClosed.exists_pow_nat_eq ω hp.pos
      choose rt hrt using hroot
      have hg : ∀ (ω : Ω) (x : C.F), Δ.CartierOperator p (ω • x) = rt ω • Δ.CartierOperator p x := by
        intro ω x
        rw [Algebra.smul_def, Algebra.smul_def]
        conv_lhs => rw [← hrt ω, map_pow]
        rw [hca.2.1.2.1]
      exact tensor_map_mem_span_tmul _ _ rt hg hc _ _ _ _
        (fun x hx => hca.2.2.2.2.1 D.1 x hx) (fun x hx => hca.2.2.2.2.1 D.2 x hx) t ht
    · simp

end PadicSections.G.Mv
