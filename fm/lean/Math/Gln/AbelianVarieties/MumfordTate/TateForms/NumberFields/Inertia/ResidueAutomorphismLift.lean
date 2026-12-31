import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PrimeOfEmbedding

open scoped Pointwise

namespace MumfordTateTateForms

noncomputable section

section galois

variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsGalois K E]

def galoisFixedIntegers (K E : Type) [Field K] [Field E] [Algebra K E] :
    Subalgebra ℤ (integralClosure ℤ E) where
  carrier := {b | ∀ g : Gal(E/K), g • b = b}
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  algebraMap_mem' r g := smul_algebraMap g r

instance smulCommClass_galoisFixedIntegers : SMulCommClass Gal(E/K) (galoisFixedIntegers K E) (integralClosure ℤ E) where
  smul_comm g a b := by
    show g • ((a : integralClosure ℤ E) * b) = (a : integralClosure ℤ E) * (g • b)
    rw [smul_mul', a.2 g]

instance lmC5_inv : Algebra.IsInvariant (galoisFixedIntegers K E) (integralClosure ℤ E) Gal(E/K) :=
  ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

theorem lmC5_contSMul :
    letI : TopologicalSpace (integralClosure ℤ E) := ⊥
    ContinuousSMul Gal(E/K) (integralClosure ℤ E) := by
  letI : TopologicalSpace (integralClosure ℤ E) := ⊥
  haveI : DiscreteTopology (integralClosure ℤ E) := ⟨rfl⟩
  refine ⟨continuous_prod_of_discrete_right.2 fun b => continuous_discrete_rng.2 fun c => ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨g • (MulAction.stabilizer Gal(E/K) (b : E) : Set Gal(E/K)), ?_,
    (stabilizer_isOpen_of_isIntegral (b : E)).leftCoset g, ?_⟩
  · intro x hx
    rw [mem_leftCoset_iff] at hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
    rw [← hg]
    have hx' : (g⁻¹ * x) • (b : E) = b := hx
    apply Subtype.ext
    rw [integralClosure.coe_smul, integralClosure.coe_smul]
    calc x • (b : E) = g • ((g⁻¹ * x) • (b : E)) := by rw [smul_smul, mul_inv_cancel_left]
      _ = g • (b : E) := by rw [hx']
  · rw [mem_leftCoset_iff, inv_mul_cancel]
    exact one_mem _

theorem lmC5_trans (P Q : Ideal (integralClosure ℤ E)) [P.IsPrime] [Q.IsPrime]
    (h : ∀ b : integralClosure ℤ E, (∀ g : Gal(E/K), g • b = b) → (b ∈ P ↔ b ∈ Q)) :
    ∃ g : Gal(E/K), ∀ b, b ∈ Q ↔ g⁻¹ • b ∈ P := by
  letI : TopologicalSpace (integralClosure ℤ E) := ⊥
  haveI : DiscreteTopology (integralClosure ℤ E) := ⟨rfl⟩
  haveI := lmC5_contSMul (K := K) (E := E)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := galoisFixedIntegers K E) (G := Gal(E/K)) P Q (by
      ext a
      exact h _ a.2)
  exact ⟨g, fun b => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

theorem lmC5_resid (Q : Ideal (integralClosure ℤ E)) [Q.IsPrime]
    (φ : integralClosure ℤ E ≃+* integralClosure ℤ E) (h1 : ∀ b, φ b ∈ Q ↔ b ∈ Q)
    (h2 : ∀ b : integralClosure ℤ E, (∀ g : Gal(E/K), g • b = b) → φ b - b ∈ Q) :
    ∃ g : Gal(E/K), (∀ b, g • b ∈ Q ↔ b ∈ Q) ∧ ∀ b, φ b - g • b ∈ Q := by
  letI : TopologicalSpace (integralClosure ℤ E) := ⊥
  haveI : DiscreteTopology (integralClosure ℤ E) := ⟨rfl⟩
  haveI := lmC5_contSMul (K := K) (E := E)
  haveI : Q.LiesOver (Q.under (galoisFixedIntegers K E)) := ⟨rfl⟩
  have hQ : Q = Q.map (φ : integralClosure ℤ E →+* integralClosure ℤ E) := by
    rw [Ideal.map_comap_of_equiv]
    ext b
    rw [Ideal.mem_comap]
    have := h1 (φ.symm b)
    simp only [RingEquiv.apply_symm_apply] at this
    simpa using this
  let ψ0 := Ideal.quotientEquiv Q Q φ hQ
  let ψ : (integralClosure ℤ E ⧸ Q) ≃ₐ[galoisFixedIntegers K E ⧸ Q.under (galoisFixedIntegers K E)]
      (integralClosure ℤ E ⧸ Q) := AlgEquiv.ofRingEquiv (f := ψ0) (fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    simp only [ψ0, Ideal.quotientEquiv_mk]
    exact Ideal.Quotient.eq.2 (h2 _ a.2))
  obtain ⟨⟨g, hg⟩, hgψ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Gal(E/K)) (Q.under (galoisFixedIntegers K E)) Q ψ
  refine ⟨g, fun b => ?_, fun b => ?_⟩
  · have := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := Q) (x := b)
    rwa [MulAction.mem_stabilizer_iff.1 hg] at this
  · have := congrArg (fun f => f (Ideal.Quotient.mk Q b)) hgψ
    simp only [Ideal.Quotient.stabilizerHom_apply] at this
    have h3 : ψ (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q (φ b) := by
      simp [ψ, ψ0, Ideal.quotientEquiv_mk]
    rw [h3] at this
    exact Ideal.Quotient.eq.1 this.symm

end galois

end

end MumfordTateTateForms
