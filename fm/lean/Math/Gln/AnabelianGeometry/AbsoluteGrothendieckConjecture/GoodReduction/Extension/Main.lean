import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences TensorProduct

theorem ext_mu {k₀ k F₀ F : Type} [Field k₀] [Field k] [Field F₀] [Field F] [Algebra k₀ k] [Algebra k₀ F₀]
    (a : k →+* F) (j : F₀ →+* F) (h : ∀ c : k₀, j (algebraMap k₀ F₀ c) = a (algebraMap k₀ k c))
    (hli : ∀ (n : ℕ) (e : Fin n → F₀), LinearIndependent k₀ e → ∀ c : Fin n → k,
      ∑ i : Fin n, a (c i) * j (e i) = 0 → ∀ i : Fin n, c i = 0) :
    ∃ μ : k ⊗[k₀] F₀ →+* F, Function.Injective μ ∧ ∀ (c : k) (f : F₀), μ (c ⊗ₜ f) = a c * j f := by
  let : Algebra k F := a.toAlgebra
  let : Algebra k₀ F := (a.comp (algebraMap k₀ k)).toAlgebra
  have : IsScalarTower k₀ k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j' : F₀ →ₐ[k₀] F := { j with commutes' := h }
  let μ : k ⊗[k₀] F₀ →ₐ[k] F := Algebra.TensorProduct.lift (Algebra.ofId k F) j' fun _ _ => Commute.all _ _
  have hμ : ∀ (c : k) (f : F₀), μ (c ⊗ₜ f) = a c * j f := fun _ _ => rfl
  refine ⟨μ.toRingHom, ?_, hμ⟩
  let b := Module.Basis.ofVectorSpace k₀ F₀
  refine LinearMap.injective_of_linearIndependent (f := μ.toLinearMap)
    (Algebra.TensorProduct.basis k b).span_eq ?_
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  rw [← linearIndependent_equiv s.equivFin.symm, Fintype.linearIndependent_iff]
  intro c hc
  refine hli _ (fun i => b (s.equivFin.symm i))
    (b.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)) c ?_
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Algebra.TensorProduct.basis_apply, AlgHom.toLinearMap_apply, hμ, map_one, one_mul]
  rfl

theorem ext_of {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k) : ExtensionStatement X := by
  intro k₀ _ _ _ _ X₀ ι hι
  refine ⟨FunctionFieldAdelesRiemannRoch.dx_constExt_comm hι, fun τ₀ σ₀ τ hσ hτ => ?_⟩
  have hl : ∀ (n : ℕ) (e : Fin n → X₀.F), LinearIndependent k₀ e → ∀ c : Fin n → k,
      ∑ i : Fin n, algebraMap k X.F (c i) * ι (e i) = 0 → ∀ i : Fin n, c i = 0 := fun n e he c hc =>
    Fintype.linearIndependent_iff.1 (FunctionFieldAdelesRiemannRoch.linearIndependent_constExt hι e he) c (by simpa only [Algebra.smul_def] using hc)
  obtain ⟨μ, hμ, hμ'⟩ := ext_mu (algebraMap k X.F) ι hι.const hl
  obtain ⟨ν, hν, hν'⟩ := ext_mu ((algebraMap k X.F).comp (τ : k →+* k)) (ι.comp (σ₀ : X₀.F ≃+* X₀.F).toRingHom)
    (fun c => by
      change ι (σ₀ (algebraMap k₀ X₀.F c)) = algebraMap k X.F (τ (algebraMap k₀ k c))
      rw [hσ, hτ, hι.const]) (fun n e he c hc i => by
      refine τ.injective ((hl n (fun i => σ₀ (e i)) ?_ (fun i => τ (c i)) hc i).trans (map_zero τ).symm)
      rw [Fintype.linearIndependent_iff] at he ⊢
      intro g hg i
      refine τ₀.symm.injective ((he (fun i => τ₀.symm (g i)) ?_ i).trans (map_zero τ₀.symm).symm)
      apply (σ₀ : X₀.F ≃+* X₀.F).injective
      rw [map_zero, map_sum, ← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hσ, RingEquiv.apply_symm_apply])
  have hgen : ∀ S : Subring X.F, (∀ c : k, algebraMap k X.F c ∈ S) → (∀ f : X₀.F, ι f ∈ S) → ∀ z : X.F,
      ∃ a ∈ S, ∃ d ∈ S, z = a / d := fun S h1 h2 z => by
    have hS : ∀ a ∈ Submodule.span k (Set.range ι), a ∈ S := fun a ha => by
      induction ha using Submodule.span_induction with
      | mem x hx => obtain ⟨f, rfl⟩ := hx; exact h2 f
      | zero => exact S.zero_mem
      | add x y _ _ hx hy => exact S.add_mem hx hy
      | smul c x _ hx => rw [Algebra.smul_def]; exact S.mul_mem (h1 c) hx
    obtain ⟨a, ha, d, hd, hd0, h⟩ := exists_mul_eq_mem_span_range_of_isConstExt hι (disj_basis hι) z
    exact ⟨a, hS a ha, d, hS d hd, eq_div_of_mul_eq hd0 h⟩
  let : Algebra (k ⊗[k₀] X₀.F) X.F := μ.toAlgebra
  have : FaithfulSMul (k ⊗[k₀] X₀.F) X.F := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
  have : IsFractionRing (k ⊗[k₀] X₀.F) X.F := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨d, rfl⟩, h⟩ := hgen μ.range (fun c => ⟨c ⊗ₜ 1, by rw [hμ', map_one, mul_one]⟩)
      (fun f => ⟨1 ⊗ₜ f, by rw [hμ', map_one, one_mul]⟩) z
    exact ⟨a, d, h⟩
  let s : X.F →+* X.F := IsFractionRing.lift hν
  have hs : ∀ t : k ⊗[k₀] X₀.F, s (μ t) = ν t := fun t => IsFractionRing.lift_algebraMap hν t
  have h1 : ∀ c : k, s (algebraMap k X.F c) = algebraMap k X.F (τ c) := fun c => by
    have := hs (c ⊗ₜ 1)
    rwa [hμ', hν', map_one, map_one, mul_one, mul_one] at this
  have h2 : ∀ f : X₀.F, s (ι f) = ι (σ₀ f) := fun f => by
    have := hs (1 ⊗ₜ f)
    rwa [hμ', hν', map_one, map_one, one_mul, one_mul] at this
  have hsur : Function.Surjective s := fun z => by
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨d, rfl⟩, h⟩ := hgen s.range
      (fun c => ⟨algebraMap k X.F (τ.symm c), by rw [h1, RingEquiv.apply_symm_apply]⟩)
      (fun f => ⟨ι ((σ₀ : X₀.F ≃+* X₀.F).symm f), by rw [h2, RingEquiv.apply_symm_apply]⟩) z
    exact ⟨a / d, by rw [map_div₀, h]⟩
  refine ⟨RingEquiv.ofBijective s ⟨s.injective, hsur⟩, ⟨h1, h2⟩, fun σ hσ' => RingEquiv.ext fun z => ?_⟩
  obtain ⟨a, ha, d, hd, h⟩ := hgen (RingHom.eqLocus (σ : X.F ≃+* X.F).toRingHom s)
    (fun c => (hσ'.1 c).trans (h1 c).symm) (fun f => (hσ'.2 f).trans (h2 f).symm) z
  have ha' : σ a = s a := ha
  have hd' : σ d = s d := hd
  change σ z = s z
  rw [h, map_div₀, map_div₀, ha', hd']

end AbsoluteGrothendieck.GoodReductionLogForms
