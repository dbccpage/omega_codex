import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.TensorProductDomain

noncomputable section

namespace PadicSections
namespace G
namespace LinearDisjointOverAlgClosed

open scoped TensorProduct
open Polynomial

theorem lin_disj {k' KK L₁ Sf : Type} [Field k'] [Field KK] [Field L₁] [Field Sf] [Algebra k' L₁]
    [Algebra k' KK] [Algebra KK Sf] [IsAlgClosed k'] (jL : L₁ →+* Sf)
    (hc : ∀ c : k', jL (algebraMap k' L₁ c) = algebraMap KK Sf (algebraMap k' KK c))
    (t : L₁) (ht : Transcendental KK (jL t))
    (halg : ∀ v : L₁, IsAlgebraic (Algebra.adjoin k' ({t} : Set L₁)) v) :
    ∀ (m : ℕ) (v : Fin m → L₁), LinearIndependent k' v →
      LinearIndependent KK (fun i => jL (v i)) := by
  classical
  let _ : Algebra k' Sf := ((algebraMap KK Sf).comp (algebraMap k' KK)).toAlgebra
  have : IsScalarTower k' KK Sf := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let jA : L₁ →ₐ[k'] Sf := { toRingHom := jL, commutes' := hc }
  let D := KK ⊗[k'] L₁
  let Φ : D →ₐ[KK] Sf :=
    Algebra.TensorProduct.lift (Algebra.ofId KK Sf) jA (fun _ _ => Commute.all _ _)
  have hΦ : ∀ a b, Φ (a ⊗ₜ b) = algebraMap KK Sf a * jL b := fun a b => by
    simp only [Φ]
    rfl
  have hD : IsDomain D := TensorFieldsDomain.isDomain_tensor k' KK L₁
  let u : D := (1 : KK) ⊗ₜ t
  let S := Algebra.adjoin KK ({u} : Set D)
  have hΦu : Φ u = jL t := by rw [hΦ, map_one, one_mul]
  have hS : ∀ s ∈ S, Φ s = 0 → s = 0 := by
    intro s hs h0
    change s ∈ Algebra.adjoin KK {u} at hs
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨q, rfl⟩ := hs
    change Φ (aeval u q) = 0 at h0
    rw [← Polynomial.aeval_algHom_apply, hΦu] at h0
    have hq : q = 0 := by
      by_contra hq
      exact ht ⟨q, hq, h0⟩
    change aeval u q = 0
    rw [hq, map_zero]
  have hincl : ∀ a ∈ Algebra.adjoin k' ({t} : Set L₁), (1 : KK) ⊗ₜ[k'] a ∈ S := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Algebra.subset_adjoin rfl
    | algebraMap r =>
      have e : (1 : KK) ⊗ₜ[k'] (algebraMap k' L₁ r) = algebraMap KK D (algebraMap k' KK r) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
        simp [Algebra.smul_def]
      rw [e]
      exact S.algebraMap_mem _
    | add x y _ _ h1 h2 => rw [TensorProduct.tmul_add]; exact add_mem h1 h2
    | mul x y _ _ h1 h2 =>
      have e : (1 : KK) ⊗ₜ[k'] (x * y) = ((1 : KK) ⊗ₜ x) * (1 ⊗ₜ y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [e]
      exact mul_mem h1 h2
  let A0 := Algebra.adjoin k' ({t} : Set L₁)
  let iR : L₁ →ₐ[k'] D := Algebra.TensorProduct.includeRight
  have hiR : Function.Injective iR :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective k' KK)
  let f : A0 →+* D := iR.toRingHom.comp (algebraMap A0 L₁)
  let ψ : A0 →+* S := f.codRestrict S (fun a => hincl a a.2)
  have hψ : Function.Injective ψ := by
    intro a b hab
    have : f a = f b := congrArg Subtype.val hab
    exact Subtype.val_injective (hiR this)
  have halgD : ∀ z : D, IsAlgebraic S z := by
    intro z
    suffices z ∈ Subalgebra.algebraicClosure S D from this
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a v =>
      have e : a ⊗ₜ[k'] v = (a ⊗ₜ[k'] (1 : L₁)) * ((1 : KK) ⊗ₜ v) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e]
      refine mul_mem ?_ ?_
      · have ha : a ⊗ₜ[k'] (1 : L₁) ∈ S := by
          have : algebraMap KK D a = a ⊗ₜ 1 := by
            rw [Algebra.TensorProduct.algebraMap_apply]; rfl
          rw [← this]; exact S.algebraMap_mem a
        exact isAlgebraic_algebraMap (⟨_, ha⟩ : S)
      · obtain ⟨Q, hQ0, hQv⟩ := halg v
        refine ⟨Q.map ψ, (Polynomial.map_ne_zero_iff hψ).2 hQ0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have e2 : (algebraMap S D).comp ψ = (iR : L₁ →+* D).comp (algebraMap A0 L₁) := by
          ext a; rfl
        rw [e2]
        change Polynomial.eval₂ ((iR : L₁ →+* D).comp (algebraMap A0 L₁)) ((iR : L₁ →+* D) v) Q = 0
        rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hQv, map_zero]
    | add x y h1 h2 => exact add_mem h1 h2
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    obtain ⟨q, hq0, hqz⟩ :=
      (halgD z).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hz0)
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := q)
    have hq : q = X * r + C (q.coeff 0) := by rw [← hr]; ring
    have e : aeval z q = z * aeval z r + algebraMap S D (q.coeff 0) := by
      conv_lhs => rw [hq]
      simp
    have h1 := congrArg Φ hqz
    rw [e, map_add, map_mul, hz, zero_mul, zero_add, map_zero (F := _ →ₐ[_] _)] at h1
    exact hq0 (Subtype.ext (hS _ (q.coeff 0).2 (by first | simpa using (h1) | exact_mod_cast (h1) | exact fun _ _ _ _ _ => (h1) _ ‹_› _ ‹_› | exact fun _ => (h1) | (convert (h1) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | with_unfolding_all exact (h1) | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))))
  intro m v hv
  have h1 := Module.Flat.linearIndependent_one_tmul (S := KK) hv
  have h2 := h1.map' (Φ.toLinearMap) (LinearMap.ker_eq_bot.2 hinj)
  have e3 : (Φ.toLinearMap ∘ fun x => (1 : KK) ⊗ₜ[k'] v x) = fun i => jL (v i) := by
    funext i
    simp [hΦ]
  rw [e3] at h2
  exact h2

end LinearDisjointOverAlgClosed
end G
end PadicSections
