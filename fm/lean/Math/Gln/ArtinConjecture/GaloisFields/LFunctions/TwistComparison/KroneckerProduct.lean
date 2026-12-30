import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.StableDeterminant
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix
variable {x : LocalCorrespondence.LF}

section gen
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem IntertwinesMatrices.trans (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ)) (e' : (κ → ℂ) ≃ₗ[ℂ] (μ → ℂ)) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    {C : Matrix μ μ ℂ} (h : IntertwinesMatrices e A B) (h' : IntertwinesMatrices e' B C) : IntertwinesMatrices (e.trans e') A C := by
  intro f; simp only [LinearEquiv.trans_apply]; rw [h, h']

theorem IntertwinesMatrices.symm (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ)) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : IntertwinesMatrices e A B) :
    IntertwinesMatrices e.symm B A := by
  intro f; apply e.injective; rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

def outer (u : ι → ℂ) (v : κ → ℂ) : ι × κ → ℂ := fun p => u p.1 * v p.2

theorem kron_mulVec_outer (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (u : ι → ℂ) (v : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ outer u v = outer (A *ᵥ u) (B *ᵥ v) := by
  funext p
  simp only [outer, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem single_eq_smul [DecidableEq ι] (a : ι) (c : ℂ) : (Pi.single a c : ι → ℂ) = c • Pi.single a (1 : ℂ) := by
  funext j; by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem outer_single [DecidableEq ι] [DecidableEq κ] (a : ι) (b : κ) (c : ℂ) :
    outer (Pi.single a c) (Pi.single b 1) = (Pi.single (a, b) c : ι × κ → ℂ) := by
  funext p; rcases p with ⟨a', b'⟩
  by_cases h1 : a' = a <;> by_cases h2 : b' = b <;> simp [outer, Pi.single_apply, h1, h2]
end gen

theorem isTensor_intertwines_kronecker {n m l : ℕ} {V : WD x n} {V' : WD x m} {T : WD x l} (h : V.IsTensorProductWD V' T) :
    ∃ e : (Fin n × Fin m → ℂ) ≃ₗ[ℂ] (Fin l → ℂ), (∀ w, IntertwinesMatrices e (V.ρ w ⊗ₖ V'.ρ w) (T.ρ w)) ∧
      IntertwinesMatrices e (V.N ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V'.N) T.N := by
  obtain ⟨hl, t, hspan, ht⟩ := h
  let L : (Fin n × Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ) :=
    { toFun := fun f => ∑ p : Fin n × Fin m, t (Pi.single p.1 (f p)) (Pi.single p.2 1)
      map_add' := by
        intro f g; simp only [Pi.add_apply, Pi.single_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [single_eq_smul p.1 (c * f p), single_eq_smul p.1 (f p), map_smul, map_smul, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_smul] }
  have hL : ∀ u v, L (outer u v) = t u v := by
    intro u v
    show ∑ p : Fin n × Fin m, t (Pi.single p.1 (u p.1 * v p.2)) (Pi.single p.2 1) = t u v
    have e1 : t u v = t (∑ a, (Pi.single a (u a) : Fin n → ℂ)) (∑ b, (Pi.single b (v b) : Fin m → ℂ)) := by
      rw [Finset.univ_sum_single u, Finset.univ_sum_single v]
    rw [e1]
    simp only [map_sum, LinearMap.sum_apply, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [single_eq_smul a (u a * v b), single_eq_smul a (u a), single_eq_smul b (v b), map_smul, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_smul, mul_comm (v b)]
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩; exact ⟨outer a b, hL a b⟩
  have hinj : Function.Injective L := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hsurj
    · simp [Module.finrank_fintype_fun_eq_card, hl]
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have he : ∀ f, e f = L f := fun f => rfl
  refine ⟨e, fun w => ?_, ?_⟩
  · intro f
    have : L ∘ₗ (V.ρ w ⊗ₖ V'.ρ w).mulVecLin = (T.ρ w).mulVecLin ∘ₗ L := by
      refine LinearMap.pi_ext fun p c => ?_
      simp only [LinearMap.comp_apply, mulVecLin_apply]
      rw [← outer_single, kron_mulVec_outer, hL, hL, (ht _ _).2 w]
    rw [he, he]; exact LinearMap.congr_fun this f
  · intro f
    have : L ∘ₗ (V.N ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V'.N).mulVecLin =
        T.N.mulVecLin ∘ₗ L := by
      refine LinearMap.pi_ext fun p c => ?_
      simp only [LinearMap.comp_apply, mulVecLin_apply]
      rw [← outer_single, add_mulVec, kron_mulVec_outer, kron_mulVec_outer, one_mulVec, one_mulVec, map_add, hL, hL, hL,
        (ht _ _).1]
    rw [he, he]; exact LinearMap.congr_fun this f
