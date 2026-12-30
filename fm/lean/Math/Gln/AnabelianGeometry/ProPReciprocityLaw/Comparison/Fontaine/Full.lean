import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine.Parts
open Matrix Family ProP.Count

section full
variable {G k : Type} [Field k] {r n : ℕ} {F : Filter G} {H : Set G} {ρ : G → Mat r k}
  (h : IsFull F ρ) (hH : H ∈ F) (hρ : ∀ σ ∈ H, IsUnit (ρ σ).det)
include h hH hρ

theorem isFull_contragredient : IsFull F fun σ => (ρ σ)⁻¹ᵀ := by
  refine IsLinked.isFull ⟨transposeLinearEquiv _ _ k k, Filter.mem_of_superset hH fun σ hσ X => ?_⟩ h
  change (ρ σ * X * (ρ σ)⁻¹)ᵀ = (ρ σ)⁻¹ᵀ * Xᵀ * (ρ σ)⁻¹ᵀ⁻¹
  rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (hρ σ hσ), transpose_mul, transpose_mul,
    mul_assoc]

variable [Nontrivial (Fin r)]

theorem eq_zero_of_commute {X : Mat r k} (hX : X.trace = 0) (hc : ∀ σ ∈ H, Commute (ρ σ) X) :
    X = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin r)
  rcases h (k ∙ X) (fun Y hY => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hY
      simp [hX]) (Filter.mem_of_superset hH fun σ hσ Y hY => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hY
      rwa [((hc σ hσ).smul_right c).eq, mul_nonsing_inv_cancel_right _ _ (hρ σ hσ)]) with h | h
  · exact Submodule.span_singleton_eq_bot.1 h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h _ (trace_single_eq_of_ne a b 1 hab))
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (h _ (trace_single_eq_of_ne b a 1 hab.symm))
  have h₁ : c * X a b = 1 := by simpa using congrFun₂ hc a b
  have h₂ : d * X b a = 1 := by simpa using congrFun₂ hd b a
  have h₃ : c * X b a = 0 := by simpa [hab] using congrFun₂ hc b a
  exact (mul_ne_zero (left_ne_zero_of_mul_eq_one h₁) (right_ne_zero_of_mul_eq_one h₂) h₃).elim

variable [CharZero k]

theorem not_commute : ¬∀ σ ∈ H, ∀ σ' ∈ H, Commute (ρ σ) (ρ σ') := fun hc => by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin r)
  have hr : (r : k) ≠ 0 := Nat.cast_ne_zero.2 a.pos.ne'
  have := eq_zero_of_commute h hH hρ (trace_single_eq_of_ne a b (1 : k) hab) fun σ hσ => by
    rw [sub_eq_zero.1 (eq_zero_of_commute h hH hρ (X := ρ σ - ((ρ σ).trace / r) • 1) (by simp [hr])
      fun σ' hσ' => (hc σ' hσ' σ hσ).sub_right ((Commute.one_right _).smul_right _))]
    exact (Commute.one_left _).smul_left _
  simpa using congrFun₂ this a b

theorem mulVec_mem {γ : G → Mat n k} {W : Submodule k (Fin n → k)} {D : Matrix (Fin n) (Fin r) k}
    (hW : ∀ σ ∈ H, ∀ v ∈ W, γ σ *ᵥ v ∈ W)
    (hc : ∀ σ ∈ H, ∀ σ' ∈ H, ∀ v, (γ σ * γ σ' - γ σ' * γ σ) *ᵥ v ∈ W)
    (hD : ∀ σ ∈ H, ∃ c : k, D * ρ σ = c • (γ σ * D)) (v : Fin r → k) : D *ᵥ v ∈ W := by
  let U : Submodule k (Mat r k) :=
    { carrier := {X | X.trace = 0 ∧ ∀ v, D *ᵥ X *ᵥ v ∈ W}
      zero_mem' := by simp
      add_mem' := fun a b => ⟨by simp [a.1, b.1], fun v => by
        simpa only [add_mulVec, mulVec_add] using W.add_mem (a.2 v) (b.2 v)⟩
      smul_mem' := fun c _ a => ⟨by simp [a.1], fun v => by
        simpa only [smul_mulVec, mulVec_smul] using W.smul_mem c (a.2 v)⟩ }
  choose! c hD using hD
  replace hD (σ) (hσ : σ ∈ H) (v) : D *ᵥ ρ σ *ᵥ v = c σ • γ σ *ᵥ D *ᵥ v := by
    rw [mulVec_mulVec, hD σ hσ, smul_mulVec, mulVec_mulVec]
  rcases h U (fun _ => And.left) (Filter.mem_of_superset hH fun σ hσ X hX =>
    ⟨Germs.trace_adjoint _ hX.1, fun v => by
      simp only [← mulVec_mulVec, hD σ hσ]
      exact W.smul_mem _ (hW σ hσ _ (hX.2 _))⟩) with hU | hU
  · refine (not_commute h hH hρ fun σ hσ σ' hσ' => sub_eq_zero.1 <|
      U.eq_bot_iff.1 hU _ ⟨by rw [trace_sub, trace_mul_comm, sub_self], fun v => ?_⟩).elim
    simpa only [sub_mulVec, mulVec_sub, ← mulVec_mulVec, hD σ hσ, hD σ' hσ', mulVec_smul, smul_sub,
      smul_smul, mul_comm (c σ')] using W.smul_mem (c σ * c σ') (hc σ hσ σ' hσ' (D *ᵥ v))
  · rw [← Finset.univ_sum_single v, mulVec_sum]
    refine W.sum_mem fun a _ => ?_
    obtain ⟨b, hb⟩ := exists_ne a
    have := (hU _ (trace_single_eq_of_ne a b (v a) hb.symm)).2 1
    rwa [single_mulVec, Pi.one_apply, mul_one] at this

end full

variable {R S k : Type} [CommRing R] [CommRing S] [Field k] {g : ℕ}

theorem map_riemannForm (φ : R →+* S) : (riemannForm R g).map φ = riemannForm S g := by
  simp [riemannForm, ← submatrix_map, fromBlocks_map, Matrix.map_neg]

theorem transpose_riemannForm : (riemannForm R g)ᵀ = -riemannForm R g := by
  change reindex _ _ (fromBlocks 0 1 (-1) 0)ᵀ = reindex _ _ (-fromBlocks 0 1 (-1) 0)
  simp [fromBlocks_transpose, fromBlocks_neg]

theorem transpose_riemannForm_mul : (riemannForm R g)ᵀ * riemannForm R g = 1 := by
  simp [riemannForm, fromBlocks_transpose, fromBlocks_multiply]

variable {γ : Mat (g + g) k} {c : k} (hc : c ≠ 0) (hγ : γᵀ * riemannForm k g * γ = c • riemannForm k g)
include hc hγ

theorem adjoint_mul_similitude : c⁻¹ • ((riemannForm k g)ᵀ * (γᵀ * riemannForm k g)) * γ = 1 := by
  rw [smul_mul_assoc, mul_assoc, hγ, mul_smul_comm, inv_smul_smul₀ hc, transpose_riemannForm_mul]

theorem similitude_transpose : γ * riemannForm k g * γᵀ = c • riemannForm k g := by
  have := congrArg (c • · * (riemannForm k g)ᵀ) (mul_eq_one_comm.1 (adjoint_mul_similitude hc hγ))
  simp only [mul_smul_comm, smul_inv_smul₀ hc, mul_assoc,
    mul_eq_one_comm.1 (transpose_riemannForm_mul (R := k) (g := g))] at this
  simpa [transpose_riemannForm, mul_assoc] using this

theorem lagrangian {x y : Fin (g + g) → k} (hx : γ.submatrix (Fin.castAdd g) id *ᵥ x = 0)
    (hy : γ.submatrix (Fin.castAdd g) id *ᵥ y = 0) : x ⬝ᵥ riemannForm k g *ᵥ y = 0 := by
  have key (x y : Fin (g + g) → k) (hx : ∀ a, x (Fin.castAdd g a) = 0)
      (hy : ∀ a, y (Fin.castAdd g a) = 0) : x ⬝ᵥ riemannForm k g *ᵥ y = 0 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hy, riemannForm, reindex_apply,
      submatrix_apply, finSumFinEquiv_symm_apply_natAdd]
    simp
  have := key (γ *ᵥ x) (γ *ᵥ y) (congrFun hx) (congrFun hy)
  rw [← vecMul_transpose γ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ, smul_mulVec,
    dotProduct_smul] at this
  exact (smul_eq_zero_iff_right hc).1 this

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine.Parts
