import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.IdempotentAboveP
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.LatticeSpanEmbeddingMatrix

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

abbrev Kb (K : Type) [Field K] [NumberField K] := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def embeddingMatrix₂ : Matrix (K →+* ℂ) (Kb K) ℂ_[p] := Matrix.of fun σ k => ι (σ (RingOfIntegers.basis K k : K))

theorem embeddingMatrix_rows_independent (c : (K →+* ℂ) → ℂ_[p]) (hc : ∀ k, ∑ σ, c σ * embeddingMatrix₂ ι σ k = 0) : c = 0 := by
  have hinj : Function.Injective (fun σ : K →+* ℂ => ((ι.comp σ : K →+* ℂ_[p]) : K →* ℂ_[p])) := by
    intro σ σ' h
    ext x
    exact ι.injective (DFunLike.congr_fun h x)
  have hli := (linearIndependent_monoidHom K ℂ_[p]).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hli
  funext σ
  refine hli c ?_ σ
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
  show ∑ σ, c σ * ι (σ x) = 0
  have e : ∀ σ : K →+* ℂ, ι (σ x) = ∑ k, ((integralBasis K).repr x k : ℂ_[p]) * embeddingMatrix₂ ι σ k := by
    intro σ
    conv_lhs => rw [← (integralBasis K).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_rat_smul, map_rat_smul, Rat.smul_def, integralBasis_apply]
    rfl
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp_rw [mul_left_comm (c _)]
  rw [← Finset.mul_sum, hc k, mul_zero]

open Classical in
theorem embeddingMatrix_exists_right_inverse : ∃ R : Matrix (Kb K) (K →+* ℂ) ℂ_[p], embeddingMatrix₂ (K := K) ι * R = 1 := by
  classical
  have hcard : Fintype.card (Kb K) = Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  let e : Kb K ≃ (K →+* ℂ) := Fintype.equivOfCardEq hcard
  let M' : Matrix (Kb K) (Kb K) ℂ_[p] := Matrix.of fun k' k => embeddingMatrix₂ ι (e k') k
  have hu : IsUnit M' := by
    rw [← Matrix.vecMul_injective_iff_isUnit]
    intro c1 c2 h
    have h' : c1 ᵥ* M' = c2 ᵥ* M' := h
    have h0 : Matrix.vecMul (c1 - c2) M' = 0 := by rw [Matrix.sub_vecMul, h', sub_self]
    have h3 := embeddingMatrix_rows_independent ι (fun σ => (c1 - c2) (e.symm σ)) (fun k => by
      have h4 := congrFun h0 k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h4
      rw [← h4, ← Equiv.sum_comp e]
      simp [M'])
    funext k
    have := congrFun h3 (e k)
    simpa [sub_eq_zero] using this
  refine ⟨Matrix.of fun k σ => M'⁻¹ k (e.symm σ), ?_⟩
  ext σ σ'
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv M' ((Matrix.isUnit_iff_isUnit_det _).1 hu)) (e.symm σ))
    (e.symm σ')
  simp only [Matrix.mul_apply, M', Matrix.of_apply, Equiv.apply_symm_apply] at h1 ⊢
  rw [h1, Matrix.one_apply, Matrix.one_apply]
  simp only [e.symm.injective.eq_iff]

open Classical in
theorem eval_eq_zero_of_zariski_dense {N : ℕ} (F : MvPolynomial ((K →+* ℂ) × Fin N × Fin N) ℂ_[p])
    (hF : ∀ y : Matrix (Fin N) (Fin N) (𝓞 K), eval (fun v => ι (v.1 (hKm p y v.2.1 v.2.2))) F = 0)
    (X : (K →+* ℂ) × Fin N × Fin N → ℂ_[p]) : eval X F = 0 := by
  obtain ⟨R, hR⟩ := embeddingMatrix_exists_right_inverse ι (K := K) (p := p)
  let sub : (K →+* ℂ) × Fin N × Fin N → MvPolynomial (Kb K × Fin N × Fin N) ℂ_[p] := fun v =>
    C (if v.2.1 = v.2.2 then 1 else 0) + C (p : ℂ_[p]) * ∑ k, C (embeddingMatrix₂ ι v.1 k) * MvPolynomial.X (k, v.2.1, v.2.2)
  have hev : ∀ Z, eval Z (bind₁ sub F) = eval (fun v => (if v.2.1 = v.2.2 then 1 else 0) +
      (p : ℂ_[p]) * ∑ k, embeddingMatrix₂ ι v.1 k * Z (k, v.2.1, v.2.2)) F := by
    intro Z
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (fun x => eval x F) (funext fun v => ?_))
    simp [sub]
  have hG : bind₁ sub F = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℂ_[p]))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro Z hZ
    choose z hz using fun i => hZ i (Set.mem_univ i)
    rw [map_zero, hev]
    let y : Matrix (Fin N) (Fin N) (𝓞 K) := Matrix.of fun i j => ∑ k, z (k, i, j) • RingOfIntegers.basis K k
    refine Eq.trans (congrArg (fun x => eval x F) (funext fun v => ?_)) (hF y)
    simp only [hKm, hO, y, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      map_add, map_mul, map_natCast, map_sum, zsmul_eq_mul, map_intCast, Matrix.one_apply, embeddingMatrix₂, ← hz]
    split_ifs <;> simp [mul_comm]
  let Z : Kb K × Fin N × Fin N → ℂ_[p] := fun w =>
    ∑ σ, R w.1 σ * ((X (σ, w.2.1, w.2.2) - if w.2.1 = w.2.2 then 1 else 0) / p)
  have h := hev Z
  rw [hG, map_zero] at h
  rw [h]
  refine congrArg (fun x => eval x F) (funext fun v => ?_)
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e0 : ∀ t : (K →+* ℂ) → ℂ_[p], ∑ k, embeddingMatrix₂ ι v.1 k * ∑ σ, R k σ * t σ = t v.1 := by
    intro t
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    have : ∀ σ, ∑ k, embeddingMatrix₂ ι v.1 k * R k σ = if v.1 = σ then 1 else 0 := fun σ => by
      rw [← Matrix.mul_apply, hR, Matrix.one_apply]
    simp_rw [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e : ∑ k, embeddingMatrix₂ ι v.1 k * Z (k, v.2.1, v.2.2) =
      (X (v.1, v.2.1, v.2.2) - if v.2.1 = v.2.2 then 1 else 0) / p :=
    e0 fun σ => (X (σ, v.2.1, v.2.2) - if v.2.1 = v.2.2 then 1 else 0) / p
  rw [e, mul_div_cancel₀ _ hp]
  ring

end ArtinGaloisProofs.LatticeSpanEmbeddingMatrix
