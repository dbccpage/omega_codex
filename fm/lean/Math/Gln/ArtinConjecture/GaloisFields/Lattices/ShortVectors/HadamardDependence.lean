import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.HadamardMahler
import Gln.ForMathlib.Compatibility.Lemmas
open NumberField Matrix
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HadamardNormBound

lemma norm_det_lt_one {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.PosSemidef)
    (ht : A.trace.re < 1) : ‖A.det‖ < 1 := by
  set ev := hA.isHermitian.eigenvalues with hev
  have h0 : ∀ i, 0 ≤ ev i := fun i => hA.eigenvalues_nonneg i
  have hs : ∑ i, ev i < 1 := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa using ht
  have hl : ∀ i, ev i < 1 := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)) hs
  rw [hA.isHermitian.det_eq_prod_eigenvalues, norm_prod]
  have hn : ∀ i, ‖(ev i : ℂ)‖ = ev i := fun i => by simp [abs_of_nonneg (h0 i)]
  refine Eq.trans_lt (Finset.prod_congr rfl fun i _ => hn i) ?_
  let i : Fin N := ⟨0, hN⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (h0 i)
    (Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => (hl j).le))) (hl i)

lemma place_step {N : ℕ} (hN : 0 < N) (H X : Matrix (Fin N) (Fin N) ℂ) (hH : H.PosDef)
    (hd : ∀ i, (star (fun a => X a i) ⬝ᵥ (H⁻¹ *ᵥ fun a => X a i)).re < 1 / N) :
    ‖X.det‖ ^ 2 < ‖H.det‖ := by
  have hA := hH.inv.posSemidef.conjTranspose_mul_mul_same X
  have ht : (Xᴴ * H⁻¹ * X).trace.re < 1 := by
    have e : ∀ i, (Xᴴ * H⁻¹ * X) i i = star (fun a => X a i) ⬝ᵥ (H⁻¹ *ᵥ fun a => X a i) := by
      intro i
      rw [Matrix.mul_assoc]
      rfl
    simp only [Matrix.trace, Matrix.diag, e, Complex.re_sum]
    calc _ < ∑ _i : Fin N, (1 / N : ℝ) := Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i _ => hd i)
      _ = 1 := by simp [hN.ne']
  have h := norm_det_lt_one hN _ hA ht
  have hp : (0 : ℝ) < ‖H.det‖ := norm_pos_iff.2 hH.det_pos.ne'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
    norm_mul, norm_mul, norm_star, Ring.inverse_eq_inv', norm_inv] at h
  field_simp at h
  linarith

lemma one_le_abs_norm {K : Type} [Field K] [NumberField K] (d : K) (hd : IsIntegral ℤ d)
    (h0 : d ≠ 0) : (1 : ℝ) ≤ ((|Algebra.norm ℚ d| : ℚ) : ℝ) := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hd)
  have hn : Algebra.norm ℚ d ≠ 0 := Algebra.norm_ne_zero_iff.2 h0
  rw [← hz] at hn ⊢
  simp only [algebraMap_int_eq, eq_intCast, ne_eq, Int.cast_eq_zero] at hn ⊢
  exact_mod_cast Int.one_le_abs hn

end ArtinGaloisProofs.HadamardNormBound

open ArtinGaloisProofs.HadamardNormBound in
theorem ArtinGalois.HadamardMahlerCover.hadamardShortColumnsDependent_holds : ArtinGalois.HadamardMahlerCover.HadamardShortColumnsDependent := by
  intro K _ _ _ N hN
  refine ⟨1 / N, by positivity, fun h hh x hx => ?_⟩
  by_contra h0
  set d := (Matrix.of fun a i => x i a).det with hd
  have hint : IsIntegral ℤ d := IsIntegral.det fun a i => (hx i).1 a
  have key : ∀ w : InfinitePlace K, ‖w.embedding d‖ ^ 2 < ‖(h w).det‖ := by
    intro w
    rw [hd, RingHom.map_det]
    refine place_step hN _ _ (hh.1 w) fun i => ?_
    refine lt_of_le_of_lt ?_ (hx i).2
    exact Finset.single_le_sum (f := fun v : InfinitePlace K =>
      (star (fun a => v.embedding (x i a)) ⬝ᵥ ((h v)⁻¹ *ᵥ fun a => v.embedding (x i a))).re)
      (fun v _ => ((Complex.le_def.1 ((hh.1 v).inv.posSemidef.dotProduct_mulVec_nonneg _)).1))
      (Finset.mem_univ w)
  have hlt : ∏ w : InfinitePlace K, ‖w.embedding d‖ ^ 2 < ∏ w, ‖(h w).det‖ := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun w _ => ?_) (fun w _ => key w) Finset.univ_nonempty
    exact pow_pos (norm_pos_iff.2 (by simpa using h0)) 2
  rw [← norm_prod, hh.2, norm_one] at hlt
  have hp := InfinitePlace.prod_eq_abs_norm d
  simp only [IsTotallyComplex.mult_eq, ← InfinitePlace.norm_embedding_eq] at hp
  have := one_le_abs_norm d hint h0
  linarith
