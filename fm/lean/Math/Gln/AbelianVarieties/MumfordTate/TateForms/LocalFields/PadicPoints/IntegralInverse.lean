import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Defs

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}

def padicUnitBallSubring (k : IntermediateField ℚ_[p] ℂ_[p]) : Subring ℂ_[p] where
  carrier := {x | PadicSubfieldElementCondition k x}
  zero_mem' := ⟨k.zero_mem, by simp⟩
  one_mem' := ⟨k.one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨k.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨k.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩
  mul_mem' := fun ha hb => ⟨k.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩

theorem mem_padicUnitBallSubring_iff {x : ℂ_[p]} : x ∈ padicUnitBallSubring k ↔ PadicSubfieldElementCondition k x := Iff.rfl

theorem adjugate_mem_and_det_mem_subring {ι : Type} [Fintype ι] [DecidableEq ι] (T : Subring ℂ_[p])
    (V : Matrix ι ι ℂ_[p]) (h : ∀ a b, V a b ∈ T) :
    (∀ a b, V.adjugate a b ∈ T) ∧ V.det ∈ T := by
  let V' : Matrix ι ι T := fun a b => ⟨V a b, h a b⟩
  have hV : V = T.subtype.mapMatrix V' := by ext a b; rfl
  refine ⟨fun a b => ?_, ?_⟩
  · rw [hV, ← RingHom.map_adjugate]; exact (V'.adjugate a b).2
  · rw [hV, ← RingHom.map_det]; exact (V'.det).2

theorem matrix_inv_apply_eq_det_inv_mul_adjugate {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ_[p]) (a b : ι) :
    V⁻¹ a b = (V.det)⁻¹ * V.adjugate a b := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]

theorem padicComplex_norm_p_eq_inv : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h1 := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  rw [Padic.norm_p] at h1
  simpa using h1

theorem exists_left_inverse_up_to_prime_pow {G : Type} [Fintype G] [DecidableEq G] {δ : ℕ} (B M : Fin δ → Matrix G G ℂ_[p]) (u α : Fin δ → ℂ_[p]) (hB : ∀ i, M i * B i = 1 ∧ ∀ a a', B i a a' ∈ k ∧ ‖M i a a'‖ ≤ 2 ^ s)
    (hu : ∀ i, u i ∈ k ∧ ‖u i‖ = 1 ∧ PadicSubfieldElementCondition k (α i) ∧ ∀ i' ≠ i, ‖α i - α i'‖ = 1) : ∃ I : Matrix (G × Fin δ) (G × Fin δ) ℂ_[p], (∀ x y, PadicSubfieldElementCondition k (I x y)) ∧
      I * (Matrix.of fun y x : G × Fin δ => u y.2 * B y.2 y.1 x.1 * α y.2 ^ (x.2 : ℕ)) = (p : ℂ_[p]) ^ s • 1 := by
  classical
  have hVI : ∀ a b, Matrix.vandermonde α a b ∈ padicUnitBallSubring k := fun a b => by
    rw [Matrix.vandermonde_apply]
    exact (padicUnitBallSubring k).pow_mem (mem_padicUnitBallSubring_iff.mpr (hu a).2.2.1) _
  have hdet : ‖(Matrix.vandermonde α).det‖ = 1 := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [norm_prod]
    exact Finset.prod_eq_one fun j hj => (hu j).2.2.2 i (Finset.mem_Ioi.mp hj).ne
  have hdet0 : (Matrix.vandermonde α).det ≠ 0 := by
    intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨W, hW⟩ : ∃ W, W = (Matrix.vandermonde α)⁻¹ := ⟨_, rfl⟩
  have hWV : W * Matrix.vandermonde α = 1 := by
    rw [hW]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0)
  have hWVI : ∀ a b, PadicSubfieldElementCondition k (W a b) := by
    intro a b
    obtain ⟨hadj, hdetS⟩ := adjugate_mem_and_det_mem_subring (padicUnitBallSubring k) _ hVI
    have h1 := mem_padicUnitBallSubring_iff.mp (hadj a b)
    have h2 := mem_padicUnitBallSubring_iff.mp hdetS
    rw [hW, matrix_inv_apply_eq_det_inv_mul_adjugate]
    refine ⟨k.mul_mem (k.inv_mem h2.1) h1.1, ?_⟩
    rw [norm_mul, norm_inv, hdet, inv_one, one_mul]; exact h1.2
  have hMk : ∀ i a a', M i a a' ∈ k := by
    intro i a a'
    have hMi : M i = (B i)⁻¹ := (Matrix.inv_eq_left_inv (hB i).1).symm
    obtain ⟨hadj, hdetk⟩ := adjugate_mem_and_det_mem_subring k.toSubfield.toSubring (B i) (fun a a' => ((hB i).2 a a').1)
    rw [hMi, matrix_inv_apply_eq_det_inv_mul_adjugate]
    exact k.mul_mem (k.inv_mem hdetk) (hadj a a')
  have hp2 : ((p : ℝ)⁻¹ * 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos), mul_one]
    exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨Matrix.of fun x y : G × Fin δ =>
    (p : ℂ_[p]) ^ s * (W x.2 y.2 * ((u y.2)⁻¹ * M y.2 x.1 y.1)), ?_, ?_⟩
  · rintro ⟨b, j⟩ ⟨a, i⟩
    simp only [Matrix.of_apply]
    refine ⟨k.mul_mem (pow_mem (natCast_mem k p) s)
      (k.mul_mem (hWVI j i).1 (k.mul_mem (k.inv_mem (hu i).1) (hMk i b a))), ?_⟩
    rw [norm_mul, norm_mul, norm_mul, norm_inv, (hu i).2.1, inv_one, one_mul, norm_pow,
      padicComplex_norm_p_eq_inv]
    calc (p : ℝ)⁻¹ ^ s * (‖W j i‖ * ‖M i b a‖) ≤ (p : ℝ)⁻¹ ^ s * (1 * 2 ^ s) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hWVI j i).2 ((hB i).2 b a).2 (norm_nonneg _) zero_le_one) (by positivity)
      _ = ((p : ℝ)⁻¹ * 2) ^ s := by rw [one_mul, mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) hp2
  · ext ⟨b, j⟩ ⟨b', j'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply,
      smul_eq_mul]
    have key : ∀ a i, (p : ℂ_[p]) ^ s * (W j i * ((u i)⁻¹ * M i b a)) *
        (u i * B i a b' * α i ^ (j' : ℕ)) =
        (p : ℂ_[p]) ^ s * (W j i * α i ^ (j' : ℕ)) * (M i b a * B i a b') := by
      intro a i
      have hu0 : u i ≠ 0 := by
        intro h; have := (hu i).2.1; rw [h, norm_zero] at this; exact zero_ne_one this
      calc (p : ℂ_[p]) ^ s * (W j i * ((u i)⁻¹ * M i b a)) * (u i * B i a b' * α i ^ (j' : ℕ))
          = (p : ℂ_[p]) ^ s * (W j i * α i ^ (j' : ℕ)) * (M i b a * B i a b') * ((u i)⁻¹ * u i) := by
            ring
        _ = _ := by rw [inv_mul_cancel₀ hu0, mul_one]
    simp_rw [key]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hMB : ∀ i, ∑ a, M i b a * B i a b' = (1 : Matrix G G ℂ_[p]) b b' := fun i => by
      rw [← Matrix.mul_apply, (hB i).1]
    have hWV' : ∑ i, W j i * α i ^ (j' : ℕ) = (1 : Matrix (Fin δ) (Fin δ) ℂ_[p]) j j' := by
      rw [← hWV, Matrix.mul_apply]; simp only [Matrix.vandermonde_apply]
    simp_rw [hMB]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hWV']
    by_cases hb : b = b' <;> by_cases hj : j = j' <;> simp [Matrix.one_apply, hb, hj]
end MumfordTateTateForms.LU
