import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.InvariantPolynomials
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.SeparatedConjugates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.EqualNormRoots

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial Classical

theorem polynomial_eval_mem_subfield {CC : Type} [Field CC] (M : Subfield CC) (q : Polynomial CC)
    (hq : ∀ n, q.coeff n ∈ M) (z : CC) (hz : z ∈ M) : q.eval z ∈ M := by
  rw [eval_eq_sum_range]
  exact M.sum_mem fun i _ => M.mul_mem (hq i) (M.pow_mem hz i)

theorem inv_cube_pow_pred_eq_rpow (p n : ℕ) (hn : 1 ≤ n) :
    (((p : ℝ) ^ 3)⁻¹) ^ (n - 1) = (p : ℝ) ^ (-(3 * ((n : ℝ) - 1))) := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), show 3 * ((n : ℝ) - 1) = ((3 * (n - 1) : ℕ) : ℝ) by
    push_cast [Nat.cast_sub hn]; ring, Real.rpow_natCast, pow_mul, inv_pow]

theorem integralGeneratorDifferentBound_holds₂ : IntegralGeneratorDifferentBound := by
  intro p _ CC _ _ _ _ _ C L0 x0 hp hC hCL0 hL0c hd halg
  obtain ⟨x, R, y, hxL, hx0R, hyx0, hyinj, hyn, hx1, hdist, hperm, hroots⟩ :=
    exists_generator_conjugates_separated C L0 x0 hp hC hCL0 hL0c hd halg
  have hε0 : (0 : ℝ) ≤ ((p : ℝ) ^ 3)⁻¹ := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hεpos : (0 : ℝ) < ((p : ℝ) ^ 3)⁻¹ := inv_pos.2 (pow_pos hp0 3)
  have hdense := dense_isAlgebraic_of_le L0 L0 le_rfl hd
  have hinvF : ∀ n, (nodalProductPoly R y).coeff n ∈ L0 := fun n =>
    mem_of_fixed_by_isometric_aut L0 hL0c hp hdense _ (fun τ hτn hτ0 => coeff_of_map _ τ
      (nodalProductPoly_map R y τ (fun β hβ => (hperm τ hτn hτ0 β hβ).1)
        (fun β hβ => (hperm τ hτn hτ0 β hβ).2)) n)
  have hinvW : ∀ w : CC → CC, (∀ τ : CC ≃+* CC, (∀ a ∈ L0, τ a = a) →
      ∀ β ∈ R, τ (w β) = w (τ β)) → ∀ n, (weightedNodalSumPoly R y w).coeff n ∈ L0 := fun w hw n =>
    mem_of_fixed_by_isometric_aut L0 hL0c hp hdense _ (fun τ hτn hτ0 => coeff_of_map _ τ
      (weightedNodalSumPoly_map R y w τ (fun β hβ => (hperm τ hτn hτ0 β hβ).1)
        (fun β hβ => (hperm τ hτn hτ0 β hβ).2) (hw τ hτ0)) n)
  have hmonic : (nodalProductPoly R y).Monic := monic_prod_of_monic _ _ (fun γ _ => monic_X_sub_C _)
  have hdeg : (nodalProductPoly R y).natDegree = R.card := by
    rw [nodalProductPoly, natDegree_prod_of_monic _ _ (fun γ _ => monic_X_sub_C _)]
    simp
  have hFx : (nodalProductPoly R y).eval x = 0 := by rw [← hyx0]; exact eval_nodalProductPoly R y x0 hx0R
  have hW1x : (weightedNodalSumPoly R y (fun _ => 1)).eval x = ∏ γ ∈ R.erase x0, (x - y γ) := by
    have h := W_eval R y (fun _ => 1) x0 hx0R
    rw [hyx0] at h
    rw [h]
    simp only [one_mul]
  have hWx : (weightedNodalSumPoly R y id).eval x = x0 * ∏ γ ∈ R.erase x0, (x - y γ) := by
    have h := W_eval R y id x0 hx0R
    rw [hyx0] at h
    rw [h]
    rfl
  have hder : (nodalProductPoly R y).derivative.eval x = ∏ γ ∈ R.erase x0, (x - y γ) := by
    rw [derivative_nodalProductPoly, hW1x]
  have hDne : ∏ γ ∈ R.erase x0, (x - y γ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro γ hγ h0
    have h := hdist γ hγ
    rw [h0, norm_zero] at h
    exact absurd h (not_le.2 hεpos)
  have hDn : ((p : ℝ) ^ 3)⁻¹ ^ (R.erase x0).card ≤ ‖∏ γ ∈ R.erase x0, (x - y γ)‖ := by
    rw [norm_prod]
    calc ((p : ℝ) ^ 3)⁻¹ ^ (R.erase x0).card = ∏ γ ∈ R.erase x0, ((p : ℝ) ^ 3)⁻¹ :=
          (Finset.prod_const _).symm
      _ ≤ ∏ γ ∈ R.erase x0, ‖x - y γ‖ := Finset.prod_le_prod₀ (fun _ _ => hε0) hdist
  have hxM : x ∈ Subfield.closure ((L0 : Set CC) ∪ {x}) := Subfield.subset_closure (Or.inr rfl)
  have hL0M : ∀ a ∈ L0, a ∈ Subfield.closure ((L0 : Set CC) ∪ {x}) := fun a ha =>
    Subfield.subset_closure (Or.inl ha)
  have hx0M : x0 ∈ Subfield.closure ((L0 : Set CC) ∪ {x}) := by
    have h1 := polynomial_eval_mem_subfield _ _ (fun n => hL0M _ (hinvW id (fun τ _ β _ => rfl) n)) x hxM
    have h2 := polynomial_eval_mem_subfield _ _ (fun n => hL0M _ (hinvW (fun _ => 1)
      (fun τ _ β _ => map_one τ) n)) x hxM
    rw [hWx] at h1
    rw [hW1x] at h2
    rw [← mul_div_cancel_right₀ x0 hDne]
    exact Subfield.div_mem _ h1 h2
  have hLM : Subfield.closure ((L0 : Set CC) ∪ {x0}) = Subfield.closure ((L0 : Set CC) ∪ {x}) := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro z (hz | hz)
      · exact hL0M z hz
      · rw [Set.mem_singleton_iff.1 hz]; exact hx0M
    · rw [Subfield.closure_le]
      rintro z (hz | hz)
      · exact Subfield.subset_closure (Or.inl hz)
      · rw [Set.mem_singleton_iff.1 hz]; exact hxL
  refine ⟨x, nodalProductPoly R y, ⟨hmonic, fun n => ⟨hinvF n, ?_⟩, hFx, ?_, hLM⟩, ?_⟩
  · have hroots' : ∀ a ∈ (nodalProductPoly R y).roots, ‖a‖ = ‖x‖ := by
      intro a ha
      rw [mem_roots hmonic.ne_zero, IsRoot.def, nodalProductPoly, eval_prod, Finset.prod_eq_zero_iff] at ha
      obtain ⟨γ, hγ, h0⟩ := ha
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
      rw [h0]
      exact hyn γ hγ
    have h := (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.norm_coeff_le_of_roots_norm_eq (nodalProductPoly R y) hmonic (IsAlgClosed.splits _) (norm_nonneg x)
      hroots').1 n
    exact h.trans (pow_le_one₀ (norm_nonneg _) hx1)
  · intro q hq0 hqc hqx
    rw [hdeg]
    have hsub : R.image y ⊆ q.roots.toFinset := fun z hz => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hz
      rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def]
      exact hroots q hqc hqx β hβ
    calc R.card = (R.image y).card := (Finset.card_image_of_injOn hyinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := card_roots' q
  · rw [hder, hdeg]
    have hc1 : 1 ≤ R.card := Finset.card_pos.2 ⟨x0, hx0R⟩
    rw [← inv_cube_pow_pred_eq_rpow p R.card hc1, ← Finset.card_erase_of_mem hx0R]
    exact hDn

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
