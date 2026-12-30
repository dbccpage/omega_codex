import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.Centres
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.FlatSection
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.Sections

set_option autoImplicit false

open Filter MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Cut

open MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LU.S
open scoped MumfordTateTateForms.LU

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p δ : ℕ} [Fact p.Prime] [Fact l.Prime]
  {Φ : Raw K₀ n g} {io : ℂ →+* ℂ_[p]} {z : Fin n → ℂ} {x : Fin n → ℂ_[p]} {φ : RegK Φ K →+* ℂ_[p]}

theorem IsEvaluation.exists_polynomials (h : IsEvaluation io z x φ) (hΦ : MumfordTateTateForms.LG.Std Φ K l)
    (hζ : ee (1 / (16 * l)) ∈ K) {d j : ℕ} (hj : 0 < j) (B : ℕ) (E : Set (Fin n))
    (hd : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d)
    (halg : ∀ f, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (φ f)) (e : TensorCoordinates₂ g δ ℤ)
    (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x))) (he : ∀ s, Φ.deRhamFormOfTensor e s z ∈ K)
    (hU : (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p]
      ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x))))) :
    ∃ (J : Type) (_ : Fintype J) (m a : ℕ) (c : J → ℂ_[p]),
      Fintype.card J ≤ j ^ d * Module.finrank (Φ.Kx io K z x) U ∧ (∀ u, c u ∈ closure (io '' K)) ∧
      ∀ᶠ κ : ℕ in atTop, ∀ M, a * (M + 1) * Nat.log 2 (M + 2) ≤ κ ^ B →
        ∃ w : Fin m → MvPolynomial (Fin n) ℂ_[p], SmallQuotients φ (a * κ ^ B) w ∧
          ∀ s, ∃ (S : J → MvPolynomial (Fin n ⊕ Fin m) ℤ) (T : MvPolynomial (Fin n) ℂ_[p]),
            (∀ u, Low (κ ^ 5) (S u)) ∧ Shows j x w E (∑ u, c u • zi _ (S u)) T ∧
            ∀ β : Fin n →₀ ℕ, β.degree < M → T.coeff β =
              Φ.val io z x (MumfordTateTateForms.LG.ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e s τ)) /
                (∏ i, (β i).factorial : ℕ) := by
  rw [← flatSection_eq_deRham] at he hU ⊢
  obtain ⟨Γ, _, G, y, c, a₁, hy, hc, htaylor⟩ := h.exists_taylor hΦ hζ _ U he hU
  obtain ⟨r, hr, t, hroot⟩ := exists_coordinates_simple_root x hd
  choose P hP hP' using fun b => hroot _ (halg (G b))
  let D (b : Γ) : RegK Φ K := evalAt (P b).derivative (fun i => G (y (t i))) (G b)
  have hD (b : Γ) : φ (D b) ≠ 0 := by simpa only [D, map_evalAt, hy] using hP' b
  obtain ⟨a₂, descentField1⟩ := exists_smallQuotients_cen hΦ φ B G D hD
  let ε := Fintype.equivFin (MumfordTateTateForms.LU.S.Ax Γ (Fin n) B)
  refine ⟨Fin (Module.finrank (Φ.Kx io K z x) U) × (Fin r → Fin j), inferInstance,
    Fintype.card (MumfordTateTateForms.LU.S.Ax Γ (Fin n) B), 2 + a₁ + a₂,
    fun u => c u.1 * ∏ i, x (t i) ^ (u.2 i : ℕ), ?_, fun u => mem_padicClosureField.1 <|
      mul_mem (hc _) (prod_mem fun i _ => pow_mem (mem_padicClosureField.2 (h.point.2.2.1.1 _)) _), ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact (mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hj hr))
  filter_upwards [eventually_exists_sections j ε (fun b => φ (G b)) (fun b => (φ (D b))⁻¹) y
    (fun i => y (t i)) P E (by simpa only [hy] using hP)
    (fun b => by rw [← map_evalAt]; exact inv_mul_cancel₀ (hD b)), eventually_gt_atTop 0]
    with κ hsec hκ M hM
  rw [mul_assoc, add_mul _ a₂, add_mul 2] at hM
  have hfact : M.factorial ≤ 2 ^ κ ^ B :=
    (factorial_le_two_pow_succ_mul_log M).trans (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨_, ((descentField1 κ _ hκ M.factorial_ne_zero hfact).comp ε.symm).mono hΦ
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun s => ?_⟩
  obtain ⟨F, hF, hcoeff⟩ := htaylor M s
  choose S hS hshows using fun u => hsec _ (F u) (Nat.cast_ne_zero.2 M.factorial_ne_zero) hfact
    (low_of_le₂ (hF u) (by omega))
  refine ⟨fun u => S u.1 u.2, _, fun u => hS _ _, ?_, hcoeff⟩
  simpa only [hy, Fintype.sum_prod_type, mul_smul, Finset.smul_sum] using shows_sum c hshows

end MainClauses.AnabelianReciprocity.ProP.Bound.Cut
