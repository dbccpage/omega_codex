import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FormsDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.BothWeightsDescent
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.WeilTrace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Filter Topology Matrix

namespace Semilinear
open Polynomial

theorem coeff_zero_sq {q : ℕ} {P : ℤ[X]} (h : IsWeilPolynomial q P) :
    P.coeff 0 ^ 2 = q ^ P.natDegree := by
  have hs := IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))
  have hq : ∀ z ∈ P.aroots ℂ, Complex.normSq z = q := fun z hz => by
    simp [Complex.normSq_eq_norm_sq, h.2 z hz]
  have := congrArg Complex.normSq (hs.coeff_zero_eq_prod_roots_of_monic (h.1.map _))
  rw [map_mul, map_multiset_prod, Multiset.map_congr rfl hq, Multiset.map_const',
    ← hs.natDegree_eq_card_roots, h.1.natDegree_map] at this
  exact Int.cast_injective (α := ℝ) (by simpa [sq] using this)

variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]
  {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]} {ι : AlgebraicClosure K →+* ℂ_[ℓ]}

theorem det_sq (chebotarev : Step.Chebotarev) (density : Step.Density)
    (h : ∀ᶠ v : Place K in cofinite, ∃ P, IsWeilPolynomial v.asIdeal.absNorm P ∧
      FrobeniusPolynomial ρ v P) (σ : GaloisGroup K) :
    (matrixOver ρ ℂ_[ℓ] σ).det ^ 2 = cyclotomic ℓ σ ^ N := by
  have hℓ : ∀ᶠ v : Place K in cofinite, (ℓ : 𝓞 K) ∉ v.asIdeal := by
    have h : Ideal.span {(ℓ : 𝓞 K)} ≠ 0 := by simpa using (Fact.out : ℓ.Prime).ne_zero
    simpa [Ideal.dvd_span_singleton] using Ideal.finite_factors h
  obtain ⟨S, hS, h⟩ := (hℓ.and h).exists_mem
  have hρ : Continuous (matrixOver ρ ℂ_[ℓ]) :=
    (Units.continuous_val.comp ρ.continuous).matrix_map (continuous_algebraMap _ _)
  refine congrFun (Continuous.ext_on (chebotarev K S (density.dirichlet_of_natural K S
    (density.natural K K _ S (density.univ K) (mem_of_superset hS fun _ h _ => h))))
    (hρ.matrix_det.fun_pow 2) (continuous_cyclotomic.fun_pow N) ?_) σ
  rintro σ ⟨v, hv, hσ⟩
  obtain ⟨hv, P, hP, h⟩ := h v hv
  have hχ : (cyclotomicCharacter _ ℓ σ.toRingEquiv : ℤ_[ℓ]) = v.asIdeal.absNorm :=
    Motives.cyclotomicCharacter_frobenius (.refl _) hv hσ
  have hdeg : P.natDegree = N := by
    rw [← hP.1.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← h σ hσ, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  dsimp only
  rw [cyclotomic_apply, hχ, det_eq_sign_charpoly_coeff, matrixOver, charpoly_map, h σ hσ, mul_pow,
    pow_right_comm]
  simpa [hdeg] using congrArg (Int.cast : ℤ → ℂ_[ℓ]) (coeff_zero_sq hP)

theorem exists_matrix (h : hodgeTateForms ρ ι 0 ⊔ hodgeTateForms ρ ι 1 = ⊤) :
    ∃ (A : GL (Fin N) ℂ_[ℓ]) (w : Fin N → ℕ), (∀ i, w i = 0 ∨ w i = 1) ∧ ∀ᶠ g in nearOne ι,
      matrixOver ρ ℂ_[ℓ] g.1.1 * A.val.map g.1.2 =
        A.val * diagonal fun i => cyclotomic ℓ g.1.1 ^ w i := by
  rw [hodgeTateForms, hodgeTateForms, ← Submodule.span_union] at h
  let b := Module.Basis.ofSpan h.ge
  let e := (Pi.basisFun ℂ_[ℓ] (Fin N)).indexEquiv b
  obtain ⟨B, hB⟩ : IsUnit (of fun i => b (e i)) :=
    linearIndependent_rows_iff_isUnit.1 (b.linearIndependent.comp e e.injective)
  have (i : Fin N) : ∃ w : ℕ, (w = 0 ∨ w = 1) ∧ ∀ᶠ g in nearOne ι,
      B.val i ᵥ* matrixOver ρ ℂ_[ℓ] g.1.1 = cyclotomic ℓ g.1.1 ^ w • (g.1.2 ∘ B.val i) := by
    rw [hB]
    obtain hi | hi := Module.Basis.ofSpan_subset h.ge ⟨e i, rfl⟩
    · exact ⟨0, .inl rfl, (Eventually.comap hi _).mono fun g hg => hg _ g.2.1 g.2.2⟩
    · exact ⟨1, .inr rfl, (Eventually.comap hi _).mono fun g hg => hg _ g.2.1 g.2.2⟩
  choose w hw hg using this
  refine ⟨B⁻¹, w, hw, (eventually_all.2 hg).mono fun g hg => ?_⟩
  have : B.val * matrixOver ρ ℂ_[ℓ] g.1.1 =
      diagonal (fun i => cyclotomic ℓ g.1.1 ^ w i) * B.val.map g.1.2 := by
    ext i j
    rw [diagonal_mul]
    exact congrFun (hg i) j
  rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, this]
  exact (GeneralLinearGroup.map g.1.2.toRingHom B).mul_inv_cancel_right _

end Semilinear

open Semilinear in
theorem bothWeights (chebotarev : Step.Chebotarev) (density : Step.Density) : BothWeights := by
  intro K _ _ ℓ N _ ρ ι hN hP h
  obtain ⟨A, w, hw, hA⟩ := exists_matrix h
  have hind := linearIndependent_cols_iff_isUnit.2 A.isUnit
  have hd : A.val.det ≠ 0 := A.det_ne_zero
  have hcol (i : Fin N) : ∀ᶠ g in nearOne ι, matrixOver ρ ℂ_[ℓ] g.1.1 *ᵥ (g.1.2 ∘ A.val.col i) =
      cyclotomic ℓ g.1.1 ^ w i • A.val.col i :=
    hA.mono fun g hg => funext fun j =>
      (congrFun₂ hg j i).trans ((mul_diagonal ..).trans (mul_comm _ _))
  have hdet : ∀ᶠ g in nearOne ι, cyclotomic ℓ g.1.1 ^ N * g.1.2 A.val.det ^ 2 =
      (A.val.det * ∏ i, cyclotomic ℓ g.1.1 ^ w i) ^ 2 := hA.mono fun g hg => by
    rw [← det_diagonal, ← det_mul, ← hg, det_mul, mul_pow, det_sq chebotarev density hP,
      g.1.2.map_det, RingEquiv.mapMatrix_apply]
  have occurs (k : ℕ) (i : Fin N) (y : ℂ_[ℓ]) (hy : y ≠ 0) (h : ∀ᶠ g in nearOne ι,
      g.1.2 y * cyclotomic ℓ g.1.1 ^ w i = cyclotomic ℓ g.1.1 ^ k * y) : hodgeTatePart ρ ι k ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨_, mem_hodgeTatePart ?_, smul_ne_zero hy (hind.ne_zero i)⟩
    filter_upwards [h, hcol i] with g hg hi
    rw [smul_smul, ← hg, mul_smul, ← hi, ← mulVec_smul]
    exact congrArg _ (funext fun j => map_mul g.1.2 y _)
  refine ⟨top_unique ?_, fun h0 => ?_, fun h1 => ?_⟩
  · rw [← hind.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain hi | hi := hw i
    · exact Submodule.mem_sup_left (hi ▸ mem_hodgeTatePart (hcol i))
    · exact Submodule.mem_sup_right (hi ▸ mem_hodgeTatePart (hcol i))
  · have hw (i) := (hw i).resolve_left fun hi => occurs 0 i 1 one_ne_zero (by simp [hi]) h0
    obtain ⟨y, hy, h⟩ := exists_period hN (pow_ne_zero 2 hd) <| hdet.mono fun g hg => by
      refine mul_left_cancel₀ (pow_ne_zero N (cyclotomic_ne_zero (ℓ := ℓ) g.1.1)) ?_
      simp only [map_pow, hg, hw, Fin.prod_const]
      ring
    exact occurs 0 ⟨0, hN.bot_lt⟩ y⁻¹ (inv_ne_zero hy) (h.mono fun g hg => by simp [hg, hw]) h0
  · have hw (i) := (hw i).resolve_right fun hi => occurs 1 i 1 one_ne_zero (by simp [hi]) h1
    obtain ⟨y, hy, h⟩ := exists_period hN (inv_ne_zero (pow_ne_zero 2 hd)) <| hdet.mono fun g hg => by
      simp only [hw, pow_zero, Finset.prod_const_one, mul_one] at hg
      rw [map_inv₀, map_pow, ← hg, mul_inv, mul_inv_cancel_left₀ (by simp)]
    exact occurs 1 ⟨0, hN.bot_lt⟩ y hy (h.mono fun g hg => by simp [hg, hw]) h1

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
