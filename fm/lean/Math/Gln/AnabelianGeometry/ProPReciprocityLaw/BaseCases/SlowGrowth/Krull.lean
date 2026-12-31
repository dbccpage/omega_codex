import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Norms
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Saturation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open MvPolynomial MumfordTateTateForms.LG Comparison

namespace Krull

theorem exists_isHomogeneous {R K κ : Type} [CommRing R] [Field K] (ψ : R →+* K)
    {L : MvPolynomial κ R} (hL : L.IsHomogeneous 1) (P : MvPolynomial κ R) :
    ∃ (e : ℕ) (H : MvPolynomial κ R), H.IsHomogeneous e ∧ ∀ v, eval₂ ψ v L ≠ 0 →
      eval₂ ψ v H = eval₂ ψ v L ^ e * eval₂ ψ (fun i => v i / eval₂ ψ v L) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, isHomogeneous_C _ _, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨e, H, hH, h⟩ := hP
    obtain ⟨e', H', hH', h'⟩ := hQ
    refine ⟨e + e', H * L ^ e' + L ^ e * H',
      (hH.mul (by simpa using hL.pow e')).add (.mul (by simpa using hL.pow e) hH'), fun v hv => ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, h v hv, h' v hv]
    ring
  | mul_X P i hP =>
    obtain ⟨e, H, hH, h⟩ := hP
    refine ⟨e + 1, H * X i, hH.mul (isHomogeneous_X _ _), fun v hv => ?_⟩
    simp only [eval₂_mul, eval₂_X, h v hv, pow_succ]
    field_simp

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  {𝓖 : Filter (Fin g → ℂ)} {M : ℝ} {P : MvPolynomial Φ.ι ℂ}

theorem ratio_origin (G : IsGoodFibre Φ ι r y Z) (i : Φ.ι) : ratio Φ r y i 0 = Φ.θ i y 0 := by
  simp [ratio, G.form_zero]

theorem eventually_norm_eval_le (G : IsGoodFibre Φ ι r y Z) (h𝓖 : IsGenericFilter Φ ι y 𝓖)
    (hP : ∀ d, ‖ι (P.coeff d)‖ ≤ M) : ∀ᶠ u in 𝓖, ‖ι (eval (fun i => ratio Φ r y i u) P)‖ ≤ M := by
  filter_upwards [eventually_norm_form G h𝓖] with u hu
  have h (i) : ratio Φ r y i u ∈ integralAt ι := by
    rw [mem_integralAt, ratio, map_div₀, norm_div, hu, div_le_one (thetaNorm_pos G u)]
    exact norm_theta_le i u
  rw [eval_eq', map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hP 0))
    fun d _ => ?_
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (mem_integralAt.1 (prod_mem fun i _ => pow_mem (h i) _))).trans (hP d)

theorem eventually_norm_eval_eq_one (G : IsGoodFibre Φ ι r y Z) (h𝓖 : IsGenericFilter Φ ι y 𝓖)
    (hP : ∀ d, ‖ι (P.coeff d)‖ ≤ 1) (h1 : eval (fun i => Φ.θ i y 0) P = 1) :
    ∀ᶠ u in 𝓖, ‖ι (eval (fun i => ratio Φ r y i u) P)‖ = 1 := by
  obtain ⟨Q, hQ⟩ := exists_map_subtype (P := P) fun d _ => mem_integralAt.2 (hP d)
  let L : MvPolynomial Φ.ι (integralAt ι) :=
    ∑ i, C ⟨r none i, mem_integralAt.2 (G.norm_const_le_one _)⟩ * X i
  have hL (u) : eval₂ (integralAt ι).subtype (fun i => Φ.θ i y u) L = form Φ r y none u := by
    simp [L, form]
  obtain ⟨e, H, hH, h⟩ := exists_isHomogeneous (integralAt ι).subtype (L := L)
    (.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _) Q
  have key (u) (hu : form Φ r y none u ≠ 0) : LevelRing.frm Φ y (H.map (integralAt ι).subtype) u =
      form Φ r y none u ^ e * eval (fun i => ratio Φ r y i u) P := by
    rw [LevelRing.frm, ← hQ, eval_map, eval_map, h _ (by rwa [hL]), hL]
    rfl
  filter_upwards [eventually_norm_form G h𝓖, eventually_form_ne_zero G h𝓖,
    h𝓖.norm_eq _ e (hH.map (integralAt ι).subtype)
      (fun d => by rw [coeff_map]; exact mem_integralAt.1 (H.coeff d).2)
      (by simp [key 0, G.form_zero, ratio_origin G, h1])] with u hu hne he
  rwa [key u hne, map_mul, norm_mul, map_pow, norm_pow, hu,
    mul_eq_left₀ (pow_pos (thetaNorm_pos G u) e).ne'] at he

theorem IsLocalQuotient.eventually_norm_eq {N D : MvPolynomial Φ.ι ℂ}
    (h : IsLocalQuotient Φ ι r y M P N D) (G : IsGoodFibre Φ ι r y Z)
    (h𝓖 : IsGenericFilter Φ ι y 𝓖) : ∀ᶠ u in 𝓖,
      ‖ι (eval (fun i => ratio Φ r y i u) P)‖ = ‖ι (eval (fun i => ratio Φ r y i u) N)‖ := by
  filter_upwards [eventually_form_ne_zero G h𝓖,
    eventually_norm_eval_eq_one G h𝓖 h.norm_den h.den_origin] with u hu hD
  rw [← h.mul_eq u hu, map_mul, norm_mul, hD, one_mul]

end Krull

open Krull in
theorem gaussNormBound (p : ℕ) [Fact p.Prime] : GaussNormBound p := by
  intro K₀ n g Φ ι r y Z G F U 𝓖 P hF h𝓖
  refine ⟨fun M hM => ?_, fun hM h1 => ?_⟩
  · obtain ⟨N, D, h⟩ := exists_isLocalQuotient G hF hM
    filter_upwards [h.eventually_norm_eq G h𝓖, eventually_norm_eval_le G h𝓖 h.norm_num] with u e hN
    exact e.trans_le hN
  · obtain ⟨N, D, h⟩ := exists_isLocalQuotient G hF hM
    have hP : eval (fun i => Φ.θ i y 0) P = 1 := by
      simpa [ratio_origin G] using
        (G.hasExpansion_eval (hF.hasExpansion_ratio G) P).constantCoeff_eq.symm.trans h1
    have hN : eval (fun i => Φ.θ i y 0) N = 1 := by
      simpa [ratio_origin G, h.den_origin, hP] using (h.mul_eq 0 (by simp [G.form_zero])).symm
    filter_upwards [h.eventually_norm_eq G h𝓖, eventually_norm_eval_eq_one G h𝓖 h.norm_num hN]
      with u e hN
    exact e.trans hN

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
