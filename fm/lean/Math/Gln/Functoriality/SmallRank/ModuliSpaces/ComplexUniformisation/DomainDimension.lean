import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.Topology.EuclideanSpace.ConvexCell
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace NegativeRealPartHermitian
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
abbrev negRe (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := -(A + Aᴴ)
theorem negRe_herm (A : Matrix (Fin 2) (Fin 2) ℂ) : (negRe A).IsHermitian := by
  simp [negRe, IsHermitian, conjTranspose_add, add_comm]
theorem pos_of_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (x : Fin 2 → ℂ)
    (h : 0 < (star x ⬝ᵥ M *ᵥ x).re) : 0 < star x ⬝ᵥ M *ᵥ x := by
  have := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.pos_iff]
  exact ⟨h, by simpa using this.symm⟩
theorem open_negRe : IsOpen {A : Matrix (Fin 2) (Fin 2) ℂ | (negRe A).PosDef} := by
  rw [isOpen_iff_eventually]
  intro A₀ hA
  have hc : Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) => (star p.2 ⬝ᵥ (negRe p.1) *ᵥ p.2).re := by
    refine Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd) ?_)
    exact Continuous.matrix_mulVec (((continuous_fst.add continuous_fst.matrix_conjTranspose)).neg) continuous_snd
  have hK : IsCompact (Metric.sphere (0 : Fin 2 → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := A₀)
    (P := fun A x => 0 < (star x ⬝ᵥ (negRe A) *ᵥ x).re) fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < (star x ⬝ᵥ (negRe A₀) *ᵥ x).re := (Complex.pos_iff.1 (hA.dotProduct_mulVec_pos hx0)).1
    exact (hc.tendsto (A₀, x)).eventually (lt_mem_nhds h0)
  filter_upwards [h1] with A hA'
  refine PosDef.of_dotProduct_mulVec_pos (negRe_herm A) fun x hx => pos_of_re (negRe_herm A) x ?_
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 := hA' (((‖x‖ : ℂ)⁻¹) • x) (by
    simp [norm_smul, hr])
  have e : star (((‖x‖ : ℂ)⁻¹) • x) ⬝ᵥ (negRe A) *ᵥ (((‖x‖ : ℂ)⁻¹) • x) =
      (((‖x‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ (negRe A) *ᵥ x) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [smul_eq_mul, ← mul_assoc]
    left
    field_simp
  rw [e, Complex.re_ofReal_mul] at h2
  exact (pos_iff_pos_of_mul_pos h2).1 (by positivity)
def hermitianDomainSet₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Set (UniformisedCompactification.PlacewiseMatrixTwo F) := {ζ | UniformisedCompactification.InDom ζ}
theorem isOpen_hermitianDomainSet₂ : IsOpen (hermitianDomainSet₂ F) := by
  have : hermitianDomainSet₂ F = ⋂ w, (fun ζ : UniformisedCompactification.PlacewiseMatrixTwo F => ζ w) ⁻¹' {A | (negRe A).PosDef} := by
    ext ζ
    simp [hermitianDomainSet₂, UniformisedCompactification.InDom, negRe]
  rw [this]
  exact isOpen_iInter_of_finite fun w => open_negRe.preimage (continuous_apply w)
theorem convex_hermitianDomainSet₂ : Convex ℝ (hermitianDomainSet₂ F) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ w => ?_
  have e : -((a • x + b • y) w + ((a • x + b • y) w)ᴴ) = ((a : ℂ) • negRe (x w)) + ((b : ℂ) • negRe (y w)) := by
    ext i j
    simp [negRe, conjTranspose_apply]
    ring
  rw [e]
  exact ((hx w).smul (by exact_mod_cast ha)).add ((hy w).smul (by exact_mod_cast hb))
theorem hermitianDomainSet_nonempty₂ : (hermitianDomainSet₂ F).Nonempty := by
  refine ⟨fun _ => -1, fun w => ?_⟩
  have e : -((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = (2 : ℂ) • 1 := by
    rw [conjTranspose_neg, conjTranspose_one, two_smul]
    abel
  rw [e]
  exact PosDef.one.smul (by norm_num)
theorem finrank_eq : Module.finrank ℚ F = 2 * Fintype.card (InfinitePlace F) := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank F
  have h0 := IsTotallyComplex.nrRealPlaces_eq_zero F
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
  omega
theorem finrank_mat : Module.finrank ℝ (UniformisedCompactification.PlacewiseMatrixTwo F) = 2 * (2 * Module.finrank ℚ F) := by
  rw [finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, Complex.finrank_real_complex]
  ring
theorem dom_cell (F : Type) [Field F] [NumberField F] [IsCMField F] :
    Nonempty ({ζ : UniformisedCompactification.PlacewiseMatrixTwo F // UniformisedCompactification.InDom ζ} ≃ₜ (Fin (2 * (2 * Module.finrank ℚ F)) → ℝ)) := by
  obtain ⟨h⟩ := UniformisedCohomology.convexCell (UniformisedCompactification.PlacewiseMatrixTwo F) (hermitianDomainSet₂ F) isOpen_hermitianDomainSet₂ convex_hermitianDomainSet₂ hermitianDomainSet_nonempty₂
  rw [finrank_mat] at h
  exact ⟨h⟩
theorem star_eq_conj (x : F) : star x = IsCMField.complexConj F x := rfl
theorem star_neg_of_sq {d : ℕ} {δ : F} (h0 : 0 < d) (h : δ ^ 2 = -(d : F)) : star δ = -δ := by
  have hs : (star δ) ^ 2 = -(d : F) := by
    rw [star_eq_conj, ← map_pow, h, map_neg, map_natCast]
  have e : (star δ - δ) * (star δ + δ) = 0 := by
    linear_combination hs - h
  rcases mul_eq_zero.1 e with e | e
  · obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have e1 : φ δ = (starRingEnd ℂ) (φ δ) := by
      have := IsCMField.complexEmbedding_complexConj F φ δ
      rw [← star_eq_conj, sub_eq_zero.1 e] at this
      simpa using this
    have e2 : (φ δ) ^ 2 = -(d : ℂ) := by
      rw [← map_pow, h, map_neg, map_natCast]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ δ = r := ⟨_, (Complex.conj_eq_iff_real.1 e1.symm).choose_spec⟩
    rw [hr] at e2
    have e3 : r ^ 2 = -(d : ℝ) := by exact_mod_cast e2
    have : (0 : ℝ) < d := by exact_mod_cast h0
    nlinarith [sq_nonneg r]
  · exact eq_neg_of_add_eq_zero_left e
theorem exists_trace_one_norm_int (h : HasImagQuadraticSplitAtTwo F) : ∃ a : 𝓞 F, (a : F) + star (a : F) = 1 ∧ ∃ m : ℤ, (a : F) * star (a : F) = m := by
  obtain ⟨d, δ, hd, hδ⟩ := h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d + 1 = 4 * m := ⟨(d + 1) / 4, by omega⟩
  have hs := star_neg_of_sq (by omega) hδ
  have hmF : (d : F) + 1 = 4 * m := by exact_mod_cast hm
  have hsa : star ((1 + δ) / 2 : F) = (1 - δ) / 2 := by
    rw [star_eq_conj, map_div₀, map_add, map_one, map_ofNat, ← star_eq_conj, hs]
    ring
  have hq : ((1 + δ) / 2 : F) ^ 2 - (1 + δ) / 2 + m = 0 := by
    linear_combination (1 / 4 : F) * hδ + (-1 / 4 : F) * hmF
  have hi : IsIntegral ℤ ((1 + δ) / 2 : F) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (m : ℤ), by monicity!, ?_⟩
    simpa using hq
  refine ⟨⟨_, hi⟩, ?_, m, ?_⟩
  · show (1 + δ) / 2 + star ((1 + δ) / 2 : F) = 1
    rw [hsa]
    ring
  · show (1 + δ) / 2 * star ((1 + δ) / 2 : F) = ((m : ℤ) : F)
    rw [hsa]
    push_cast
    linear_combination (-1 / 4 : F) * hδ + (1 / 4 : F) * hmF
end NegativeRealPartHermitian
end MiddleDegreeVanishing
