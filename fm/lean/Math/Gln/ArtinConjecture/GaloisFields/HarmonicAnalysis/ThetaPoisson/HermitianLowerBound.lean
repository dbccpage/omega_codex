import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J]

lemma herm_conj (H : J → J → ℂ) (l : J → ℂ) :
    l ⬝ᵥ ((Matrix.of H)ᴴ *ᵥ star l) = star (ArtinSoluble.Z.K.herm (Matrix.of H) l l) := by
  simp only [ArtinSoluble.Z.K.herm, dotProduct, mulVec, conjTranspose_apply, of_apply, star_sum, star_mul',
    Pi.star_apply, star_star, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma herm_re_pos (H : J → J → ℂ) (hH : H ∈ ArtinGalois.Z.Dom J) (l : J → ℂ) (hl : l ≠ 0) :
    0 < (ArtinSoluble.Z.K.herm (Matrix.of H) l l).re := by
  have h := Matrix.PosDef.dotProduct_mulVec_pos (show (Matrix.of H + (Matrix.of H)ᴴ).PosDef from hH)
    (x := star l) (by simpa using hl)
  rw [star_star, add_mulVec, dotProduct_add, herm_conj] at h
  have h2 : ArtinSoluble.Z.K.herm (Matrix.of H) l l = l ⬝ᵥ (Matrix.of H *ᵥ star l) := rfl
  rw [← h2] at h
  have := (Complex.pos_iff.1 h).1
  simp only [add_re, star_def, conj_re] at this
  linarith

lemma herm_cont : Continuous fun p : (J → J → ℂ) × (J → ℂ) => (ArtinSoluble.Z.K.herm (Matrix.of p.1) p.2 p.2).re := by
  simp only [ArtinSoluble.Z.K.herm, dotProduct, mulVec, of_apply, Pi.star_apply]
  fun_prop

lemma herm_smul (M : Matrix J J ℂ) (t : ℝ) (u : J → ℂ) :
    ArtinSoluble.Z.K.herm M (t • u) (t • u) = ((t * t : ℝ) : ℂ) * ArtinSoluble.Z.K.herm M u u := by
  simp only [ArtinSoluble.Z.K.herm, star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.real_smul, ofReal_mul]
  ring

lemma herm_lower [Nonempty J] (C : Set (J → J → ℂ)) (hC : C ⊆ ArtinGalois.Z.Dom J) (hCc : IsCompact C) :
    ∃ c > 0, ∀ H ∈ C, ∀ l : J → ℂ, c * ‖l‖ ^ 2 ≤ (ArtinSoluble.Z.K.herm (Matrix.of H) l l).re := by
  set S := C ×ˢ Metric.sphere (0 : J → ℂ) 1
  have hS : IsCompact S := hCc.prod (isCompact_sphere _ _)
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun H hH l => ?_⟩
    exfalso
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : J → ℂ)) (r := 1)).2 zero_le_one
    have : (H, u) ∈ S := ⟨hH, hu⟩
    rw [he] at this
    exact this
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne herm_cont.continuousOn
  have p0 : p.2 ≠ 0 := by
    intro h
    have := hp.2
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this
  refine ⟨_, herm_re_pos p.1 (hC hp.1) p.2 p0, fun H hH l => ?_⟩
  rcases eq_or_ne l 0 with rfl | hl
  · simp [ArtinSoluble.Z.K.herm]
  have n0 : 0 < ‖l‖ := norm_pos_iff.2 hl
  set u : J → ℂ := ‖l‖⁻¹ • l
  have hu : u ∈ Metric.sphere (0 : J → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 n0.le), inv_mul_cancel₀ n0.ne']
  have hl' : l = ‖l‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have hm := hmin (show (H, u) ∈ S from ⟨hH, hu⟩)
  have hm' : (ArtinSoluble.Z.K.herm (Matrix.of p.1) p.2 p.2).re ≤ (ArtinSoluble.Z.K.herm (Matrix.of H) u u).re := hm
  have hun : ‖u‖ = 1 := by simpa using hu
  rw [hl', herm_smul, re_ofReal_mul, norm_smul, norm_norm, hun, mul_one]
  nlinarith [sq_nonneg ‖l‖]
end ArtinGaloisProofs.ThetaPoissonAsymptotics
