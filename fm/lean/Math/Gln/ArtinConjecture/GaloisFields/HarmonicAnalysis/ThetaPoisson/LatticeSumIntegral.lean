import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.MonomialSummand
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Complex
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J]

lemma monomial_eval_smul (d : J →₀ ℕ) (c : ℂ) (v : J → ℂ) : mo d (c • v) = c ^ (∑ j ∈ d.support, d j) * mo d v := by
  simp only [mo, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma herm_csmul (M : Matrix J J ℂ) (u : ℂ) (l : J → ℂ) :
    ArtinSoluble.Z.K.herm M (u • l) (u • l) = (u * star u) * ArtinSoluble.Z.K.herm M l l := by
  simp only [ArtinSoluble.Z.K.herm, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma rot_pres (u : ℂ) (hu : ‖u‖ = 1) : MeasurePreserving (fun l : J → ℂ => u • l) := by
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  let f : (J → ℂ) →ₗ[ℝ] (J → ℂ) := (u • LinearMap.id : (J → ℂ) →ₗ[ℂ] (J → ℂ)).restrictScalars ℝ
  have hdet : LinearMap.det f = 1 := by
    simp only [f, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one,
      Module.finrank_fintype_fun_eq_card, map_pow, Algebra.norm_complex_eq]
    simp [Complex.normSq_eq_norm_sq, hu]
  refine ⟨(continuous_const_smul u).measurable, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (J → ℂ))) (f := f)
    (by rw [hdet]; exact one_ne_zero)
  rw [hdet] at this
  have h2 : Measure.map (u • id) (volume : Measure (J → ℂ)) = volume := by simpa [f] using this
  exact h2

theorem int_zero [Nonempty J] (d : J →₀ ℕ) (hd : d ≠ 0) (H : J → J → ℂ) (r : ℝ) :
    ∫ l : J → ℂ, ga d H r l = 0 := by
  set D := ∑ j ∈ d.support, d j
  have D0 : D ≠ 0 := by
    intro h
    apply hd
    ext j
    by_contra hj
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    have : j ∈ d.support := Finsupp.mem_support_iff.2 hj
    have := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) this
    omega
  set w : ℂ := cexp (-(↑Real.pi * I / D))
  set u : ℂ := star w
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hu : ‖u‖ = 1 := by simp [u, hw]
  have wD : w ^ D = -1 := by
    have h : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D0
    rw [← Complex.exp_nat_mul, mul_neg, mul_div_assoc', mul_div_cancel_left₀ _ h, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have uu : u * star u = 1 := by
    rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have key : ∀ l : J → ℂ, ga d H r (u • l) = -ga d H r l := by
    intro l
    rw [ga, ga, star_smul, monomial_eval_smul, herm_csmul, uu, one_mul]
    simp only [u, star_star]
    rw [show (∑ j ∈ d.support, d j) = D from rfl, wD]
    ring
  have u0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have e := (rot_pres u hu).integral_comp ((Homeomorph.smulOfNeZero u u0).measurableEmbedding) (ga d H r)
  simp only [key, integral_neg] at e
  have : (2 : ℂ) * ∫ l : J → ℂ, ga d H r l = 0 := by linear_combination -e
  simpa using this

def MonomialPoisson : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (Λ : Submodule ℤ (J → ℂ))
  [DiscreteTopology Λ] [IsZLattice ℝ Λ] (x : J → ℂ) (d : J →₀ ℕ) (C : Set (J → J → ℂ)), C ⊆ ArtinGalois.Z.Dom J →
  IsCompact C → ∃ κ : ℂ, ∀ M : ℕ, ∃ c : ℝ, ∀ H ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ‖(∑' y : Λ, ga d H r (x + y)) - κ * ∫ l : J → ℂ, ga d H r l‖ ≤ c * r ^ M

theorem monoDec (hP : MonomialPoisson) : MonoDec := by
  intro J _ _ _ Λ _ _ x d hd C hC hCc M
  obtain ⟨κ, hκ⟩ := hP J Λ x d C hC hCc
  obtain ⟨c, hc⟩ := hκ M
  refine ⟨c, fun H hH r r0 r1 => ?_⟩
  have := hc H hH r r0 r1
  rwa [int_zero d hd H r, mul_zero, sub_zero] at this
end ArtinGaloisProofs.ThetaPoissonAsymptotics
