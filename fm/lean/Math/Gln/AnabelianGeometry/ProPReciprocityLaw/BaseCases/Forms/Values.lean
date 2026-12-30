import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.LevelOne

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open Function.Periodic (qParam)
open ModularForm (E₄ E₆ discriminant)
open EisensteinSeries (E2)
open Derivative

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Forms

variable {R : Subring ℂ} {k : ℤ} {f : ℍ → ℂ} {τ : ℍ} {c : ℂ}

theorem value_mem_of_mem_isobaric (hf : f ∈ isobaric R k) (h4 : c ^ 4 * E₄ τ ∈ R)
    (h6 : c ^ 6 * E₆ τ ∈ R) : c ^ k * f τ ∈ R := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, h, rfl⟩ := hf
    convert mul_mem (pow_mem h4 a) (pow_mem h6 b) using 1
    rw [show k = (4 * a + 6 * b : ℕ) by omega, zpow_natCast]
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  | zero => simp
  | add f g _ _ hf hg => simpa [mul_add] using add_mem hf hg
  | smul r f _ hf => exact mul_left_comm (r : ℂ) (c ^ k) (f τ) ▸ mul_mem r.2 hf

theorem esymm_mem_isobaric (hR : IsCoefficientRing R) (hf : IsFormOver R k f) (n : ℕ) :
    ∑ t ∈ hf.finite.toFinset.powersetCard n, ∏ g ∈ t, g ∈ isobaric R (k * n) := by
  refine mem_isobaric hR (.sum fun t ht => .prod fun g hg => ?_) fun γ => ?_
  · obtain ⟨γ, rfl⟩ := hf.finite.mem_toFinset.mp ((Finset.mem_powersetCard.mp ht).1 hg)
    exact hf.fourier γ
  let e : (ℍ → ℂ) ↪ (ℍ → ℂ) := ⟨(· ∣[k] γ), Function.LeftInverse.injective (g := (· ∣[k] γ⁻¹)) fun g => by
    simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]⟩
  have he : hf.finite.toFinset.map e = hf.finite.toFinset := Finset.map_eq_of_subset fun g hg => by
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨δ, rfl⟩ := hf.finite.mem_toFinset.mp hg'
    exact hf.finite.mem_toFinset.mpr ⟨δ * γ, SlashAction.slash_mul _ _ _ _⟩
  conv_rhs => rw [← he, Finset.powersetCard_map, Finset.sum_map]
  rw [SlashAction.sum_slash]
  refine Finset.sum_congr rfl fun t ht => Eq.trans ?_ (Finset.prod_map t e fun g => g).symm
  rw [← (Finset.mem_powersetCard.mp ht).2, ModularForm.SL_slash, ModularForm.prod_slash]
  simp [e, ModularForm.SL_slash]

theorem value_mem (hR : IsCoefficientRing R) (hf : IsFormOver R k f) (h4 : c ^ 4 * E₄ τ ∈ R)
    (h6 : c ^ 6 * E₆ τ ∈ R) : c ^ k * f τ ∈ R := by
  let P : Polynomial ℂ := ∏ g ∈ hf.finite.toFinset, (.X + .C (c ^ k * g τ))
  have hP : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
  have hcoeff (n : ℕ) : P.coeff n ∈ R := by
    rcases le_or_gt n hf.finite.toFinset.card with hn | hn
    · convert value_mem_of_mem_isobaric (esymm_mem_isobaric hR hf (hf.finite.toFinset.card - n)) h4 h6
        using 1
      rw [Finset.prod_X_add_C_coeff _ _ hn, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2, zpow_mul,
        zpow_natCast, Finset.prod_apply]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      · exact zero_mem _
      · refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
        simpa only [Polynomial.natDegree_X_add_C, ← Finset.card_eq_sum_ones] using hn
  obtain ⟨Q, hQ, -, hQ1⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap R ℂ)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hcoeff n⟩, rfl⟩) hP
  refine neg_mem_iff.mp (hR.closed _ ⟨Q, hQ1, ?_⟩)
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (i := f) (hf.finite.mem_toFinset.mpr ⟨1, SlashAction.slash_one _ _⟩) (by simp)

theorem hasFourierSeriesOver_E2 (R : Subring ℂ) : HasFourierSeriesOver R E2 := by
  refine ⟨1, fun m => if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m, one_ne_zero, by simp,
    fun n => ?_, fun τ => by simpa [qParam] using EisensteinSeries.hasSum_qExpansion_E2 τ⟩
  dsimp only
  split_ifs
  exacts [one_mem _, mul_mem (neg_mem (ofNat_mem _ _)) (natCast_mem _ _)]

theorem hasFourierSeriesOver_deriv (hf : HasFourierSeriesOver R f) : HasFourierSeriesOver R (D f) := by
  rw [hasFourierSeriesOver_iff] at *
  obtain ⟨M, p, h0, hM, hp, hf⟩ := hf
  exact ⟨M, _, h0, hM, fun n => by simpa using mul_mem (mul_mem (natCast_mem _ n) hM) (hp n),
    hf.derivative⟩

theorem isFormOver_serreDerivative (hR : IsCoefficientRing R) (hf : IsFormOver R k f) :
    IsFormOver R (k + 2) (serreDerivative k f) := by
  constructor <;> simp only [serreDerivative_slash_equivariant hf.mdifferentiable]
  · rw [Set.range_comp' (serreDerivative k)]
    exact hf.finite.image _
  · exact fun γ => (hasFourierSeriesOver_deriv (hf.fourier γ)).sub (((hasFourierSeriesOver_E2 R).smul
      (mul_mem (intCast_mem R k) (inv_twelve_mem hR))).mul (hf.fourier γ))

inductive IsQuasimodular (R : Subring ℂ) : (ℍ → ℂ) → Prop
  | form {k : ℤ} {f : ℍ → ℂ} : IsFormOver R k f → IsQuasimodular R f
  | two : IsQuasimodular R E2
  | add {f g : ℍ → ℂ} : IsQuasimodular R f → IsQuasimodular R g → IsQuasimodular R (f + g)
  | mul {f g : ℍ → ℂ} : IsQuasimodular R f → IsQuasimodular R g → IsQuasimodular R (f * g)

namespace IsQuasimodular

theorem smul (hf : IsQuasimodular R f) (hc : c ∈ R) : IsQuasimodular R (c • f) :=
  (form (.const hc)).mul hf

theorem sub {g : ℍ → ℂ} (hf : IsQuasimodular R f) (hg : IsQuasimodular R g) :
    IsQuasimodular R (f - g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (neg_mem R.one_mem))

theorem hasFourierSeriesOver (hf : IsQuasimodular R f) : HasFourierSeriesOver R f := by
  induction hf with
  | form hf => exact hf.hasFourierSeriesOver
  | two => exact hasFourierSeriesOver_E2 R
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

theorem mdifferentiable (hf : IsQuasimodular R f) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  hf.hasFourierSeriesOver.mdifferentiable

theorem deriv (hf : IsQuasimodular R f) (hR : IsCoefficientRing R) : IsQuasimodular R (D f) := by
  induction hf with
  | @form k f hf =>
    convert (form (isFormOver_serreDerivative hR hf)).add
      ((two.smul (mul_mem (intCast_mem R k) (inv_twelve_mem hR))).mul (form hf)) using 1
    ext τ
    exact (sub_add_cancel _ _).symm
  | two =>
    rw [normalizedDerivOfComplex_E₂, sq]
    exact ((two.mul two).sub (form (isFormOver_E₄ R))).smul (inv_twelve_mem hR)
  | add hf hg hf' hg' =>
    rw [normalizedDerivOfComplex_add _ _ hf.mdifferentiable hg.mdifferentiable]
    exact hf'.add hg'
  | mul hf hg hf' hg' =>
    rw [normalizedDerivOfComplex_mul _ _ hf.mdifferentiable hg.mdifferentiable]
    exact (hf'.mul hg).add (hf.mul hg')

theorem iterate (hf : IsQuasimodular R f) (hR : IsCoefficientRing R) (n : ℕ) :
    IsQuasimodular R (D^[n] f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (hf.deriv hR)

theorem value_mem (hf : IsQuasimodular R f) (hR : IsCoefficientRing R) (h2 : E2 τ ∈ R) (h4 : E₄ τ ∈ R)
    (h6 : E₆ τ ∈ R) : f τ ∈ R := by
  induction hf with
  | form hf => simpa using Forms.value_mem (c := 1) (τ := τ) hR hf (by simpa) (by simpa)
  | two => exact h2
  | add _ _ hf hg => exact add_mem hf hg
  | mul _ _ hf hg => exact mul_mem hf hg

end IsQuasimodular

end MainClauses.AnabelianReciprocity.ProP.Seeds.Forms
