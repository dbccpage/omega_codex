import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.MonomialSpan
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places

theorem two_le_primeNorm₂ {B : Places} (hax : HasBoundedNormMultiplicity B) (p : B.P) : 2 ≤ nm p := by
  unfold nm
  have h1 : 1 ≤ deg p := p.1.2.2.pos
  calc 2 ≤ B.q (pl p) := hax.1 (pl p)
    _ = B.q (pl p) ^ 1 := (pow_one _).symm
    _ ≤ B.q (pl p) ^ deg p := Nat.pow_le_pow_right (by have := hax.1 (pl p); omega) h1

theorem pow_le_len {B : Places} (hq : ∀ p : B.P, 1 ≤ nm p) (μ : B.P →₀ ℕ) (p : B.P) : nm p ^ μ p ≤ len μ := by
  have hpos : 0 < len μ := by
    unfold len Finsupp.prod
    exact Finset.prod_pos fun p _ => pow_pos (hq p) _
  by_cases hp : p ∈ μ.support
  · exact Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun p => nm p ^ μ p) hp)
  · rw [Finsupp.notMem_support_iff.1 hp, pow_zero]; exact hpos

theorem len_finite {B : Places} (hax : HasBoundedNormMultiplicity B) (L : ℝ) : {μ : B.P →₀ ℕ | (len μ : ℝ) < L}.Finite := by
  have hq : ∀ p : B.P, 1 ≤ nm p := fun p => le_trans (by norm_num) (two_le_primeNorm₂ hax p)
  set K := ⌈L⌉₊
  have hF : {p : B.P | nm p < K}.Finite := by
    have : {p : B.P | nm p < K} ⊆ ⋃ m ∈ Finset.range K, {p : B.P | nm p = m} := by
      intro p hp
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨nm p, hp, rfl⟩
    exact Set.Finite.subset (Set.Finite.biUnion (Finset.range K).finite_toSet fun m _ => (hax.2.choose_spec m).1) this
  haveI := hF.to_subtype
  have hlen : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) < L → len μ < K := by
    intro μ h
    exact_mod_cast lt_of_lt_of_le h (Nat.le_ceil L)
  refine Set.Finite.of_finite_image (f := fun μ : B.P →₀ ℕ => fun p : {p : B.P | nm p < K} => μ p) ?_ ?_
  · refine Set.Finite.subset (Set.Finite.pi (t := fun _ => Set.Iic K) fun _ => Set.finite_Iic K) ?_
    rintro f ⟨μ, hμ, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
    intro p
    have h1 := pow_le_len hq μ p.1
    have h2 : μ p.1 < 2 ^ μ p.1 := Nat.lt_two_pow_self
    have h3 : 2 ^ μ p.1 ≤ nm p.1 ^ μ p.1 := Nat.pow_le_pow_left (two_le_primeNorm₂ hax p.1) _
    have := hlen μ hμ
    omega
  · intro μ₁ h₁ μ₂ h₂ e
    ext p
    by_cases hp : nm p < K
    · exact congrFun e ⟨p, hp⟩
    · have z : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) < L → μ p = 0 := by
        intro μ hμ
        by_contra hne
        have h1 := pow_le_len hq μ p
        have h3 : nm p ≤ nm p ^ μ p := Nat.le_self_pow hne _
        have := hlen μ hμ
        omega
      rw [z μ₁ h₁, z μ₂ h₂]

theorem eta_zero {ν : ℝ} (h : 1 ≤ ν) : η₀ ν = 0 := by
  unfold η₀
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_eq {B : Places} {R : Type} [CommRing R] [Algebra ℂ R] (hq : ∀ p : B.P, 1 ≤ nm p)
    (Φ : MvPowerSeries B.P R) (a : B.P → ℂ) (Y : ℝ) (hY : 0 < Y) (F : Finset (B.P →₀ ℕ))
    (hF : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) < 3 * Y → μ ∈ F) :
    cut Φ a Y = ∑ μ ∈ F, ((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • MvPowerSeries.coeff μ Φ := by
  unfold cut
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  by_contra hn
  apply hμ
  have hl : 3 * Y ≤ (len μ : ℝ) := by
    by_contra h
    exact hn (hF μ (lt_of_not_ge h))
  have h3 : (1 : ℝ) ≤ Real.log (len μ / Y) := by
    rw [Real.le_log_iff_exp_le (div_pos (lt_of_lt_of_le (by positivity) hl) hY)]
    have := Real.exp_one_lt_d9
    rw [le_div_iff₀ hY]
    nlinarith
  simp [eta_zero h3]

end ArtinGaloisProofs.a12_s12
