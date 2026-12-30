import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamCutoff.MatrixSmoothness
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Matrix Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.DeRhamCutoffFunction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (U : Subgroup (FiniteAdelicGL₁₁ D))

def orb (a : FiniteAdelicGL₁₁ D) : Set (FiniteAdelicGL₁₁ D) := {b | ∃ (γ : GL (Fin D.N) D.K) (u : FiniteAdelicGL₁₁ D), u ∈ U ∧ b = iK D γ * a * u}

def rep (a : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D := Classical.epsilon (fun b => b ∈ orb D U a)

theorem rep_mem (a : FiniteAdelicGL₁₁ D) : rep D U a ∈ orb D U a :=
  Classical.epsilon_spec ⟨a, 1, 1, U.one_mem, by simp⟩

theorem orbit_rational_mul (γ : GL (Fin D.N) D.K) (a : FiniteAdelicGL₁₁ D) : orb D U (iK D γ * a) = orb D U a := by
  ext b; constructor
  · rintro ⟨γ', u, hu, rfl⟩; exact ⟨γ' * γ, u, hu, by rw [map_mul]; group⟩
  · rintro ⟨γ', u, hu, rfl⟩; exact ⟨γ' * γ⁻¹, u, hu, by rw [map_mul, map_inv]; group⟩

theorem orb_mul (a u : FiniteAdelicGL₁₁ D) (hu : u ∈ U) : orb D U (a * u) = orb D U a := by
  ext b; constructor
  · rintro ⟨γ', u', hu', rfl⟩; exact ⟨γ', u * u', U.mul_mem hu hu', by group⟩
  · rintro ⟨γ', u', hu', rfl⟩; exact ⟨γ', u⁻¹ * u', U.mul_mem (U.inv_mem hu) hu', by group⟩

theorem representative_rational_mul (γ : GL (Fin D.N) D.K) (a : FiniteAdelicGL₁₁ D) : rep D U (iK D γ * a) = rep D U a := by
  unfold rep; rw [orbit_rational_mul]

theorem rep_mul (a u : FiniteAdelicGL₁₁ D) (hu : u ∈ U) : rep D U (a * u) = rep D U a := by
  unfold rep; rw [orb_mul D U a u hu]

variable (Ψ : FiniteAdelicGL₁₁ D → MatrixTuple₃ (EmbeddingsInPhi D j) D.N → ℝ)

def UnnormalisedBump (x : RamanujanSelberg.G D.K D.N) : ℝ :=
  if (rep D U (adelicFinitePart D x))⁻¹ * adelicFinitePart D x ∈ U then Ψ (rep D U (adelicFinitePart D x)) (HermitianInvariantCoordinates D j x) else 0

def BumpTranslateSum (x : RamanujanSelberg.G D.K D.N) : ℝ := ∑ᶠ γ : GL (Fin D.N) D.K, UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * x)

def chi (x : RamanujanSelberg.G D.K D.N) : ℝ := UnnormalisedBump D j U Ψ x / BumpTranslateSum D j U Ψ x

theorem finitePart_rational_inv_mul (γ : GL (Fin D.N) D.K) (y : RamanujanSelberg.G D.K D.N) :
    adelicFinitePart D ((rationalPointsToAdelic D γ)⁻¹ * y) = (iK D γ)⁻¹ * adelicFinitePart D y := by
  rw [map_mul, map_inv, finitePart_rationalPointsToAdelic_eq]

theorem Fc_iKA_inv_mul_eq_ite (γ : GL (Fin D.N) D.K) (y : RamanujanSelberg.G D.K D.N) :
    UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * y) = if (rep D U (adelicFinitePart D y))⁻¹ * ((iK D γ)⁻¹ * adelicFinitePart D y) ∈ U then
      Ψ (rep D U (adelicFinitePart D y)) (HermitianInvariantCoordinates D j ((rationalPointsToAdelic D γ)⁻¹ * y)) else 0 := by
  unfold UnnormalisedBump; rw [finitePart_rational_inv_mul, ← map_inv, representative_rational_mul]

theorem unnormalisedBump_key (x y : RamanujanSelberg.G D.K D.N) (hy : adelicFinitePart D y = adelicFinitePart D x) (γ₀ : GL (Fin D.N) D.K) (u₀ : FiniteAdelicGL₁₁ D)
    (hu₀ : u₀ ∈ U) (hr : rep D U (adelicFinitePart D x) = iK D γ₀ * adelicFinitePart D x * u₀) (γ : GL (Fin D.N) D.K)
    (hne : UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * y) ≠ 0) :
    γ⁻¹ * γ₀⁻¹ ∈ Gam D U (rep D U (adelicFinitePart D x)) ∧
      Ψ (rep D U (adelicFinitePart D x)) (act (ArchimedeanCoordinateHom₂ D j) (γ⁻¹ * γ₀⁻¹) (HermitianInvariantCoordinates D j (rationalPointsToAdelic D γ₀ * y))) ≠ 0 := by
  rw [Fc_iKA_inv_mul_eq_ite, hy, ite_ne_right_iff] at hne
  obtain ⟨hc, hne⟩ := hne
  refine ⟨?_, ?_⟩
  · rw [mem_Gam]
    have e : (rep D U (adelicFinitePart D x))⁻¹ * iK D (γ⁻¹ * γ₀⁻¹) * rep D U (adelicFinitePart D x) =
        (rep D U (adelicFinitePart D x))⁻¹ * ((iK D γ)⁻¹ * adelicFinitePart D x) * u₀ := by
      calc (rep D U (adelicFinitePart D x))⁻¹ * iK D (γ⁻¹ * γ₀⁻¹) * rep D U (adelicFinitePart D x)
          = (rep D U (adelicFinitePart D x))⁻¹ * iK D (γ⁻¹ * γ₀⁻¹) * (iK D γ₀ * adelicFinitePart D x * u₀) := by rw [← hr]
        _ = _ := by rw [map_mul, map_inv, map_inv]; group
    rw [e]
    exact U.mul_mem hc hu₀
  · rw [← Pm_iKA_mul_eq_act]
    have e : rationalPointsToAdelic D (γ⁻¹ * γ₀⁻¹) * (rationalPointsToAdelic D γ₀ * y) = (rationalPointsToAdelic D γ)⁻¹ * y := by
      rw [map_mul, map_inv, map_inv]; group
    rw [e]; exact hne

variable (hΨ0 : ∀ r p, 0 ≤ Ψ r p)
  (hpos : ∀ r p, Acc p → ∃ δ ∈ Gam D U r, 0 < Ψ r (act (ArchimedeanCoordinateHom₂ D j) δ p))
  (hfin : ∀ r p₀, Acc p₀ → ∃ s : Set (GL (Fin D.N) D.K), s.Finite ∧
    ∀ᶠ p in 𝓝 p₀, ∀ δ ∈ Gam D U r, δ ∉ s → Ψ r (act (ArchimedeanCoordinateHom₂ D j) δ p) = 0)
  (hsm : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ r))

include hΨ0 in
theorem cutoff_Fc_nonneg (x : RamanujanSelberg.G D.K D.N) : 0 ≤ UnnormalisedBump D j U Ψ x := by
  unfold UnnormalisedBump; split_ifs
  · exact hΨ0 _ _
  · exact le_rfl

include hfin in
theorem Fc_translates_locally_finite (x : RamanujanSelberg.G D.K D.N) (Y₀ : RealLieAlgebraCoordinates D j) : ∃ s : Finset (GL (Fin D.N) D.K),
    ∀ᶠ Y in 𝓝 Y₀, ∀ γ ∉ s, UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) = 0 := by
  obtain ⟨γ₀, u₀, hu₀, hr⟩ := rep_mem D U (adelicFinitePart D x)
  obtain ⟨sδ, hs, hev⟩ := hfin (rep D U (adelicFinitePart D x)) (HermitianInvariantCoordinates D j (rationalPointsToAdelic D γ₀ * (x * ex D j Y₀))) (hermitianInvariantCoordinates_spec D j _)
  have hc : Continuous fun Y : RealLieAlgebraCoordinates D j => HermitianInvariantCoordinates D j (rationalPointsToAdelic D γ₀ * (x * ex D j Y)) := by
    have := (contDiff_Pm_mul_ex D j (rationalPointsToAdelic D γ₀ * x)).continuous
    simpa only [mul_assoc] using this
  refine ⟨(hs.image fun δ => (δ * γ₀)⁻¹).toFinset, ?_⟩
  filter_upwards [hc.continuousAt.tendsto.eventually hev] with Y hY γ hγ
  by_contra hne
  have hy : adelicFinitePart D (x * ex D j Y) = adelicFinitePart D x := by rw [map_mul, finitePart_archExp_eq_one, mul_one]
  obtain ⟨hδ, hΨ⟩ := unnormalisedBump_key D j U Ψ x (x * ex D j Y) hy γ₀ u₀ hu₀ hr γ hne
  have hmem : γ⁻¹ * γ₀⁻¹ ∈ sδ := by
    by_contra h; exact hΨ (hY _ hδ h)
  apply hγ
  rw [Set.Finite.mem_toFinset]
  exact ⟨γ⁻¹ * γ₀⁻¹, hmem, by group⟩

include hfin in
theorem Fc_translates_finite_support (x : RamanujanSelberg.G D.K D.N) : ∃ s : Finset (GL (Fin D.N) D.K),
    ∀ γ ∉ s, UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0 := by
  obtain ⟨γ₀, u₀, hu₀, hr⟩ := rep_mem D U (adelicFinitePart D x)
  obtain ⟨sδ, hs, hev⟩ := hfin (rep D U (adelicFinitePart D x)) (HermitianInvariantCoordinates D j (rationalPointsToAdelic D γ₀ * x)) (hermitianInvariantCoordinates_spec D j _)
  refine ⟨(hs.image fun δ => (δ * γ₀)⁻¹).toFinset, fun γ hγ => ?_⟩
  by_contra hne
  obtain ⟨hδ, hΨ⟩ := unnormalisedBump_key D j U Ψ x x rfl γ₀ u₀ hu₀ hr γ hne
  have hmem : γ⁻¹ * γ₀⁻¹ ∈ sδ := by
    by_contra h; exact hΨ (hev.self_of_nhds _ hδ h)
  apply hγ
  rw [Set.Finite.mem_toFinset]
  exact ⟨γ⁻¹ * γ₀⁻¹, hmem, by group⟩

include hpos in
theorem exists_unnormalisedBump_pos (x : RamanujanSelberg.G D.K D.N) : ∃ γ, 0 < UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * x) := by
  obtain ⟨γ₀, u₀, hu₀, hr⟩ := rep_mem D U (adelicFinitePart D x)
  obtain ⟨δ, hδ, hΨ⟩ := hpos (rep D U (adelicFinitePart D x)) (HermitianInvariantCoordinates D j (rationalPointsToAdelic D γ₀ * x)) (hermitianInvariantCoordinates_spec D j _)
  refine ⟨(δ * γ₀)⁻¹, ?_⟩
  have hcond : (rep D U (adelicFinitePart D x))⁻¹ * ((iK D (δ * γ₀)⁻¹)⁻¹ * adelicFinitePart D x) ∈ U := by
    have e2 : (rep D U (adelicFinitePart D x))⁻¹ * ((iK D (δ * γ₀)⁻¹)⁻¹ * adelicFinitePart D x) =
        ((rep D U (adelicFinitePart D x))⁻¹ * iK D δ * rep D U (adelicFinitePart D x)) * u₀⁻¹ := by
      calc _ = (rep D U (adelicFinitePart D x))⁻¹ * iK D δ * (iK D γ₀ * adelicFinitePart D x * u₀) * u₀⁻¹ := by
              rw [map_inv, inv_inv, map_mul]; group
        _ = _ := by rw [← hr]
    rw [e2]; exact U.mul_mem ((mem_Gam D U _ δ).1 hδ) (U.inv_mem hu₀)
  rw [Fc_iKA_inv_mul_eq_ite, if_pos hcond]
  have e : (rationalPointsToAdelic D (δ * γ₀)⁻¹)⁻¹ * x = rationalPointsToAdelic D δ * (rationalPointsToAdelic D γ₀ * x) := by
    rw [map_inv, inv_inv, map_mul, mul_assoc]
  rw [e, Pm_iKA_mul_eq_act]; exact hΨ

include hfin in
theorem bumpTranslateSum_eq_finset_sum (x : RamanujanSelberg.G D.K D.N) : ∃ s : Finset (GL (Fin D.N) D.K),
    (∀ γ ∉ s, UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0) ∧ BumpTranslateSum D j U Ψ x = ∑ γ ∈ s, UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * x) := by
  obtain ⟨s, hs⟩ := Fc_translates_finite_support D j U Ψ hfin x
  refine ⟨s, hs, finsum_eq_sum_of_support_subset _ fun γ hγ => ?_⟩
  by_contra h; exact hγ (hs γ (by simpa using h))

include hΨ0 hpos hfin in
theorem cutoff_Tc_pos (x : RamanujanSelberg.G D.K D.N) : 0 < BumpTranslateSum D j U Ψ x := by
  obtain ⟨s, hs, he⟩ := bumpTranslateSum_eq_finset_sum D j U Ψ hfin x
  obtain ⟨γ₁, h₁⟩ := exists_unnormalisedBump_pos D j U Ψ hpos x
  have hmem : γ₁ ∈ s := by
    by_contra h; rw [hs γ₁ h] at h₁; exact lt_irrefl _ h₁
  rw [he]
  exact Finset.sum_pos' (fun γ _ => cutoff_Fc_nonneg D j U Ψ hΨ0 _) ⟨γ₁, hmem, h₁⟩

theorem Tc_iKA_inv_mul (β : GL (Fin D.N) D.K) (x : RamanujanSelberg.G D.K D.N) : BumpTranslateSum D j U Ψ ((rationalPointsToAdelic D β)⁻¹ * x) = BumpTranslateSum D j U Ψ x := by
  unfold BumpTranslateSum
  conv_rhs => rw [← finsum_comp_equiv (Equiv.mulLeft β)]
  refine finsum_congr fun γ => ?_
  simp only [Equiv.coe_mulLeft, map_mul, _root_.mul_inv_rev, mul_assoc]

include hΨ0 hpos hfin in
theorem chi_sum (x : RamanujanSelberg.G D.K D.N) : ∃ s : Finset (GL (Fin D.N) D.K),
    (∀ γ ∉ s, chi D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * x) = 0) ∧ ∑ γ ∈ s, chi D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * x) = 1 := by
  obtain ⟨s, hs, he⟩ := bumpTranslateSum_eq_finset_sum D j U Ψ hfin x
  refine ⟨s, fun γ hγ => by rw [chi, hs γ hγ, zero_div], ?_⟩
  simp only [chi, Tc_iKA_inv_mul]
  rw [← Finset.sum_div, ← he, div_self (cutoff_Tc_pos D j U Ψ hΨ0 hpos hfin x).ne']

theorem Fc_mul_right_invariant (h : RamanujanSelberg.G D.K D.N) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U) (hf : ∀ x, adelicFinitePart D (x * h) = adelicFinitePart D x * u)
    (hP : ∀ x, HermitianInvariantCoordinates D j (x * h) = HermitianInvariantCoordinates D j x) (x : RamanujanSelberg.G D.K D.N) : UnnormalisedBump D j U Ψ (x * h) = UnnormalisedBump D j U Ψ x := by
  unfold UnnormalisedBump; rw [hf, rep_mul D U _ u hu, hP, ← mul_assoc, U.mul_mem_cancel_right hu]

theorem chi_inv (h : RamanujanSelberg.G D.K D.N) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U) (hf : ∀ x, adelicFinitePart D (x * h) = adelicFinitePart D x * u)
    (hP : ∀ x, HermitianInvariantCoordinates D j (x * h) = HermitianInvariantCoordinates D j x) (x : RamanujanSelberg.G D.K D.N) : chi D j U Ψ (x * h) = chi D j U Ψ x := by
  have hT : BumpTranslateSum D j U Ψ (x * h) = BumpTranslateSum D j U Ψ x := by
    unfold BumpTranslateSum; refine finsum_congr fun γ => ?_; rw [← mul_assoc, Fc_mul_right_invariant D j U Ψ h u hu hf hP]
  unfold chi; rw [Fc_mul_right_invariant D j U Ψ h u hu hf hP, hT]

include hsm in
theorem contDiff_Fc_mul_ex (x : RamanujanSelberg.G D.K D.N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y : RealLieAlgebraCoordinates D j => UnnormalisedBump D j U Ψ (x * ex D j Y) := by
  have hy : ∀ Y, adelicFinitePart D (x * ex D j Y) = adelicFinitePart D x := fun Y => by rw [map_mul, finitePart_archExp_eq_one, mul_one]
  have e : (fun Y : RealLieAlgebraCoordinates D j => UnnormalisedBump D j U Ψ (x * ex D j Y)) = fun Y =>
      if (rep D U (adelicFinitePart D x))⁻¹ * adelicFinitePart D x ∈ U then Ψ (rep D U (adelicFinitePart D x)) (HermitianInvariantCoordinates D j (x * ex D j Y)) else 0 := by
    funext Y; unfold UnnormalisedBump; rw [hy]
  rw [e]
  split_ifs
  · exact (hsm _).comp (contDiff_Pm_mul_ex D j x)
  · exact contDiff_const

include hΨ0 hpos hfin hsm in
theorem chi_smooth (x : RamanujanSelberg.G D.K D.N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y : RealLieAlgebraCoordinates D j => chi D j U Ψ (x * ex D j Y) := by
  rw [contDiff_iff_contDiffAt]; intro Y₀
  obtain ⟨s, hs⟩ := Fc_translates_locally_finite D j U Ψ hfin x Y₀
  have hT : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => BumpTranslateSum D j U Ψ (x * ex D j Y)) Y₀ := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        fun Y : RealLieAlgebraCoordinates D j => ∑ γ ∈ s, UnnormalisedBump D j U Ψ ((rationalPointsToAdelic D γ)⁻¹ * (x * ex D j Y)) :=
      ContDiff.sum fun γ _ => by simpa only [mul_assoc] using contDiff_Fc_mul_ex D j U Ψ hsm ((rationalPointsToAdelic D γ)⁻¹ * x)
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hs] with Y hY
    exact finsum_eq_sum_of_support_subset _ fun γ hγ => by
      by_contra h; exact hγ (hY γ (by simpa using h))
  exact (contDiff_Fc_mul_ex D j U Ψ hsm x).contDiffAt.div hT (cutoff_Tc_pos D j U Ψ hΨ0 hpos hfin _).ne'

end ArtinGaloisProofs.DeRhamCutoffFunction
