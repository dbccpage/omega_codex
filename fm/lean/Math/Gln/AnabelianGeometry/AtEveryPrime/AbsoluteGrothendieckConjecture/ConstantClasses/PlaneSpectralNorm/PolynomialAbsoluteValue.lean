import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.PolynomialAbsoluteValue
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.NormalForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.GaussNormUpperBound

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem supNorm_add_le_max_levelRing_atEveryPrime (x y : s.S.A n (baseGaussFieldAtEveryPrime s)) :
    s.S.snorm ((x + y : s.S.A n (baseGaussFieldAtEveryPrime s)) : s.S.Ainf) ≤ max (s.S.snorm x) (s.S.snorm y) :=
  snorm_add s.S (s.S.levelAlgebra_mono_subfield n le_top x.2) (s.S.levelAlgebra_mono_subfield n le_top y.2)

def levelRingSupAbsoluteValueAtEveryPrime (hT : s.S.T ⊆ (s.S.lat n : Set (padicRationalSpace p s.S.h))) : AbsoluteValue (s.S.A n (baseGaussFieldAtEveryPrime s)) ℝ where
  toFun x := s.S.snorm x
  map_mul' x y := (KummerSupNorm.supNormMultiplicative_holds s.S s.hN s.S.F' s.S.F'_closed le_rfl n hT).1
    _ (s.S.levelAlgebra_mono_subfield n (baseGaussField_le_leafField_atEveryPrime s) x.2) _ (s.S.levelAlgebra_mono_subfield n (baseGaussField_le_leafField_atEveryPrime s) y.2)
  nonneg' x := snorm_nonneg₂ s.S _
  eq_zero' x := ⟨fun h => Subtype.ext ((KummerSupNorm.supNormMultiplicative_holds s.S s.hN s.S.F' s.S.F'_closed le_rfl n hT).2.2
    _ (s.S.levelAlgebra_mono_subfield n (baseGaussField_le_leafField_atEveryPrime s) x.2) h), fun h => by rw [h]; exact snorm_zero s.S⟩
  add_le' x y := (supNorm_add_le_max_levelRing_atEveryPrime s n x y).trans (max_le (le_add_of_nonneg_right (snorm_nonneg₂ s.S _))
    (le_add_of_nonneg_left (snorm_nonneg₂ s.S _)))

def polynomialToPlaneAtEveryPrime : Polynomial (s.S.A n (baseGaussFieldAtEveryPrime s)) →+* IteratedPowerSeries s.G.CC :=
  Polynomial.eval₂RingHom ((rhoAtEveryPrime s n).comp (s.S.A n (baseGaussFieldAtEveryPrime s)).subtype) (planeY _)
variable (H : Subgroup s.Γ) (bp : s.BaseProperties₂ H)

open Classical in
theorem polynomialToPlane_components_atEveryPrime {Ξ : Finset M.B} (hΞ : (s.pb H bp).IsLevelTransversal n Ξ) (P : Polynomial (s.S.A n (baseGaussFieldAtEveryPrime s))) :
    (∀ a ∈ Ξ.image (scaledLatticeVector₄AtEveryPrime s n), ∀ b ∈ Ξ.image (scaledLatticeVector₄AtEveryPrime s n), a - b ∈ AddSubgroup.closure s.S.T → a = b) ∧
    ∃ u : ℕ → padicRationalSpace p s.S.h → s.S.PS, (∀ i a, u i a ∈ s.S.PolydiscTateAlgebra (baseGaussFieldAtEveryPrime s)) ∧
      (∀ i, (P.coeff i : s.S.Ainf) = ∑ a ∈ Ξ.image (scaledLatticeVector₄AtEveryPrime s n), s.S.mono a (u i a)) ∧
      (s.pb H bp).IsLevelDecomposition₂ n ⊤ (polynomialToPlaneAtEveryPrime s n P) Ξ fun ξ => planeYPowerSumAtEveryPrime s n (P.natDegree + 1) fun i => u i (scaledLatticeVector₄AtEveryPrime s n ξ) := by
  have hsep : ∀ a ∈ Ξ, ∀ b ∈ Ξ, scaledLatticeVector₄AtEveryPrime s n a - scaledLatticeVector₄AtEveryPrime s n b ∈ s.S.T → a = b := by
    intro a ha b hb hab
    rw [← scaledLatticeVector_sub₃_atEveryPrime, scaledLatticeVector_mem_iff_levelSublattice_atEveryPrime s n H bp] at hab
    exact (s.pb H bp).Xi_sep hΞ a ha b hb hab
  have hinj : ∀ a ∈ Ξ, ∀ b ∈ Ξ, scaledLatticeVector₄AtEveryPrime s n a = scaledLatticeVector₄AtEveryPrime s n b → a = b := fun a ha b hb h =>
    hsep a ha b hb (by rw [h, sub_self]; exact zero_mem_small s.S)
  have hZ : ∀ a ∈ s.S.lat n, ∃ c ∈ Ξ.image (scaledLatticeVector₄AtEveryPrime s n), a - c ∈ s.S.T := by
    intro a ha
    obtain ⟨b, rfl⟩ := exists_eq_scaledLatticeVector_atEveryPrime s ha
    obtain ⟨ξ, ⟨h1, h2⟩, -⟩ := hΞ.2 b
    exact ⟨_, Finset.mem_image_of_mem _ h1, by rw [← scaledLatticeVector_sub₃_atEveryPrime, scaledLatticeVector_mem_iff_levelSublattice_atEveryPrime s n H bp]; exact h2⟩
  choose u hu hx using fun i => exists_normalForm_of_mem_levelRing s.S (baseGaussFieldAtEveryPrime s) (lin_mem_baseGaussField_atEveryPrime s) n _ hZ (P.coeff i).2
  refine ⟨?_, u, hu, hx, ?_, fun ξ _ => ⟨convergent_planeYPowerSum_atEveryPrime s n H bp _ _ fun i =>
    ⟨(hu i _).1, fun _ => Subfield.mem_top _⟩, fun _ _ => Subfield.mem_top _⟩⟩
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [hsep a' ha' b' hb' ((mem_closure_T s.S).1 hab)]
  · show polynomialToPlaneAtEveryPrime s n P = ∑ ξ ∈ Ξ, ex (s.β ξ) (s.γ ξ) * planeYPowerSumAtEveryPrime s n (P.natDegree + 1) fun i => u i (scaledLatticeVector₄AtEveryPrime s n ξ)
    rw [polynomialToPlaneAtEveryPrime, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    simp only [planeYPowerSumAtEveryPrime, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.comp_apply, Subring.subtype_apply, hx i, Finset.sum_image hinj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [rho_mono_scaledLatticeVector_atEveryPrime]
    ring

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
