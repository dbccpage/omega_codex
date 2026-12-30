import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace PoissonDbarEquation
variable [UptoSolve]

private theorem exists_polar_delBar_eq_of_enoughFunctions {S : Surf} {p : ℤ} (h : S.HasEnoughFunctions) {β : S.C → ℂ}
    (hβ : ∀ P, S.SmoothAt p 1 β P) :
    ∃ a T m, S.Polar p a T m ∧ S.delBar₂ p a =ᶠ[cofinite] β := by
  choose O hO hsol using fun Q => h.solve_local p Q
  obtain ⟨F, χ, hχ, -, hsum, hsupp⟩ := S.exists_partition O hO
  have hloc : ∀ R, ∃ a T m, S.Polar p a T m ∧
      S.delBar₂ p a =ᶠ[cofinite] fun Q => (χ R Q : ℂ) * β Q := by
    intro R
    refine hsol R _ (fun P => (hχ R P).fun_mul (hβ P)) ?_
    exact tsupport_mul_subset_left.trans
      ((tsupport_comp_subset Complex.ofReal_zero (χ R)).trans (hsupp R))
  choose a T m polarization_condition hdelb using hloc
  obtain ⟨T', m', hpol'⟩ := Surf.Polar.sum F a fun R _ => ⟨T R, m R, polarization_condition R⟩
  refine ⟨fun P => ∑ R ∈ F, a R P, T', m', hpol', ?_⟩
  have hev : ∀ᶠ P in cofinite, ∀ R ∈ F,
      P ∉ T R ∧ S.delBar₂ p (a R) P = (χ R P : ℂ) * β P := by
    rw [eventually_all_finset]
    exact fun R _ => (T R).eventually_cofinite_notMem.and (hdelb R)
  filter_upwards [hev] with P hP
  have hone : (∑ R ∈ F, (χ R P : ℂ)) = 1 := by exact_mod_cast hsum P
  rw [Surf.delBar_sum₂ F a fun R hR => ((polarization_condition R).1 P (hP R hR).1).surfaceContDiffAt_of_smoothAt 1,
    Finset.sum_congr rfl fun R hR => (hP R hR).2, ← Finset.sum_mul, hone, one_mul]

private theorem dbar_of_enoughFunctions_mittagLeffler {S : Surf} (h : S.HasEnoughFunctions) (hm : S.MittagLefflerFunctionStatement) : S.Dbar := by
  intro β hβ horth
  obtain ⟨a, T, m, polarization_condition, he⟩ := exists_polar_delBar_eq_of_enoughFunctions h hβ
  have hres : ∀ b, (∀ P, S.HolAt 1 b P) →
      ∑ P ∈ T, planeResidue (m P * S.rd 1 0 b P) (S.pt P) = 0 := by
    intro b hb
    have hpair : S.int (fun P => b P * S.delBar₂ 0 a P) =
        -π * ∑ P ∈ T, planeResidue (m P * S.rd 1 0 b P) (S.pt P) := polarization_condition.pair hb
    have hint : S.int (fun P => b P * S.delBar₂ 0 a P) = 0 := by
      rw [← horth b hb]
      exact S.int_congr (he.mono fun P hP => by simp only [hP])
    rw [hint] at hpair
    have hπ : (-(π : ℂ)) ≠ 0 := neg_ne_zero.2 (ofReal_ne_zero.2 Real.pi_ne_zero)
    exact (mul_eq_zero.1 hpair.symm).resolve_left hπ
  obtain ⟨b, hb⟩ := hm T m (fun P hP => (polarization_condition.2 P hP).1) hres
  exact polarization_condition.exists_smoothAt_delb_eq_of_hasParts hb (fun P => (hβ P).surfaceContDiffAt_of_smoothAt 0) he

private theorem delBar_onto_of_enoughFunctions {S : Surf} (h : S.HasEnoughFunctions) (hm : S.MLForm) {ν : S.C → ℂ}
    (hν : ∀ P, S.SmoothAt 1 1 ν P) (h0 : S.int ν = 0) :
    ∃ a, (∀ P, S.SmoothAt 1 0 a P) ∧ S.delBar₂ 1 a = ν := by
  obtain ⟨a, T, m, polarization_condition, he⟩ := exists_polar_delBar_eq_of_enoughFunctions h hν
  have hpair : S.int (fun P => (1 : ℂ) * S.delBar₂ 1 a P) =
      -π * ∑ P ∈ T, planeResidue (m P * S.rd 0 0 (fun _ => (1 : ℂ)) P) (S.pt P) :=
    polarization_condition.pair fun P => Surf.HolAt.const 1
  have hint : S.int (fun P => (1 : ℂ) * S.delBar₂ 1 a P) = 0 := by
    rw [← h0]
    exact S.int_congr (he.mono fun P hP => by simp only [hP, one_mul])
  have hrd : ∀ P, m P * S.rd 0 0 (fun _ => (1 : ℂ)) P = m P := fun P => by
    funext u
    simp [Surf.chartCoeff_type_zero_zero]
  rw [hint] at hpair
  simp only [hrd] at hpair
  have hπ : (-(π : ℂ)) ≠ 0 := neg_ne_zero.2 (ofReal_ne_zero.2 Real.pi_ne_zero)
  obtain ⟨b, hb⟩ := hm T m (fun P hP => (polarization_condition.2 P hP).1)
    ((mul_eq_zero.1 hpair.symm).resolve_left hπ)
  exact polarization_condition.exists_smoothAt_delb_eq_of_hasParts hb (fun P => (hν P).surfaceContDiffAt_of_smoothAt 0) he

end PoissonDbarEquation

theorem surfacePoissonLemmas_holds : SurfacePoissonLemmasOf := by
  intro _
  exact ⟨PoissonDbarEquation.exists_polar_delBar_eq_of_enoughFunctions, PoissonDbarEquation.dbar_of_enoughFunctions_mittagLeffler, PoissonDbarEquation.delBar_onto_of_enoughFunctions⟩

end AbcNumberFields.Torelli
