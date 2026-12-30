import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.Biadditivity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem mul_diagonalPairFactor_eq_ofReal {B : Places} (a : B.P → ℂ) (hpos : ∀ p : B.P, 0 < nm p) (x : ℝ) :
    ∃ y : ℝ, 0 ≤ y ∧ (x : ℂ) * D (sh a x) (st a) = ((x * y : ℝ) : ℂ) := by
  have hpr : pr (sh a x) (st a) = ((∑' p, ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold pr sh st
    refine tsum_congr fun p => ?_
    rw [ArtinGaloisProofs.NormSquareSeriesBound.bar_bar]
    have h1 : ((nm p : ℂ) ^ (-(x : ℂ))) = (((nm p : ℝ) ^ (-x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast; ring_nf
    rw [h1]
    push_cast
    rw [← Complex.mul_conj']
    ring
  refine ⟨Real.exp (∑' p, ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-x)), (Real.exp_pos _).le, ?_⟩
  unfold D
  rw [hpr, ← Complex.ofReal_exp]
  push_cast
  ring

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem continuedPairFactor_zero_eq {B : Base} (S : Finset B.V) (π : B.Form) (G : ℂ → ℂ)
    (hx : -1 ≤ -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1))
    (hGa : AnalyticOnNhd ℂ G {z | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re})
    (hGe : ∀ z : ℂ, 0 < z.re → G z = (if π = π then z / (z + 1) else 1) *
      D (sh (off S (B.dat π)) z) (st (off S (B.dat π)))) :
    DDc B S π π 0 = G 0 := by
  have hP : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} ∧
      ∀ z : ℂ, 0 < z.re → G z = (if π = π then z / (z + 1) else 1) *
        D (sh (off S (B.dat π)) z) (st (off S (B.dat π))) := ⟨G, hGa, hGe⟩
  have hx0 : -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  unfold DDc
  dsimp only
  rw [dif_pos hP]
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hP.choose_spec.1 hGa
    (convex_halfSpace_re_gt _).isPreconnected (z₀ := 1) (by rw [Set.mem_setOf_eq, Complex.one_re]; linarith) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < (1 : ℂ).re by simp)] with z hz
      rw [hP.choose_spec.2 z hz, hGe z hz])
  exact heq (show (0 : ℂ) ∈ {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} by
    rw [Set.mem_setOf_eq, Complex.zero_re]; linarith)

theorem pairFactorValueEqResidue_holds : PairFactorValueEqResidue := by
  intro A
  have hL1 := A.l1
  unfold L1D ForallTwistData at hL1
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hSet T gc hb Tw n π
  obtain ⟨CL, hCL⟩ := hL1 k k' L K hSet T gc hb ((base T).rank π)
  obtain ⟨K₂, hK₂⟩ := hCL Tw n 1 le_rfl
  obtain ⟨g, hg, -⟩ := hK₂ π π le_rfl le_rfl
  have hex : ∃ G, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π G := ⟨g, hg⟩
  have hg' : IsEntireRankinSelbergExtension (W0 T Tw n gc) π π hex.choose := hex.choose_spec
  have hDEz : DEz (W0 T Tw n gc) π π = hex.choose := by unfold DEz; rw [dif_pos hex]
  have hpos : ∀ p : (base T).P, 0 < nm p := fun p => ArtinGaloisProofs.NormSquareSeriesBound.primePowerNorm_base_pos T p
  have hr1 : (1 : ℝ) ≤ ((base T).rank π : ℝ) := by
    have h : 1 ≤ (base T).rank π := π.out.1.pos
    exact_mod_cast h
  have hx₀ : -1 ≤ -2 / ((max ((base T).rank π) ((base T).rank π) : ℝ) ^ 2 + 1) ∧
      -2 / ((max ((base T).rank π) ((base T).rank π) : ℝ) ^ 2 + 1) < 0 := by
    rw [max_self]
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  set G : ℂ → ℂ := fun z => hex.choose z / (z + 1) with hGdef
  have hz1 : ∀ z : ℂ, -2 / ((max ((base T).rank π) ((base T).rank π) : ℝ) ^ 2 + 1) < z.re → z + 1 ≠ 0 := fun z hz h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith [hx₀.1]
  have hGa : AnalyticOnNhd ℂ G {z | -2 / ((max ((base T).rank π) ((base T).rank π) : ℝ) ^ 2 + 1) < z.re} := fun z hz =>
    (hg'.1.analyticAt z).div (analyticAt_id.add analyticAt_const) (hz1 z hz)
  have hGe : ∀ z : ℂ, 0 < z.re → G z = z / (z + 1) *
      D (sh (off (PlacesOfRealSubfield Tw) ((base T).dat π)) z) (st (off (PlacesOfRealSubfield Tw) ((base T).dat π))) := by
    intro z hz
    have hne := hz1 z (by linarith [hx₀.2])
    simp only [hGdef]
    rw [hg'.2 z hz]
    split_ifs with hc
    · field_simp
      rfl
    · exact absurd rfl hc
  have hDD : (W0 T Tw n gc).DD π π 0 = G 0 := by
    have hW : (W0 T Tw n gc).DD = DDc (base T) (PlacesOfRealSubfield Tw) := rfl
    rw [hW]
    refine continuedPairFactor_zero_eq (B := base T) (PlacesOfRealSubfield Tw) π G hx₀.1 hGa (fun z hz => ?_)
    rw [hGe z hz]
    split_ifs with hc
    · rfl
    · exact absurd rfl hc
  have hG0 : G 0 = hex.choose 0 := by simp [hGdef]
  set Sr : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re} with hSr
  have hSc : IsClosed Sr := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)
  have hmem : ∀ x : ℝ, 0 < x → hex.choose (x : ℂ) ∈ Sr := by
    intro x hx
    rw [hg'.2 (x : ℂ) (by simpa using hx)]
    obtain ⟨y, hy, hxy⟩ := mul_diagonalPairFactor_eq_ofReal ((W0 T Tw n gc).dat π) hpos x
    split_ifs with hc
    · rw [hxy]
      simp only [hSr, Set.mem_setOf_eq, Complex.ofReal_im, Complex.ofReal_re, true_and]
      positivity
    · exact absurd rfl hc
  have hlim : Tendsto (fun k : ℕ => hex.choose (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (hex.choose 0)) := by
    have h1 : Tendsto (fun k : ℕ => (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at h1
    exact (hg'.1.continuous.tendsto 0).comp h1
  have h0S : hex.choose 0 ∈ Sr :=
    hSc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => hmem _ (by positivity))
  rw [hDEz]
  show hex.choose 0 = ((‖(W0 T Tw n gc).DD π π 0‖ : ℝ) : ℂ)
  rw [hDD, hG0]
  obtain ⟨him, hre⟩ := h0S
  have e1 : hex.choose 0 = (((hex.choose 0).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]

end ArtinGaloisProofs.ResidueExpansionBound
