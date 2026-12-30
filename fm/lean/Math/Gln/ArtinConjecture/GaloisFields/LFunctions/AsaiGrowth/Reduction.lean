import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.EntireQuotients
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.Holomorphy
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW
def Off : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → SatakeBoundAndDual → AsaiSignTwistExists → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (c : ℤˣ) (π : Form k), ∃ (S : Finset (base T).V) (F : ℂ → ℂ),
    DifferentiableOn ℂ F {u | -th ((base T).rank π) < u.re} ∧
    ∀ u : ℂ, 1 / 2 < u.re → F u = u * Apm c (sh (off S ((W0 T Tw n gc).dat π)) u)
def AsaiHolomorphicQuotientGrowth : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → SatakeBoundAndDual → AsaiSignTwistExists → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (c : ℤˣ) (π : Form k), ∃ (S : Finset (base T).V) (I M : ℂ → ℂ),
    DifferentiableOn ℂ I {u | -th ((base T).rank π) < u.re} ∧ DifferentiableOn ℂ M {u | -th ((base T).rank π) < u.re} ∧
    (∀ u : ℂ, 1 / 2 < u.re → I u = M u * (u * Apm c (sh (off S ((W0 T Tw n gc).dat π)) u))) ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ u : ℂ, -(3 * th ((base T).rank π) / 4) ≤ u.re → u.re ≤ 2 → ‖I u‖ ≤ C * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8)) ∧
      ∀ u : ℂ, -th ((base T).rank π) / 2 ≤ u.re → u.re ≤ 1 → ∃ r : ℝ, 0 < r ∧ r ≤ th ((base T).rank π) / 4 ∧
        ∀ z ∈ Metric.sphere u r, C⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 8) ≤ ‖M z‖
def InSum : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (s : ℝ), 1 / 2 < s →
  Summable fun p : (places k).P => ‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-s)
def Abs : Prop := SatakeBoundAndDual → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (c : ℤˣ) (π : Form k), ∃ C : ℝ, ∀ u : ℂ, 1 ≤ u.re →
    ‖Apm c (sh ((W0 T Tw n gc).dat π) u)‖ ≤ C

theorem abs_holds : Abs := by
  intro hB41
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n c π
  obtain ⟨hR, -⟩ := hB41 k k' L K hS T gc hk
  obtain ⟨K₁, hK₁⟩ := hR ((base T).rank π)
  refine ArtinGaloisProofs.a12_as.abs_gen (B := base T) (ArtinGalois.PW.placeNormCount_holds k) _ K₁ (th ((base T).rank π))
    (by unfold th; positivity) (fun p => ?_) c
  have h0 := hK₁ π p le_rfl
  simp only [ArtinGalois.AW.TowerWithFamilies.dat, ArtinGalois.AW.Places.off]
  split_ifs
  · rw [norm_zero]; exact le_trans (norm_nonneg _) h0
  · exact h0

theorem assemble (hOff : Off) (hGr : AsaiHolomorphicQuotientGrowth) (hIn : InSum) : ArtinGalois.BaseChangeLemmaOfInputs.GAs := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.GAs ArtinGalois.BaseChangeLemmaOfInputs.NAs
  intro _ hI hSubgroupTreeOfCharts hB41 hTwA
  unfold AsaiContinuation ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n c π
  set a : (base T).P → ℂ := (W0 T Tw n gc).dat π with ha_def
  set ϑ : ℝ := th ((base T).rank π) with hϑdef
  have hϑ : 0 < ϑ := by rw [hϑdef, th]; positivity
  have hϑ1 : ϑ ≤ 1 := by
    rw [hϑdef, th, div_le_one (by positivity)]; nlinarith [sq_nonneg ((base T).rank π : ℝ)]
  have hreg : ∀ x : ℝ, (-1 / (((base T).rank π : ℝ) ^ 2 + 1) < x) ↔ -ϑ < x := by
    intro x; rw [hϑdef, th, neg_div]
  have hax : (base T).toPlaces.HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
  obtain ⟨hR, -⟩ := hB41 k k' L K hS T gc hk
  obtain ⟨K₁, hK₁⟩ := hR ((base T).rank π)
  have ha : ∀ p, ‖a p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-ϑ) := by
    intro p
    have h0 := hK₁ π p le_rfl
    rw [ha_def]
    simp only [ArtinGalois.AW.TowerWithFamilies.dat, ArtinGalois.AW.Places.off]
    split_ifs
    · rw [norm_zero]; exact le_trans (norm_nonneg _) h0
    · exact h0
  have hsum : ∀ u : ℂ, 1 / 2 < u.re → (Summable fun p => mu p * sh a u p / (Real.sqrt (deg p) : ℂ)) ∧
      Summable fun p => sh a u p * sh a u (bar p) := by
    intro u hu
    have hb := ArtinGaloisProofs.a12_as.norm_sh_le' hax a K₁ ϑ ha u (1 / 2) hu.le
    have hIs := hIn k (ϑ + 1 / 2) (by linarith)
    refine ⟨Summable.of_norm_bounded ((hIs.mul_left (max K₁ 0))) fun p => ?_,
      Summable.of_norm_bounded (ArtinGaloisProofs.a12_as.summable_norm_rpow_neg hax (σ := 2 * (ϑ + 1 / 2)) (by linarith) |>.mul_left (max K₁ 0 ^ 2))
        fun p => ?_⟩
    · calc ‖mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖(mu p : ℂ)‖ * ‖sh a u p‖ := by
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact div_le_self (by positivity) (by rw [Real.one_le_sqrt]; exact_mod_cast p.1.2.2.pos)
        _ ≤ ‖(mu p : ℂ)‖ * (max K₁ 0 * ((nm p : ℕ) : ℝ) ^ (-(ϑ + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)
        _ = max K₁ 0 * (‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-(ϑ + 1 / 2))) := by ring
    · have hbb := hb (bar p)
      rw [ArtinGaloisProofs.a12_as.placeNorm_bar₂] at hbb
      rw [norm_mul]
      calc ‖sh a u p‖ * ‖sh a u (bar p)‖ ≤ (max K₁ 0 * ((nm p : ℕ) : ℝ) ^ (-(ϑ + 1 / 2))) *
            (max K₁ 0 * ((nm p : ℕ) : ℝ) ^ (-(ϑ + 1 / 2))) :=
            mul_le_mul (hb p) hbb (norm_nonneg _) (by positivity)
        _ = max K₁ 0 ^ 2 * ((nm p : ℕ) : ℝ) ^ (-(2 * (ϑ + 1 / 2))) := by
            have hn : (0 : ℝ) < (nm p : ℝ) := by exact_mod_cast ArtinGaloisProofs.a12_as.placeNorm_pos₃ hax p
            rw [show -(2 * (ϑ + 1 / 2)) = -(ϑ + 1 / 2) + -(ϑ + 1 / 2) by ring, Real.rpow_add hn]; ring
  obtain ⟨S, F, hF, hFe⟩ := hOff hI hSubgroupTreeOfCharts hB41 hTwA k k' L K hS T gc hk Tw n c π
  have hE := ArtinGaloisProofs.a12_as.exS_diff hax S c a K₁ ϑ ha
  have hex : ∃ g, IsAs (W0 T Tw n gc) c π g := by
    refine ⟨fun u => F u * Complex.exp (ArtinGaloisProofs.a12_as.exS S c a u), ?_, fun u hu => ?_⟩
    · have hd : DifferentiableOn ℂ (fun u => F u * Complex.exp (ArtinGaloisProofs.a12_as.exS S c a u)) {u | -ϑ < u.re} :=
        hF.mul ((Complex.differentiable_exp.comp_differentiableOn hE))
      have hU : IsOpen {u : ℂ | -ϑ < u.re} := isOpen_lt continuous_const Complex.continuous_re
      intro z hz
      exact hd.analyticOnNhd hU z ((hreg z.re).1 hz)
    · show F u * Complex.exp (ArtinGaloisProofs.a12_as.exS S c a u) = u * Apm c (sh a u)
      rw [hFe u hu, ArtinGaloisProofs.a12_as.asai_eq_off_mul_exp S c a u (hsum u hu).1 (hsum u hu).2]; ring
  refine ⟨hex, ?_⟩
  have hAs : IsAs (W0 T Tw n gc) c π (AsC (W0 T Tw n gc) c π) := by
    unfold AsC; rw [dif_pos hex]; exact hex.choose_spec
  have hG : AnalyticOnNhd ℂ (AsC (W0 T Tw n gc) c π) {u | -ϑ < u.re} := by
    intro z hz; exact hAs.1 z ((hreg z.re).2 hz)
  obtain ⟨S₂, I, M, hI', hM, hIM, C, hC, hIb, hMb⟩ := hGr hI hSubgroupTreeOfCharts hB41 hTwA k k' L K hS T gc hk Tw n c π
  obtain ⟨CE, hCE⟩ := ArtinGaloisProofs.a12_as.exS_bound hax S₂ c a K₁ ϑ ha hϑ
  obtain ⟨CA, hCA⟩ := abs_holds hB41 k k' L K hS T gc hk Tw n c π
  set C₂ := C * Real.exp (max CE 0) with hC₂
  have hC₂C : C ≤ C₂ := le_mul_of_one_le_right hC.le (Real.one_le_exp (le_max_right _ _))
  have hC₂0 : 0 < C₂ := by positivity
  have hE2 := ArtinGaloisProofs.a12_as.exS_diff hax S₂ c a K₁ ϑ ha
  refine ArtinGaloisProofs.a12_as.grow ϑ hϑ hϑ1 (AsC (W0 T Tw n gc) c π) (fun u => I u * Complex.exp (ArtinGaloisProofs.a12_as.exS S₂ c a u)) M
    (fun u => Apm c (sh a u)) hG hAs.2 (hI'.mul (Complex.differentiable_exp.comp_differentiableOn hE2)) hM
    (fun u hu => ?_) C₂ hC₂0 (fun u hu1 hu2 => ?_) (fun u hu1 hu2 => ?_) CA hCA
  · show I u * Complex.exp (ArtinGaloisProofs.a12_as.exS S₂ c a u) = M u * (u * Apm c (sh a u))
    rw [hIM u hu, ArtinGaloisProofs.a12_as.asai_eq_off_mul_exp S₂ c a u (hsum u hu).1 (hsum u hu).2]; ring
  · have h1 := hIb u hu1 hu2
    have h2 : ‖Complex.exp (ArtinGaloisProofs.a12_as.exS S₂ c a u)‖ ≤ Real.exp (max CE 0) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((hCE u hu1).trans (le_max_left _ _)))
    show ‖I u * Complex.exp (ArtinGaloisProofs.a12_as.exS S₂ c a u)‖ ≤ C₂ * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8)
    rw [norm_mul, hC₂]
    calc ‖I u‖ * ‖Complex.exp (ArtinGaloisProofs.a12_as.exS S₂ c a u)‖ ≤ (C * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8)) * Real.exp (max CE 0) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · obtain ⟨r, hr, hrϑ, hrM⟩ := hMb u hu1 hu2
    refine ⟨r, hr, hrϑ, fun z hz => le_trans ?_ (hrM z hz)⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hC₂C) (Real.exp_pos _).le

theorem inSum_holds : InSum := fun k _ _ s hs => ArtinGaloisProofs.a12_as.inSum k s hs

theorem assemble' (hOff : Off) (hGr : AsaiHolomorphicQuotientGrowth) : ArtinGalois.BaseChangeLemmaOfInputs.GAs := assemble hOff hGr inSum_holds

def PartialAsaiPlusContinuation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → SatakeBoundAndDual → AsaiSignTwistExists → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (π : Form k), ∃ (S : Finset (base T).V) (F : ℂ → ℂ),
    DifferentiableOn ℂ F {u | -th ((base T).rank π) < u.re} ∧
    ∀ u : ℂ, 1 / 2 < u.re → F u = u * Apm 1 (sh (off S ((W0 T Tw n gc).dat π)) u)
def AsaiPlusGrowthQuotient : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → SatakeBoundAndDual → AsaiSignTwistExists → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (π : Form k), ∃ (S : Finset (base T).V) (I M : ℂ → ℂ),
    DifferentiableOn ℂ I {u | -th ((base T).rank π) < u.re} ∧ DifferentiableOn ℂ M {u | -th ((base T).rank π) < u.re} ∧
    (∀ u : ℂ, 1 / 2 < u.re → I u = M u * (u * Apm 1 (sh (off S ((W0 T Tw n gc).dat π)) u))) ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ u : ℂ, -(3 * th ((base T).rank π) / 4) ≤ u.re → u.re ≤ 2 → ‖I u‖ ≤ C * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8)) ∧
      ∀ u : ℂ, -th ((base T).rank π) / 2 ≤ u.re → u.re ≤ 1 → ∃ r : ℝ, 0 < r ∧ r ≤ th ((base T).rank π) / 4 ∧
        ∀ z ∈ Metric.sphere u r, C⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 8) ≤ ‖M z‖

section red
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ)

theorem dat_bound (hB41 : SatakeBoundAndDual) (hk : BaseField k) (R : ℕ) : ∃ K₁ : ℝ, ∀ π : Form k, (base T).rank π ≤ R →
    ∀ p, ‖(W0 T Tw n gc).dat π p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th R) := by
  obtain ⟨hR, -⟩ := hB41 k k' L K hS T gc hk
  obtain ⟨K₁, hK₁⟩ := hR R
  refine ⟨K₁, fun π hπ p => ?_⟩
  have h0 := hK₁ π p hπ
  simp only [ArtinGalois.AW.TowerWithFamilies.dat, ArtinGalois.AW.Places.off]
  split_ifs
  · rw [norm_zero]; exact le_trans (norm_nonneg _) h0
  · exact h0

theorem twist_off (P S : Finset (base T).V) (hP : P ⊆ S) (w : (places k).V → Circle) (π π' : Form k)
    (hd : ∀ p : (places k).P, pl p ∉ P → (base T).dat π' p =
      (if (places k).split (pl p) then (if p.1.2.1 then star (w (pl p) : ℂ) else w (pl p)) else -1) ^ deg p *
        (base T).dat π p) (p : (base T).P) :
    off S ((W0 T Tw n gc).dat π') p = ArtinGaloisProofs.a12_as.twOf w p ^ deg p * off S ((W0 T Tw n gc).dat π) p := by
  simp only [ArtinGalois.AW.TowerWithFamilies.dat, ArtinGalois.AW.Places.off]
  by_cases h1 : pl p ∈ S
  · simp [h1]
  · have h2 : pl p ∉ P := fun h => h1 (hP h)
    rw [if_neg h1, if_neg h1]
    split_ifs
    · simp
    · exact hd p h2
end red

theorem off_of (h : PartialAsaiPlusContinuation) (hIn : InSum) : Off := by
  intro hI hSubgroupTreeOfCharts hB41 hTwA
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n c π
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact h hI hSubgroupTreeOfCharts hB41 hTwA k k' L K hS T gc hk Tw n π
  obtain ⟨w, P, hw⟩ := hTwA k k' L K hS T gc hk
  obtain ⟨Cw, hCw⟩ := hw ((base T).rank π)
  obtain ⟨π', hr, -, hd⟩ := hCw π le_rfl
  obtain ⟨S', F', hF', hFe'⟩ := h hI hSubgroupTreeOfCharts hB41 hTwA k k' L K hS T gc hk Tw n π'
  rw [hr] at hF'
  obtain ⟨K₁, hK₁⟩ := dat_bound T gc Tw n hB41 hk ((base T).rank π)
  have hax : (base T).toPlaces.HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
  have hθ : 0 < th ((base T).rank π) := by unfold th; positivity
  set a' := (W0 T Tw n gc).dat π'
  have ha' : ∀ p, ‖off S' a' p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) :=
    fun p => (ArtinGaloisProofs.a12_as.norm_off_le S' a' p).trans (hK₁ π' hr.le p)
  have ha'' : ∀ p, ‖a' p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) := fun p => hK₁ π' hr.le p
  have hE := ArtinGaloisProofs.a12_as.exS_diff hax (P \ S') 1 (off S' a') K₁ _ ha'
  refine ⟨P ∪ S', fun u => F' u * Complex.exp (-ArtinGaloisProofs.a12_as.exS (P \ S') 1 (off S' a') u),
    hF'.mul (Complex.differentiable_exp.comp_differentiableOn hE.neg), fun u hu => ?_⟩
  show F' u * Complex.exp (-ArtinGaloisProofs.a12_as.exS (P \ S') 1 (off S' a') u) = u * Apm (-1) (sh (off (P ∪ S') ((W0 T Tw n gc).dat π)) u)
  rw [ArtinGaloisProofs.a12_as.Apm_neg_one_eq_Apm_one_twist _ (off (P ∪ S') a') (ArtinGaloisProofs.a12_as.twOf w) (fun p hs => by unfold ArtinGaloisProofs.a12_as.twOf; rw [if_neg hs])
    (fun p hs => ArtinGaloisProofs.a12_as.twOf_bar w p hs) (twist_off T gc Tw n P (P ∪ S') Finset.subset_union_left w π π' hd) u,
    ArtinGaloisProofs.a12_as.Apm_off_union_eq_mul_exp hax (fun s hs => hIn k s hs) a' K₁ _ hθ ha'' P S' 1 u hu, hFe' u hu]
  simp only [mul_assoc]
  congr

theorem asaiHolomorphicQuotientGrowth_of_plus (h : AsaiPlusGrowthQuotient) (hIn : InSum) : AsaiHolomorphicQuotientGrowth := by
  intro hI hSubgroupTreeOfCharts hB41 hTwA
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n c π
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact h hI hSubgroupTreeOfCharts hB41 hTwA k k' L K hS T gc hk Tw n π
  obtain ⟨w, P, hw⟩ := hTwA k k' L K hS T gc hk
  obtain ⟨Cw, hCw⟩ := hw ((base T).rank π)
  obtain ⟨π', hr, -, hd⟩ := hCw π le_rfl
  obtain ⟨S', I, M, hI', hM, hIM, C, hC, hIb, hMb⟩ := h hI hSubgroupTreeOfCharts hB41 hTwA k k' L K hS T gc hk Tw n π'
  rw [hr] at hI' hM hIb hMb
  obtain ⟨K₁, hK₁⟩ := dat_bound T gc Tw n hB41 hk ((base T).rank π)
  have hax : (base T).toPlaces.HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
  have hθ : 0 < th ((base T).rank π) := by unfold th; positivity
  set a' := (W0 T Tw n gc).dat π'
  have ha' : ∀ p, ‖off S' a' p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) :=
    fun p => (ArtinGaloisProofs.a12_as.norm_off_le S' a' p).trans (hK₁ π' hr.le p)
  have ha'' : ∀ p, ‖a' p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) := fun p => hK₁ π' hr.le p
  have hE := ArtinGaloisProofs.a12_as.exS_diff hax (P \ S') 1 (off S' a') K₁ _ ha'
  obtain ⟨CE, hCE⟩ := ArtinGaloisProofs.a12_as.exS_bound hax (P \ S') 1 (off S' a') K₁ _ ha' hθ
  set C₂ := C * Real.exp (max CE 0) with hC₂
  have hC₂C : C ≤ C₂ := le_mul_of_one_le_right hC.le (Real.one_le_exp (le_max_right _ _))
  refine ⟨P ∪ S', fun u => I u * Complex.exp (-ArtinGaloisProofs.a12_as.exS (P \ S') 1 (off S' a') u), M,
    hI'.mul (Complex.differentiable_exp.comp_differentiableOn hE.neg), hM, fun u hu => ?_, C₂, by positivity,
    fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
  · show I u * Complex.exp (-ArtinGaloisProofs.a12_as.exS (P \ S') 1 (off S' a') u) =
      M u * (u * Apm (-1) (sh (off (P ∪ S') ((W0 T Tw n gc).dat π)) u))
    rw [ArtinGaloisProofs.a12_as.Apm_neg_one_eq_Apm_one_twist _ (off (P ∪ S') a') (ArtinGaloisProofs.a12_as.twOf w) (fun p hs => by unfold ArtinGaloisProofs.a12_as.twOf; rw [if_neg hs])
      (fun p hs => ArtinGaloisProofs.a12_as.twOf_bar w p hs) (twist_off T gc Tw n P (P ∪ S') Finset.subset_union_left w π π' hd) u,
      ArtinGaloisProofs.a12_as.Apm_off_union_eq_mul_exp hax (fun s hs => hIn k s hs) a' K₁ _ hθ ha'' P S' 1 u hu, hIM u hu]
    simp only [mul_assoc]
    congr
  · have h2 : ‖Complex.exp (-ArtinGaloisProofs.a12_as.exS (P \ S') 1 (off S' a') u)‖ ≤ Real.exp (max CE 0) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
      rw [norm_neg]; exact (hCE u hu1).trans (le_max_left _ _)
    show ‖I u * Complex.exp (-ArtinGaloisProofs.a12_as.exS (P \ S') 1 (off S' a') u)‖ ≤ C₂ * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8)
    rw [norm_mul, hC₂]
    calc ‖I u‖ * ‖Complex.exp (-ArtinGaloisProofs.a12_as.exS (P \ S') 1 (off S' a') u)‖ ≤
          (C * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8)) * Real.exp (max CE 0) :=
          mul_le_mul (hIb u hu1 hu2) h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · obtain ⟨r, hr0, hrϑ, hrM⟩ := hMb u hu1 hu2
    refine ⟨r, hr0, hrϑ, fun z hz => le_trans ?_ (hrM z hz)⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hC₂C) (Real.exp_pos _).le

theorem assembleP (hOff : PartialAsaiPlusContinuation) (hGr : AsaiPlusGrowthQuotient) : ArtinGalois.BaseChangeLemmaOfInputs.GAs :=
  assemble (off_of hOff inSum_holds) (asaiHolomorphicQuotientGrowth_of_plus hGr inSum_holds) inSum_holds

end ArtinGaloisProofs.a12_as
