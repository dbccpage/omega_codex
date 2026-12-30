import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FormCoefficientDecay
import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.Symmetries
set_option autoImplicit false
open NumberField Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4b
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem summable_primePowerNorm_rpow_neg {B : Places} (h : B.HasBoundedNormMultiplicity) {s : ℝ} (hs : 1 < s) :
    Summable fun p : B.P => (nm p : ℝ) ^ (-s) := by
  obtain ⟨-, M, hM⟩ := h
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-s) := Real.summable_nat_rpow.2 (by linarith)
  refine summable_of_sum_le (c := M * ∑' n : ℕ, (n : ℝ) ^ (-s)) (fun p => by positivity) fun u => ?_
  have e := Finset.sum_comp (s := u) (fun n : ℕ => (n : ℝ) ^ (-s)) (fun p => nm p)
  rw [e]
  calc ∑ b ∈ u.image (fun p => nm p), (u.filter fun a => nm a = b).card • (b : ℝ) ^ (-s)
        ≤ ∑ b ∈ u.image (fun p => nm p), (M : ℝ) * (b : ℝ) ^ (-s) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [nsmul_eq_mul]
          have hc : (u.filter fun a => nm a = b).card ≤ M := by
            rw [← Set.ncard_coe_finset]
            refine (Set.ncard_le_ncard (fun p hp => ?_) (hM b).1).trans (hM b).2
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
            exact hp.2
          gcongr
    _ = M * ∑ b ∈ u.image (fun p => nm p), (b : ℝ) ^ (-s) := by rw [Finset.mul_sum]
    _ ≤ M * ∑' n : ℕ, (n : ℝ) ^ (-s) := by
          gcongr
          exact hsum.sum_le_tsum _ fun i _ => by positivity

theorem DL_eq_of_DD_eq {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (F : ℂ → ℂ)
    (h : ∀ z : ℂ, 0 < z.re → W.DD π π' z = (if π = π' then z / (z + 1) else 1) * F z) :
    ∀ z : ℂ, 0 < z.re → W.DL π π' z = F z := by
  intro z hz
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have hz1 : z + 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e; simp at this; linarith
  unfold TowerWithFamilies.DL
  rw [h z hz]
  by_cases he : π = π'
  · simp only [if_pos he]; field_simp
  · simp only [if_neg he, one_mul]

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem continuedRankinSelberg_holomorphic_and_eq (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Dt : WeightMassData T Tw)
    (π π' : (base T).Form) (g : ℂ → ℂ) (hg : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) π π' g) :
    AnalyticOnNhd ℂ ((worldOfWeightMass T Tw n gc Dt).DD π π')
        {z | -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) < z.re} ∧
      ∀ z : ℂ, 0 < z.re → (worldOfWeightMass T Tw n gc Dt).DD π π' z = (if π = π' then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) z) (Places.st (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π'))) := by
  have hr1 : (1 : ℝ) ≤ (max ((base T).rank π) ((base T).rank π') : ℝ) := by
    have : 1 ≤ (base T).rank π := π.out.1.pos
    exact_mod_cast le_max_of_le_left this
  have hx0 : -1 ≤ -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) := by
    rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]; nlinarith
  let G : ℂ → ℂ := fun z => if π = π' then g z / (z + 1) else g z
  have hGa : AnalyticOnNhd ℂ G {z | -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) < z.re} := by
    intro z hz
    have hz' : -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) < z.re := hz
    have hz1 : z + 1 ≠ 0 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    have ha : AnalyticAt ℂ g z := hg.1.analyticAt z
    by_cases he : π = π'
    · simp only [G, if_pos he]
      exact ha.div (analyticAt_id.add analyticAt_const) hz1
    · simp only [G, if_neg he]; exact ha
  have hGe : ∀ z : ℂ, 0 < z.re → G z = (if π = π' then z / (z + 1) else 1) *
      Places.D (Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) z) (Places.st (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π'))) := by
    intro z hz
    have h := hg.2 z hz
    change g z = (if π = π' then z else 1) *
      Places.D (Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) z) (Places.st (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π'))) at h
    by_cases he : π = π'
    · simp only [G, if_pos he] at h ⊢; rw [h]; ring
    · simp only [G, if_neg he] at h ⊢; exact h
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) < z.re} ∧
      ∀ z : ℂ, 0 < z.re → G z = (if π = π' then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) z) (Places.st (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π'))) :=
    ⟨G, hGa, hGe⟩
  have hDD : (worldOfWeightMass T Tw n gc Dt).DD π π' = hex.choose := by
    funext z
    show DDc (base T) (PlacesOfRealSubfield Tw) π π' z = _
    unfold DDc
    exact dif_pos hex
  rw [hDD]
  exact hex.choose_spec

end ArtinGaloisProofs.a4b
