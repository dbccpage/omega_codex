import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.AuxiliaryGroupShift
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def shell (r : ℕ) (Φ : List (Ptc B) → ℂ) : List (Ptc B) → ℂ := fun cf => if rkL cf = r then Φ cf else 0

lemma listRank_clamp (H σ : ℝ) (cf : List (Ptc B)) : rkL (cl H σ cf) = rkL cf := by
  simp [rkL, cl, List.map_map, Function.comp_def]

lemma continuousOnLine_shell {σ : ℝ} (r : ℕ) {Φ : List (Ptc B) → ℂ} (h : MeanValueSeriesProperties.ContinuousOnLine W c i σ Φ) :
    MeanValueSeriesProperties.ContinuousOnLine W c i σ (shell r Φ) := by
  intro k π hπ
  by_cases hr : ∑ a, B.rank (π a) = r
  · have e : (fun t : Fin k → ℝ => shell r Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I))) =
        fun t => Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) := by
      funext t; simp only [shell, listRank_ofFn, hr, if_true]
    rw [e]; exact h k π hπ
  · have e : (fun t : Fin k → ℝ => shell r Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I))) = fun _ => 0 := by
      funext t; simp only [shell, listRank_ofFn, hr, if_false]
    rw [e]; exact continuous_const

lemma nu_finset_sum {σ Kν : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (s : Finset ℕ) (f : ℕ → List (Ptc B) → ℂ)
    (hf : ∀ j, MeanValueSeriesProperties.ContinuousOnLine W c i σ (f j)) :
    W.nu c i σ (fun cf => ∑ j ∈ s, f j cf) = ∑ j ∈ s, W.nu c i σ (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using nu_zero (W := W) (c := c) (i := i) σ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : MeanValueSeriesProperties.ContinuousOnLine W c i σ (fun cf => ∑ j ∈ s, f j cf) := fun k π hπ =>
      continuous_finsetSum _ fun j _ => hf j k π hπ
    have := X.lin (f a) (fun cf => ∑ j ∈ s, f j cf) 1 (hf a) hs
    simp only [one_mul] at this
    rw [this, ih]

lemma nu_shells {σ Kν : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (Φ : List (Ptc B) → ℂ) (h : MeanValueSeriesProperties.ContinuousOnLine W c i σ Φ) :
    W.nu c i σ Φ = ∑ r ∈ Finset.range (c.R + 1), W.nu c i σ (shell r Φ) := by
  rw [← nu_finset_sum X _ _ fun r => continuousOnLine_shell r h]
  apply nu_congr
  intro k π _ hr t _
  simp only [shell]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, rank_lineConfiguration, Nat.lt_succ_of_le hr]

lemma shell_bound {σ Kν KM Xp : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hXp : 1 ≤ Xp) (hσ : 0 ≤ σ) (hKM : 0 ≤ KM)
    (hJetProductMassStatement : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
        ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) → ‖W.nu c i σ Φ‖ ≤ KM * Xp ^ (-(r : ℝ) * σ) * b)
    (Ψ : List (Ptc B) → ℂ)
    (hc : ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → k ≤ c.R →
      ContinuousOn (fun t : Fin k → ℝ => Ψ (lineConfiguration σ π t)) (box W c i k))
    (q : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hb : ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R → ∀ t ∈ box W c i k,
      ‖Ψ (lineConfiguration σ π t)‖ ≤ B₀ * Xp ^ (-((q - ∑ a, B.rank (π a) : ℕ) : ℝ) * σ)) :
    ‖W.nu c i σ Ψ‖ ≤ (c.R + 1) * (KM * B₀ * Xp ^ (-(q : ℝ) * σ)) := by
  rw [nu_cut X.hH σ Ψ, nu_shells X _ (continuousOnLine_cut X Ψ hc)]
  refine (norm_sum_le _ _).trans ?_
  have hsum : ∑ _r ∈ Finset.range (c.R + 1), KM * B₀ * Xp ^ (-(q : ℝ) * σ) =
      (c.R + 1) * (KM * B₀ * Xp ^ (-(q : ℝ) * σ)) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hX0 : 0 < Xp := by linarith
  refine (hJetProductMassStatement _ (B₀ * Xp ^ (-((q - r : ℕ) : ℝ) * σ)) r fun cf hcf => ⟨?_, fun hlt => ?_⟩).trans ?_
  · simp only [shell]
    split_ifs with h1
    · by_cases h2 : rkL cf ≤ c.R
      · obtain ⟨k, π, hπ, hk, t, ht, he⟩ := cut_pos X h2 fun ξ h => (hcf ξ h).1
        rw [he]
        have hrk : ∑ a, B.rank (π a) = r := by
          have e1 := he (fun l => (rkL l : ℂ))
          simp only [rankCutClamp, h2, if_true, listRank_clamp] at e1
          rw [← rank_lineConfiguration σ π t, ← h1]; exact_mod_cast e1.symm
        have := hb k π hπ (by rw [hrk]; rw [← h1]; exact h2) t ht
        rw [hrk] at this; exact this
      · rw [cut_zero h2, norm_zero]; positivity
    · rw [norm_zero]; positivity
  · simp only [shell]; rw [if_neg (by omega)]
  · rw [← mul_assoc, mul_assoc KM, mul_comm (Xp ^ _) B₀, ← mul_assoc, mul_assoc (KM * B₀)]
    gcongr
    rw [← Real.rpow_add hX0]
    apply Real.rpow_le_rpow_of_exponent_le hXp
    have : (q : ℝ) ≤ (r : ℝ) + ((q - r : ℕ) : ℝ) := by
      have : q ≤ r + (q - r) := by omega
      exact_mod_cast this
    nlinarith

end ArtinGaloisProofs.A6High
