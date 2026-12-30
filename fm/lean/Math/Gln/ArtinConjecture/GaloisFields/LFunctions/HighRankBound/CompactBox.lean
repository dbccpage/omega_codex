import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.ParametricIntegralHolomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def box (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc (-3 * W.H c i) (3 * W.H c i)
def lineConfiguration (σ : ℝ) {k : ℕ} (π : Fin k → B.Form) (t : Fin k → ℝ) : List (Ptc B) :=
  List.ofFn fun a => (π a, (σ : ℂ) + t a * I)
def clampHeight (H t : ℝ) : ℝ := max (-3 * H) (min (3 * H) t)
def cl (H σ : ℝ) (cf : List (Ptc B)) : List (Ptc B) := cf.map fun ξ => (ξ.1, (σ : ℂ) + (clampHeight H ξ.2.im : ℝ) * I)
def rankCutClamp (σ : ℝ) (Ψ : List (Ptc B) → ℂ) : List (Ptc B) → ℂ :=
  fun cf => if rkL cf ≤ c.R then Ψ (cl (W.H c i) σ cf) else 0

variable {W c i}

lemma isCompact_box (k : ℕ) : IsCompact (box W c i k) := isCompact_univ_pi fun _ => isCompact_Icc

lemma rank_lineConfiguration (σ : ℝ) {k : ℕ} (π : Fin k → B.Form) (t : Fin k → ℝ) :
    rkL (lineConfiguration σ π t) = ∑ a, B.rank (π a) := by
  simp [rkL, lineConfiguration, List.map_ofFn, List.sum_ofFn, Function.comp_def]

lemma clampHeight_mem (H t : ℝ) (hH : 0 ≤ H) : clampHeight H t ∈ Set.Icc (-3 * H) (3 * H) := by
  unfold clampHeight; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clampHeight_of_mem {H t : ℝ} (ht : t ∈ Set.Icc (-3 * H) (3 * H)) : clampHeight H t = t := by
  unfold clampHeight; rw [min_eq_right ht.2, max_eq_right ht.1]

lemma continuous_clampHeight (H : ℝ) : Continuous (clampHeight H) := by
  unfold clampHeight; fun_prop

lemma clamp_lineConfiguration (σ : ℝ) {k : ℕ} (π : Fin k → B.Form) (t : Fin k → ℝ) :
    cl (W.H c i) σ (lineConfiguration σ π t) = lineConfiguration σ π (fun a => clampHeight (W.H c i) (t a)) := by
  simp [cl, lineConfiguration, List.map_ofFn, Function.comp_def]

lemma cl_any (H σ : ℝ) (cf : List (Ptc B)) :
    cl H σ cf = lineConfiguration σ (fun a : Fin cf.length => (cf.get a).1) (fun a => clampHeight H (cf.get a).2.im) := by
  unfold cl lineConfiguration
  conv_lhs => rw [← List.ofFn_get cf]
  rw [List.map_ofFn]; rfl

lemma clampHeight_mem_box (hH : 0 ≤ W.H c i) {k : ℕ} (t : Fin k → ℝ) :
    (fun a => clampHeight (W.H c i) (t a)) ∈ box W c i k :=
  fun a _ => clampHeight_mem _ _ hH

lemma clampHeight_eq_of_mem_box {k : ℕ} {t : Fin k → ℝ} (ht : t ∈ box W c i k) :
    (fun a => clampHeight (W.H c i) (t a)) = t := funext fun a => clampHeight_of_mem (ht a (Set.mem_univ _))

lemma nu_congr (σ : ℝ) (Φ Ψ : List (Ptc B) → ℂ)
    (h : ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
      ∀ t ∈ box W c i k, Φ (lineConfiguration σ π t) = Ψ (lineConfiguration σ π t)) :
    W.nu c i σ Φ = W.nu c i σ Ψ := by
  unfold TowerWithFamilies.nu
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  refine finsum_congr fun π => finsum_congr fun hπ => ?_
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun t ht => ?_
  have := h m π hπ.1 hπ.2 t ht
  simp only [lineConfiguration] at this
  rw [this]

lemma nu_cut (hH : 0 ≤ W.H c i) (σ : ℝ) (Φ : List (Ptc B) → ℂ) :
    W.nu c i σ Φ = W.nu c i σ (rankCutClamp W c i σ Φ) := by
  apply nu_congr
  intro k π _ hr t ht
  simp only [rankCutClamp, rank_lineConfiguration, hr, if_true, clamp_lineConfiguration, clampHeight_eq_of_mem_box ht]

lemma nu_zero (σ : ℝ) : W.nu c i σ (fun _ => 0) = 0 := by
  unfold TowerWithFamilies.nu; simp

lemma length_le_listRank {cf : List (Ptc B)} (h : ∀ ξ ∈ cf, 1 ≤ B.rank ξ.1) : cf.length ≤ rkL cf := by
  induction cf with
  | nil => simp
  | cons ξ cf ih =>
    have h1 := h ξ (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [rkL, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

structure MeasureLineHypotheses (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (σ Kν : ℝ) : Prop where
  hH : 0 ≤ W.H c i
  rk1 : ∀ π, 1 ≤ B.rank π
  poolFin : {π | W.Pool c i π}.Finite
  Kn : 0 ≤ Kν
  lin : ∀ (Φ Ψ : List (Ptc B) → ℂ) (s : ℂ), MeanValueSeriesProperties.ContinuousOnLine W c i σ Φ → MeanValueSeriesProperties.ContinuousOnLine W c i σ Ψ →
      W.nu c i σ (fun cf => s * Φ cf + Ψ cf) = s * W.nu c i σ Φ + W.nu c i σ Ψ
  fubini₄ : ∀ (U : Type) [MeasurableSpace U] (m : Measure U) [SigmaFinite m] (Φ : U → List (Ptc B) → ℂ) (b : U → ℝ),
    Integrable b m →
      (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        Measurable (fun x : U × (Fin k → ℝ) => Φ x.1 (List.ofFn fun a => (π a, σ + x.2 a * I))) ∧
        ∀ u (t : Fin k → ℝ), k ≤ c.R → (∀ a, |t a| ≤ 3 * W.H c i) →
          ‖Φ u (List.ofFn fun a => (π a, σ + t a * I))‖ ≤ b u) →
      Integrable (fun u => W.nu c i σ (Φ u)) m ∧ ∫ u, W.nu c i σ (Φ u) ∂m = W.nu c i σ fun cf => ∫ u, Φ u cf ∂m
  mass : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
    (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) → ‖Φ cf‖ ≤ b) →
      ‖W.nu c i σ Φ‖ ≤ Kν * b

variable {σ Kν : ℝ}

lemma k_le {k : ℕ} {π : Fin k → B.Form} (hrk : ∀ π, 1 ≤ B.rank π) (h : ∑ a, B.rank (π a) ≤ c.R) : k ≤ c.R := by
  have : ∑ _a : Fin k, 1 ≤ ∑ a, B.rank (π a) := Finset.sum_le_sum fun a _ => hrk (π a)
  simp at this; omega

lemma continuousOnLine_cut (X : MeasureLineHypotheses W c i σ Kν) (Ψ : List (Ptc B) → ℂ)
    (hc : ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → k ≤ c.R →
      ContinuousOn (fun t : Fin k → ℝ => Ψ (lineConfiguration σ π t)) (box W c i k)) :
    MeanValueSeriesProperties.ContinuousOnLine W c i σ (rankCutClamp W c i σ Ψ) := by
  intro k π hπ
  have e : (fun t : Fin k → ℝ => rankCutClamp W c i σ Ψ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I))) =
      fun t => if ∑ a, B.rank (π a) ≤ c.R then Ψ (lineConfiguration σ π fun a => clampHeight (W.H c i) (t a)) else 0 := by
    funext t
    have := rank_lineConfiguration σ π t
    simp only [lineConfiguration] at this
    simp only [rankCutClamp, this]
    split_ifs
    · exact congrArg Ψ (clamp_lineConfiguration σ π t)
    · rfl
  rw [e]
  split_ifs with h
  · have hk := k_le X.rk1 h
    exact (hc k π hπ hk).comp_continuous (continuous_pi fun a => (continuous_clampHeight _).comp (continuous_apply a))
      fun t => clampHeight_mem_box X.hH t
  · exact continuous_const

lemma nu_sub (X : MeasureLineHypotheses W c i σ Kν) (Φ Ψ : List (Ptc B) → ℂ) (hΦ : MeanValueSeriesProperties.ContinuousOnLine W c i σ Φ)
    (hΨ : MeanValueSeriesProperties.ContinuousOnLine W c i σ Ψ) : W.nu c i σ (fun cf => Φ cf - Ψ cf) = W.nu c i σ Φ - W.nu c i σ Ψ := by
  have := X.lin Ψ Φ (-1) hΨ hΦ
  have e : (fun cf => Φ cf - Ψ cf) = fun cf => (-1 : ℂ) * Ψ cf + Φ cf := by funext cf; ring
  rw [e, this]; ring

lemma nu_smul (X : MeasureLineHypotheses W c i σ Kν) (s : ℂ) (Φ : List (Ptc B) → ℂ) (hΦ : MeanValueSeriesProperties.ContinuousOnLine W c i σ Φ) :
    W.nu c i σ (fun cf => s * Φ cf) = s * W.nu c i σ Φ := by
  have h0 : MeanValueSeriesProperties.ContinuousOnLine W c i σ (fun _ => 0) := fun _ _ _ => continuous_const
  have := X.lin Φ (fun _ => 0) s hΦ h0
  simp only [add_zero, nu_zero] at this
  exact this

lemma cut_eq (X : MeasureLineHypotheses W c i σ Kν) (Ψ : List (Ptc B) → ℂ) (cf : List (Ptc B))
    (hcf : ∀ ξ ∈ cf, W.Pool c i ξ.1) :
    rankCutClamp W c i σ Ψ cf = 0 ∨ ∃ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) ∧ k ≤ c.R ∧
      ∃ t ∈ box W c i k, ∀ Ψ' : List (Ptc B) → ℂ, rankCutClamp W c i σ Ψ' cf = Ψ' (lineConfiguration σ π t) := by
  by_cases h : rkL cf ≤ c.R
  · right
    refine ⟨cf.length, fun a => (cf.get a).1, fun a => hcf _ (List.get_mem _ _), ?_,
      fun a => clampHeight (W.H c i) (cf.get a).2.im, clampHeight_mem_box X.hH _, ?_⟩
    · exact (length_le_listRank fun ξ _ => X.rk1 ξ.1).trans h
    · intro Ψ'; simp only [rankCutClamp, h, if_true, cl_any]
  · left; simp [rankCutClamp, h]

end ArtinGaloisProofs.A6High
