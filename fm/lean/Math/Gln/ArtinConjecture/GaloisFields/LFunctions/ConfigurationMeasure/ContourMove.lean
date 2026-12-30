import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.GaussianDecay
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.RegularityAndShear
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Move
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

def dc (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {k : ℕ} (π : Fin k → B.Form) (s : Fin k → ℂ) : ℂ :=
  (∏ a, ∏ b, if a < b then W.pf 0 (π a, s a) (π b, s b) else 1) * (∏ a, W.ω i (π a) (s a) * W.χ c i (s a))

def itg (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {k : ℕ} (π : Fin k → B.Form) (Φ : List (Ptc B) → ℂ)
    (w : ℂ) (t : Fin k → ℝ) : ℂ :=
  dc W c i π (fun a => w + t a * I) * Φ (List.ofFn fun a => (π a, w + t a * I))

lemma contourIntegrand_eq_density_mul (i : W.Fam) {k : ℕ} (π : Fin k → B.Form) (Φ : List (Ptc B) → ℂ) (σ : ℝ) (t : Fin k → ℝ) :
    itg W c i π Φ σ t = ArtinGaloisProofs.ConfigMeasureFubini.dens W c i σ π t * Φ (List.ofFn fun a => (π a, σ + t a * I)) := rfl

lemma differentiableAt_DL (ax : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {z : ℂ}
    (h1 : -c.ϑ ≤ z.re) (h0 : z.re ≠ 0) : DifferentiableAt ℂ (W.DL π π') z := by
  have hd := (ax.a4.hol π π' h h' z h1).differentiableAt
  by_cases e : π = π'
  · have : W.DL π π' = fun u => W.DD π π' u * (u + 1) / u := by funext u; simp [TowerWithFamilies.DL, e]
    rw [this]
    exact (hd.mul (differentiableAt_id.add_const _)).div differentiableAt_id fun h => h0 (by simp [show z = 0 from h])
  · have : W.DL π π' = fun u => W.DD π π' u := by funext u; simp [TowerWithFamilies.DL, e]
    rwa [this]

lemma differentiableAt_dc_shift (ax : W.Ax c) (i : W.Fam) {k : ℕ} (π : Fin k → B.Form) (hp : ∀ a, W.Pool c i (π a))
    (t : Fin k → ℝ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re ≤ 2 * c.y) :
    DifferentiableAt ℂ (fun w => dc W c i π fun a => w + t a * I) w := by
  have hθ := ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c
  have hy : w.re ≤ c.ϑ / 10 := by unfold Consts.y at h1; linarith
  unfold dc
  refine (DifferentiableAt.fun_finsetProd fun a _ => DifferentiableAt.fun_finsetProd fun b _ => ?_).mul
    (DifferentiableAt.fun_finsetProd fun a _ => ?_)
  · split_ifs with h
    · have e : (fun v : ℂ => W.pf 0 (π a, v + t a * I) (π b, v + t b * I)) = fun v =>
          W.DL (B.star (π a)) (π b) (0 - (v + t a * I) - (v + t b * I)) *
          W.DL (π a) (B.star (π b)) (0 + (v + t a * I) + (v + t b * I)) *
          ((W.DL (π a) (π b) (t a * I - t b * I))⁻¹ * (W.DL (π b) (π a) (t b * I - t a * I))⁻¹) := by
        funext v
        simp only [TowerWithFamilies.pf, zero_add, add_sub_add_left_eq_sub, mul_assoc]
      rw [e]
      refine (DifferentiableAt.mul ?_ ?_).mul_const _
      · exact (differentiableAt_DL ax (pool_star ax (hp a)).1 (hp b).1 (by simp; linarith) (by simp; linarith)).comp w
          (f := fun v : ℂ => 0 - (v + t a * I) - (v + t b * I)) (by fun_prop)
      · exact (differentiableAt_DL ax (hp a).1 (pool_star ax (hp b)).1 (by simp; linarith) (by simp; linarith)).comp w
          (f := fun v : ℂ => 0 + (v + t a * I) + (v + t b * I)) (by fun_prop)
    · exact differentiableAt_const _
  · refine DifferentiableAt.mul ?_ ((ArtinGaloisProofs.ConfigMeasureFubini.chi_diff i).differentiableAt.comp w (f := fun v => v + t a * I) (by fun_prop))
    exact (ax.a5.ωhol i (π a) (hp a).1 _ ⟨by simpa using h0, by simpa using h1⟩).differentiableAt.comp w
      (f := fun v => v + t a * I) (by fun_prop)

lemma continuous_contourIntegrand (ax : W.Ax c) (i : W.Fam) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : σ' ≤ 2 * c.y) {k : ℕ} (π : Fin k → B.Form)
    (hp : ∀ a, W.Pool c i (π a)) (Φ : List (Ptc B) → ℂ)
    (hΦ : ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a)))
      {s | ∀ a, σ ≤ (s a).re ∧ (s a).re ≤ σ'}) :
    Continuous fun x : Set.Icc σ σ' × (Fin k → ℝ) => itg W c i π Φ ((x.1 : ℝ) : ℂ) x.2 := by
  have hθ := ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c
  have hy : σ' ≤ c.ϑ / 10 := by unfold Consts.y at hσ'; linarith
  unfold itg dc
  refine ((continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_).mul
    (continuous_finsetProd _ fun a _ => ?_)).mul (hΦ.comp_continuous (by fun_prop) fun x a => by simp [x.1.2.1, x.1.2.2])
  · by_cases e : a < b
    · simp only [if_pos e, TowerWithFamilies.pf]
      refine (((ArtinGaloisProofs.ConfigMeasureFubini.continuous_DL_comp ax (pool_star ax (hp a)).1 (hp b).1 _ (by fun_prop) ?_ ?_).mul
        (ArtinGaloisProofs.ConfigMeasureFubini.continuous_DL_comp ax (hp a).1 (pool_star ax (hp b)).1 _ (by fun_prop) ?_ ?_)).mul
        (ArtinGaloisProofs.ConfigMeasureFubini.continuous_DL_inv_comp ax (hp a).1 (hp b).1 _ (by fun_prop) ?_)).mul
        (ArtinGaloisProofs.ConfigMeasureFubini.continuous_DL_inv_comp ax (hp b).1 (hp a).1 _ (by fun_prop) ?_)
      all_goals intro x
      all_goals simp
      all_goals linarith [x.1.2.1, x.1.2.2]
    · simp only [if_neg e]
      exact continuous_const
  · refine ((ax.a5.ωhol i (π a) (hp a).1).continuousOn.comp_continuous (by fun_prop) fun x => ?_).mul
      ((ArtinGaloisProofs.ConfigMeasureFubini.chi_diff i).continuous.comp (by fun_prop))
    simp
    constructor <;> linarith [x.1.2.1, x.1.2.2]

lemma norm_dc_le_at_endpoint (ax : W.Ax c) (i : W.Fam) {P : ℝ} (hP : 1 ≤ P) {k : ℕ} (π : Fin k → B.Form)
    (hp : ∀ a, W.Pool c i (π a))
    (hom : ∀ a, ∀ s : ℂ, W.ι i ≤ s.re → s.re ≤ 2 * c.y → |s.im| ≤ 3 * W.H c i → ‖W.ω i (π a) s‖ ≤ P)
    (hDL : ∀ ρ ρ', W.Pool c i ρ → W.Pool c i ρ' →
      (∀ z : ℂ, W.ι i ≤ |z.re| → |z.re| ≤ c.ϑ → |z.im| ≤ 6 * W.H c i → ‖W.DL ρ ρ' z‖ ≤ P) ∧
      ∀ z : ℂ, z.re = 0 → |z.im| ≤ 6 * W.H c i → ‖(W.DL ρ ρ' z)⁻¹‖ ≤ P)
    {x : ℝ} (hx : W.ι i ≤ x) (hx' : x ≤ 2 * c.y) (t : Fin k → ℝ) (ht : ∀ a, |t a| ≤ 3 * W.H c i)
    (hend : ∃ a, |t a| = 3 * W.H c i) :
    ‖dc W c i π fun a => x + t a * I‖ ≤ (8 * P * W.H c i) ^ (4 * k * k + k) * Real.exp (-(W.H c i) ^ 2 / 4) := by
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  have hθ := ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c
  have hy : x ≤ c.ϑ / 10 := by unfold Consts.y at hx'; linarith
  have hι : 0 < W.ι i := one_div_pos.2 (L_pos ax i)
  set S := 8 * P * W.H c i with hS
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have hPS : P ≤ S := by rw [hS]; nlinarith
  have im6 : ∀ a b : Fin k, |t a| + |t b| ≤ 6 * W.H c i := fun a b => by linarith [ht a, ht b]
  have h1 : ‖∏ a, ∏ b, if a < b then W.pf 0 (π a, (x : ℂ) + t a * I) (π b, (x : ℂ) + t b * I) else 1‖ ≤ S ^ (4 * k * k) := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] : (∏ _a : Fin k, S ^ (4 * k)) = _)
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] : (∏ _b : Fin k, S ^ 4) = _)
    have hs := abs_le.1 (ht a)
    have hs' := abs_le.1 (ht b)
    split_ifs
    · simp only [TowerWithFamilies.pf, norm_mul]
      calc _ ≤ P * P * P * P := by
            gcongr
            · refine (hDL _ _ (pool_star ax (hp a)) (hp b)).1 _ ?_ ?_ ?_
              · simp; rw [abs_of_nonpos (by linarith)]; linarith
              · simp; rw [abs_of_nonpos (by linarith)]; linarith
              · simp; rw [abs_le]; constructor <;> linarith
            · refine (hDL _ _ (hp a) (pool_star ax (hp b))).1 _ ?_ ?_ ?_
              · simp; rw [abs_of_nonneg (by linarith)]; linarith
              · simp; rw [abs_of_nonneg (by linarith)]; linarith
              · simp; rw [abs_le]; constructor <;> linarith
            · refine (hDL _ _ (hp a) (hp b)).2 _ (by simp) ?_
              simp; rw [abs_le]; constructor <;> linarith
            · refine (hDL _ _ (hp b) (hp a)).2 _ (by simp) ?_
              simp; rw [abs_le]; constructor <;> linarith
        _ = P ^ 4 := by ring
        _ ≤ S ^ 4 := by gcongr
    · simpa using one_le_pow₀ hS1
  obtain ⟨a₀, ha₀⟩ := hend
  have hchi := fun a => ArtinGaloisProofs.ConfigMeasureFubini.chi_bound ax i ((x : ℂ) + t a * I)
    (by simp; rw [abs_of_nonneg (by linarith)]; linarith [theta_le ax])
  have h2 : ‖∏ a, W.ω i (π a) ((x : ℂ) + t a * I) * W.χ c i ((x : ℂ) + t a * I)‖ ≤
      S ^ k * Real.exp (-(W.H c i) ^ 2 / 4) := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
      (g := fun a => S * if a = a₀ then Real.exp (-(W.H c i) ^ 2 / 4) else 1) fun a _ => ?_).trans_eq ?_
    · rw [norm_mul]
      have hw := hom a ((x : ℂ) + t a * I) (by simpa using hx) (by simpa using hx') (by simpa using ht a)
      split_ifs with e
      · refine (mul_le_mul hw ((hchi a).2 (by simp [e, ha₀]; linarith)) (norm_nonneg _) (by linarith)).trans_eq ?_
        rw [hS]; ring
      · refine (mul_le_mul hw (hchi a).1 (norm_nonneg _) (by linarith)).trans ?_
        rw [hS]; nlinarith
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_ite_eq']
      simp
  unfold dc
  rw [norm_mul, pow_add, mul_assoc]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

lemma box_move (ax : W.Ax c) (i : W.Fam) {σ σ' : ℝ} (hσ : 0 < σ) (hle : σ ≤ σ') (hσ' : σ' ≤ 2 * c.y) {k : ℕ}
    (π : Fin (k + 1) → B.Form) (hp : ∀ a, W.Pool c i (π a)) (Φ : List (Ptc B) → ℂ)
    (hΦ : ContinuousOn (fun s : Fin (k + 1) → ℂ => Φ (List.ofFn fun a => (π a, s a)))
      {s | ∀ a, σ ≤ (s a).re ∧ (s a).re ≤ σ'})
    (hΦd : ∀ t : Fin (k + 1) → ℝ,
      DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I))) {w | σ < w.re ∧ w.re < σ'})
    {E : ℝ} (hE : 0 ≤ E) (hend : ∀ x : ℝ, σ ≤ x → x ≤ σ' → ∀ t ∈ ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1),
      (∃ a, |t a| = 3 * W.H c i) → ‖itg W c i π Φ x t‖ ≤ E) :
    ‖(∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1), itg W c i π Φ σ t) - ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1), itg W c i π Φ σ' t‖ ≤
      2 * (σ' - σ) * E * ((1 + 12 * W.H c i) ^ 2) ^ (k + 1) := by
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  have hc := continuous_contourIntegrand ax i hσ hσ' π hp Φ hΦ
  have hJ : Continuous fun x : Set.Icc σ σ' =>
      ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1), itg W c i π Φ ((x : ℝ) : ℂ) t :=
    continuous_parametric_integral_of_continuous
      (f := fun (x : Set.Icc σ σ') t => itg W c i π Φ ((x : ℝ) : ℂ) t) hc (ArtinGaloisProofs.ConfigMeasureFubini.box_compact i (k + 1))
  obtain ⟨J, hJc, hJe⟩ : ∃ J : ℝ → ℂ, Continuous J ∧
      ∀ x ∈ Set.Icc σ σ', J x = ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1), itg W c i π Φ x t :=
    ⟨_, hJ.comp (continuous_projIcc (h := hle)), fun x hx => by rw [Function.comp_apply, Set.projIcc_of_mem hle hx]⟩
  rw [← hJe σ ⟨le_rfl, hle⟩, ← hJe σ' ⟨hle, le_rfl⟩]
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun δ => ‖J (σ + δ) - J (σ' - δ)‖) ?_ ?_
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hg : Continuous fun δ : ℝ => ‖J (σ + δ) - J (σ' - δ)‖ := by fun_prop
    simpa using hg.tendsto 0
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (σ' - σ) / 2 by linarith)] with δ hδ
  obtain ⟨hd0, hd1⟩ := hδ
  rw [hJe (σ + δ) ⟨by linarith, by linarith⟩, hJe (σ' - δ) ⟨by linarith, by linarith⟩]
  let F : (Fin (k + 1) → ℂ) → ℂ := fun s => dc W c i π (fun a => s a + (σ + δ : ℝ)) *
    Φ (List.ofFn fun a => (π a, s a + (σ + δ : ℝ)))
  let P : (Fin (k + 1) → ℝ) → ℂ → Fin (k + 1) → ℂ := fun t w a =>
    (t a : ℂ) * I + if a ∈ (Finset.univ : Finset (Fin (k + 1))) then w else 0
  have hF : ∀ t w, F (P t w) = itg W c i π Φ (w + (σ + δ : ℝ)) t := by
    intro t w
    have e : (fun a => P t w a + ((σ + δ : ℝ) : ℂ)) = fun a => w + ((σ + δ : ℝ) : ℂ) + t a * I := by
      funext a
      simp only [P, Finset.mem_univ, if_true]
      ring
    have e' : (fun a => (π a, P t w a + ((σ + δ : ℝ) : ℂ))) = fun a => (π a, w + ((σ + δ : ℝ) : ℂ) + t a * I) := by
      funext a; rw [congrFun e a]
    simp only [F, itg, e, e']
  have hcs : ∀ x ∈ Set.Icc σ σ', Continuous fun t => itg W c i π Φ (x : ℝ) t := fun x hx =>
    Continuous.comp (g := fun z : Set.Icc σ σ' × (Fin (k + 1) → ℝ) => itg W c i π Φ ((z.1 : ℝ) : ℂ) z.2)
      (f := fun t => ((⟨x, hx⟩ : Set.Icc σ σ'), t)) hc (by fun_prop)
  have key := ArtinGalois.FactorConvergenceClaims.shear_holds (k + 1) Finset.univ (fun _ => -3 * W.H c i) (fun _ => 3 * W.H c i) F
    (σ' - σ - 2 * δ) E (by linarith) hE Finset.univ_nonempty
  change (∀ x ∈ ({0, σ' - σ - 2 * δ} : Set ℝ), IntegrableOn (fun t => F (P t x)) (ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1))) →
    (∀ t, ∃ U : Set ℂ, IsOpen U ∧ (∀ w : ℂ, 0 ≤ w.re → w.re ≤ σ' - σ - 2 * δ → w ∈ U) ∧
      DifferentiableOn ℂ (fun w => F (P t w)) U) →
    (∀ t ∈ ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1), (∃ a ∈ (Finset.univ : Finset (Fin (k + 1))), t a = -3 * W.H c i ∨ t a = 3 * W.H c i) →
      ∀ x : ℝ, 0 ≤ x → x ≤ σ' - σ - 2 * δ → ‖F (P t x)‖ ≤ E) →
    ‖(∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1), F (P t 0)) - ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i (k + 1), F (P t ((σ' - σ - 2 * δ : ℝ) : ℂ))‖ ≤
      2 * (σ' - σ - 2 * δ) * E * ∏ _a : Fin (k + 1), (1 + 2 * |3 * W.H c i - -3 * W.H c i|) ^ 2 at key
  simp only [hF] at key
  have k1 := key ?_ ?_ ?_
  · rw [zero_add, show ((σ' - σ - 2 * δ : ℝ) : ℂ) + ((σ + δ : ℝ) : ℂ) = ((σ' - δ : ℝ) : ℂ) by push_cast; ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_nonneg (show 0 ≤ 3 * W.H c i - -3 * W.H c i by linarith),
      show 1 + 2 * (3 * W.H c i - -3 * W.H c i) = 1 + 12 * W.H c i by ring] at k1
    exact k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE) (by positivity))
  · intro x hx
    rw [← Complex.ofReal_add]
    refine (hcs _ ?_).continuousOn.integrableOn_compact (ArtinGaloisProofs.ConfigMeasureFubini.box_compact i (k + 1))
    rcases hx with rfl | hx
    · constructor <;> linarith
    · rw [Set.mem_singleton_iff] at hx
      subst hx; constructor <;> linarith
  · intro t
    refine ⟨{w | σ < (w + ((σ + δ : ℝ) : ℂ)).re ∧ (w + ((σ + δ : ℝ) : ℂ)).re < σ'}, ?_, fun w h0 h1 => ?_, ?_⟩
    · have hg : Continuous fun w : ℂ => (w + ((σ + δ : ℝ) : ℂ)).re := by fun_prop
      exact (isOpen_lt continuous_const hg).inter (isOpen_lt hg continuous_const)
    · constructor <;> simp <;> linarith
    · intro w hw
      have hd := (differentiableAt_dc_shift ax i π hp t (w := w + ((σ + δ : ℝ) : ℂ)) (by linarith [hw.1]) (by linarith [hw.2])).mul
        ((hΦd t).differentiableAt (((isOpen_lt continuous_const continuous_re).inter
          (isOpen_lt continuous_re continuous_const)).mem_nhds hw))
      exact (hd.comp w (f := fun v => v + ((σ + δ : ℝ) : ℂ)) (by fun_prop)).differentiableWithinAt
  · rintro t ht ⟨a, -, ha⟩ x h0 h1
    rw [← Complex.ofReal_add]
    refine hend _ (by linarith) (by linarith) t ht ⟨a, ?_⟩
    rcases ha with ha | ha <;> rw [ha] <;> simp [abs_of_nonneg (show 0 ≤ W.H c i by linarith)]

end ArtinGaloisProofs.A6Move

open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies in
theorem ArtinGalois.MeanValueTheory.move_holds : ArtinGalois.MeanValueTheory.Move := by
  intro _ _ B c W ax m
  obtain ⟨Q, e, T₀, hQ, hs⟩ := ArtinGaloisProofs.A6Move.sizes ax
  let M := 4 * c.R * c.R + 4 * c.R
  let n := (e + 1) * M + W.N * m
  refine ⟨((c.R : ℝ) + 1) * 2 * (104 * Q) ^ M * (4 ^ n * n.factorial), T₀, by positivity, fun i hi => ?_⟩
  intro σ σ' hι hle hσ' Φ b hb hreg
  obtain ⟨hcnt, hf⟩ := hs i hi
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  have hσ : 0 < σ := (one_div_pos.2 (ArtinGaloisProofs.A6Move.L_pos ax i)).trans_le hι
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb [] (by simp))
  set P := Q * W.H c i ^ e with hPd
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hH)
  set G := 104 * Q * W.H c i ^ (e + 1) with hGd
  have hG' : G = 13 * W.H c i * (8 * P) := by rw [hGd, hPd, pow_succ]; ring
  have hG : 1 ≤ G := by rw [hG']; nlinarith
  set X := Real.exp (-(W.H c i) ^ 2 / 4) with hX
  set Z := 2 * b * X * G ^ M with hZ
  have hk : ∀ k ∈ Finset.range (c.R + 1), ‖((k.factorial : ℂ) * (2 * Real.pi) ^ k)⁻¹ *
      (∑ π ∈ (ArtinGaloisProofs.ConfigMeasureFubini.finite_tup ax i k).toFinset, ((∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i k, ArtinGaloisProofs.A6Move.itg W c i π Φ σ t) -
        ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i k, ArtinGaloisProofs.A6Move.itg W c i π Φ σ' t))‖ ≤ Z := by
    intro k hk
    have hkR : k ≤ c.R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [norm_mul]
    have hco : ‖((k.factorial : ℂ) * (2 * Real.pi) ^ k)⁻¹‖ ≤ 1 := by
      have : 1 ≤ (k.factorial : ℝ) * (2 * Real.pi) ^ k :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast k.factorial_pos) (one_le_pow₀ (by linarith [Real.pi_gt_three]))
      simpa [abs_of_pos Real.pi_pos] using inv_le_one_of_one_le₀ this
    refine (mul_le_of_le_one_left (norm_nonneg _) hco).trans ((norm_sum_le _ _).trans ?_)
    have hone : ∀ π ∈ (ArtinGaloisProofs.ConfigMeasureFubini.finite_tup ax i k).toFinset,
        ‖(∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i k, ArtinGaloisProofs.A6Move.itg W c i π Φ σ t) -
          ∫ t in ArtinGaloisProofs.ConfigMeasureFubini.box W c i k, ArtinGaloisProofs.A6Move.itg W c i π Φ σ' t‖ ≤ 2 * b * X * G ^ (4 * k * k + 3 * k) := by
      intro π hπ
      rw [Set.Finite.mem_toFinset] at hπ
      cases k with
      | zero =>
        have : ∀ t, ArtinGaloisProofs.A6Move.itg W c i π Φ σ t = ArtinGaloisProofs.A6Move.itg W c i π Φ σ' t := fun t => by
          simp [ArtinGaloisProofs.A6Move.itg, ArtinGaloisProofs.A6Move.dc]
        simp only [this, sub_self, norm_zero]
        positivity
      | succ j =>
        obtain ⟨hc, hd⟩ := hreg (j + 1) π hπ.1
        refine (ArtinGaloisProofs.A6Move.box_move ax i hσ hle hσ' π hπ.1 Φ hc hd
          (E := (8 * P * W.H c i) ^ (4 * (j + 1) * (j + 1) + (j + 1)) * X * b) (by positivity) ?_).trans ?_
        · intro x hx hx' t ht he
          unfold ArtinGaloisProofs.A6Move.itg
          rw [norm_mul]
          refine mul_le_mul (ArtinGaloisProofs.A6Move.norm_dc_le_at_endpoint ax i hP π hπ.1 (fun a => (hf _ (hπ.1 a)).1)
            (fun ρ ρ' h h' => (hf ρ h).2 ρ' h') (hι.trans hx) (hx'.trans hσ') t
            (fun a => abs_le.2 ⟨by linarith [(ht a (Set.mem_univ a)).1], (ht a (Set.mem_univ a)).2⟩) he) ?_
            (norm_nonneg _) (by positivity)
          refine hb _ fun ξ hξ => ?_
          obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hξ
          exact ⟨hπ.1 a, by simpa using hx, by simpa using hx'⟩
        · have h1 : σ' - σ ≤ 1 := by
            have := ArtinGaloisProofs.A6Move.theta_le ax
            unfold Consts.y at hσ'
            linarith
          have h2 : 8 * P * W.H c i ≤ G := by rw [hG']; nlinarith
          have h3 : 1 + 12 * W.H c i ≤ G := by rw [hG']; nlinarith
          calc 2 * (σ' - σ) * ((8 * P * W.H c i) ^ (4 * (j + 1) * (j + 1) + (j + 1)) * X * b) *
                ((1 + 12 * W.H c i) ^ 2) ^ (j + 1)
              ≤ 2 * 1 * (G ^ (4 * (j + 1) * (j + 1) + (j + 1)) * X * b) * (G ^ 2) ^ (j + 1) := by gcongr
            _ = _ := by rw [← pow_mul]; ring
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc2 : ((ArtinGaloisProofs.ConfigMeasureFubini.finite_tup ax i k).toFinset.card : ℝ) ≤ G ^ k := by
      have hsub : (ArtinGaloisProofs.ConfigMeasureFubini.finite_tup ax i k).toFinset ⊆
          Fintype.piFinset fun _ : Fin k => (ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i).toFinset := fun π hπ => by
        rw [Set.Finite.mem_toFinset] at hπ
        simp [Fintype.mem_piFinset]
        exact hπ.1
      refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
      rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ (ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i), Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) (hcnt.trans ?_) k
      rw [hG']; nlinarith
    calc _ ≤ G ^ k * (2 * b * X * G ^ (4 * k * k + 3 * k)) := by gcongr
      _ = 2 * b * X * G ^ (4 * k * k + 4 * k) := by ring
      _ ≤ Z := by
          rw [hZ]
          have := Nat.mul_le_mul hkR hkR
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (by simp only [M]; nlinarith)) (by positivity)
  rw [ArtinGaloisProofs.ConfigMeasureFubini.nu_eq ax, ArtinGaloisProofs.ConfigMeasureFubini.nu_eq ax, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hZ, hGd, mul_pow, ← pow_mul, hX]
  have hg := ArtinGaloisProofs.A6Move.gauss n hH
  have hT : 0 < W.T i := by linarith [ax.T1 i]
  have hXT : W.X i ^ (-(m : ℝ)) = (W.T i ^ (W.N * m))⁻¹ := by
    unfold ArtinGalois.AW.TowerWithFamilies.X
    rw [Real.rpow_neg (pow_nonneg hT.le _), Real.rpow_natCast, ← pow_mul]
  have h4 : W.H c i ^ ((e + 1) * M) * X ≤ (4 ^ n * n.factorial) * W.X i ^ (-(m : ℝ)) := by
    rw [hXT, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hT _)]
    refine le_trans ?_ hg
    calc W.H c i ^ ((e + 1) * M) * X * W.T i ^ (W.N * m) ≤ W.H c i ^ ((e + 1) * M) * X * W.H c i ^ (W.N * m) := by
          gcongr
          exact ArtinGaloisProofs.A6Move.T_le_H ax i
      _ = _ := by rw [pow_add, hX]; ring
  push_cast
  calc ((c.R : ℝ) + 1) * (2 * b * Real.exp (-(W.H c i) ^ 2 / 4) * ((104 * Q) ^ M * W.H c i ^ ((e + 1) * M)))
      = ((c.R : ℝ) + 1) * 2 * (104 * Q) ^ M * b * (W.H c i ^ ((e + 1) * M) * X) := by rw [hX]; ring
    _ ≤ ((c.R : ℝ) + 1) * 2 * (104 * Q) ^ M * b * ((4 ^ n * n.factorial) * W.X i ^ (-(m : ℝ))) := by gcongr
    _ = _ := by ring
