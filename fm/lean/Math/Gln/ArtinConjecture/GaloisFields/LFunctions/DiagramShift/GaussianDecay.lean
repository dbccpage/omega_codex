import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section factors
variable {B : Base} (W : TowerWithFamilies B) {m r n : ℕ}

def pairF (Y : ℝ) (d : Dg m r n) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (a b : Fin m) : ℂ :=
  if a < b then
    (let γ := if d.g a = d.g b then 0 else α a + α b
     if (a, b) ∈ d.Edges₂ then pfG W γ (ξ a) (ξ b) - regularPairFactor W Y γ (ξ a) (ξ b) else regularPairFactor W Y γ (ξ a) (ξ b))
  else 1
def srcF (Y : ℝ) (a₀ : B.P → ℂ) (d : Dg m r n) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (a : Fin m) : ℂ :=
  if a ∈ d.MarkedVertices then src W a₀ (α a) (ξ a) - srcReg W Y a₀ (α a) (ξ a) else srcReg W Y a₀ (α a) (ξ a)
def longLegFactor (lg : Fin r → B.P → ℂ) (d : Dg m r n) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (l : Fin r) : ℂ :=
  pr (lg l) (sh (chG W (ξ (d.cL l))) (if l ∈ d.s then 0 else α (d.cL l)))
def mediumLegFactor (med : Fin n → B.P → ℂ) (d : Dg m r n) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (k : Fin n) : ℂ :=
  pr (med k) (sh (chG W (ξ (d.cM k))) (α (d.cM k)))

variable (c : Consts) (i : W.Fam)
lemma tint_eq_prod_factors (e₁ : ℝ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) :
    diagramIntegrand W c i e₁ a₀ med lg d ξ α = (∏ a, ∏ b, pairF W (W.T i ^ e₁) d ξ α a b) *
      (∏ a, srcF W (W.T i ^ e₁) a₀ d ξ α a) * (∏ l, longLegFactor W lg d ξ α l) * (∏ k, mediumLegFactor W med d ξ α k) *
      (∏ a, wt W c i (ξ a)) * W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a)) *
      ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i := rfl

lemma norm_prod_le_pow {ι : Type} [Fintype ι] (f : ι → ℂ) (K : ℝ) (h : ∀ a, ‖f a‖ ≤ K) :
    ‖∏ a, f a‖ ≤ K ^ Fintype.card ι := by
  calc ‖∏ a, f a‖ ≤ ∏ a, ‖f a‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _a : ι, K := Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (fun a _ => h a)
    _ = K ^ Fintype.card ι := by simp

lemma norm_tint_le_prod_bounds (e₁ : ℝ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (Kp Ks Kl Km Kb : ℝ)
    (hp : ∀ a b, ‖pairF W (W.T i ^ e₁) d ξ α a b‖ ≤ Kp) (hs : ∀ a, ‖srcF W (W.T i ^ e₁) a₀ d ξ α a‖ ≤ Ks)
    (hl : ∀ l, ‖longLegFactor W lg d ξ α l‖ ≤ Kl) (hm : ∀ k, ‖mediumLegFactor W med d ξ α k‖ ≤ Km)
    (hb : ‖W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a))‖ ≤ Kb)
    (hg : ‖∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i‖ ≤ 1) :
    ‖diagramIntegrand W c i e₁ a₀ med lg d ξ α‖ ≤ (Kp ^ m) ^ m * Ks ^ m * Kl ^ r * Km ^ n * (∏ a, ‖wt W c i (ξ a)‖) * Kb := by
  rw [tint_eq_prod_factors]
  have h1 : ‖∏ a, ∏ b, pairF W (W.T i ^ e₁) d ξ α a b‖ ≤ (Kp ^ m) ^ m := by
    have := norm_prod_le_pow (fun a => ∏ b, pairF W (W.T i ^ e₁) d ξ α a b) (Kp ^ m)
      (fun a => by simpa using norm_prod_le_pow _ Kp (hp a))
    simpa using this
  have h2 := norm_prod_le_pow _ Ks hs
  have h3 := norm_prod_le_pow _ Kl hl
  have h4 := norm_prod_le_pow _ Km hm
  have h5 : ‖∏ a, wt W c i (ξ a)‖ ≤ ∏ a, ‖wt W c i (ξ a)‖ := Finset.norm_prod_le _ _
  simp only [Fintype.card_fin] at h2 h3 h4
  have n1 := norm_nonneg (∏ a, ∏ b, pairF W (W.T i ^ e₁) d ξ α a b)
  have n2 := norm_nonneg (∏ a, srcF W (W.T i ^ e₁) a₀ d ξ α a)
  have n3 := norm_nonneg (∏ l, longLegFactor W lg d ξ α l)
  have n4 := norm_nonneg (∏ k, mediumLegFactor W med d ξ α k)
  have n5 := norm_nonneg (∏ a, wt W c i (ξ a))
  have n6 := norm_nonneg (W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a)))
  simp only [norm_mul]
  have k1 : 0 ≤ (Kp ^ m) ^ m := n1.trans h1
  have k2 : 0 ≤ Ks ^ m := n2.trans h2
  have k3 : 0 ≤ Kl ^ r := n3.trans h3
  have k4 : 0 ≤ Km ^ n := n4.trans h4
  have k5 : 0 ≤ ∏ a, ‖wt W c i (ξ a)‖ := Finset.prod_nonneg fun a _ => norm_nonneg _
  have k6 : 0 ≤ Kb := n6.trans hb
  calc _ ≤ (Kp ^ m) ^ m * Ks ^ m * Kl ^ r * Km ^ n * (∏ a, ‖wt W c i (ξ a)‖) * Kb * 1 := by
        gcongr
    _ = _ := mul_one _
end factors

lemma rng_eq {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (κ : Kind B) :
    rng W c i κ = Icc (match κ with | .inl _ => -3 * W.H c i | .inr (_, _, z) => max (-3 * W.H c i) (z.im - 3 * W.H c i))
      (match κ with | .inl _ => 3 * W.H c i | .inr (_, _, z) => min (3 * W.H c i) (z.im + 3 * W.H c i)) := by
  rcases κ with π | ⟨π, π', z⟩
  · rfl
  · ext t
    simp only [rng, mem_ofPred_eq, mem_Icc, abs_le, max_le_iff, le_min_iff]
    constructor <;> intro h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

lemma gauss_small (C₁ : ℝ) (hC : 1 ≤ C₁) (K D : ℝ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, K * T ^ D * Real.exp (-(T ^ C₁) ^ 2 / 4) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero D (1 / 4) (by norm_num)).const_mul K
  rw [mul_zero] at h
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨max T₁ 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTp : 0 < T := by linarith
  by_cases hK : K ≤ 0
  · have : K * T ^ D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK (Real.rpow_nonneg hTp.le _)
    have := mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos (-(T ^ C₁) ^ 2 / 4)).le
    linarith
  replace hK : 0 < K := lt_of_not_ge hK
  have hC : T ≤ T ^ C₁ := by
    calc T = T ^ (1:ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ C₁ := Real.rpow_le_rpow_of_exponent_le hT1 hC
  have hsq : T ≤ (T ^ C₁) ^ 2 := by nlinarith
  have he : Real.exp (-(T ^ C₁) ^ 2 / 4) ≤ Real.exp (-(1 / 4) * T) := Real.exp_le_exp.2 (by linarith)
  have := hT₁ T (le_trans (le_max_left _ _) hT)
  calc K * T ^ D * Real.exp (-(T ^ C₁) ^ 2 / 4) ≤ K * (T ^ D * Real.exp (-(1 / 4) * T)) := by
        rw [mul_assoc]; gcongr
    _ ≤ 1 := this.le
end ArtinGaloisProofs.IdlePieceShift
