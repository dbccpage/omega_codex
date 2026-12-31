import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

def AsaiStripBoundExactRank {B : Base} (W : TowerWithFamilies B) (r : ℕ) (C : ℝ) : Prop := ∀ e > (0 : ℝ), ∃ K : ℝ, ∀ c π, B.rank π = r → ∀ z : ℂ,
  -1 / ((r : ℝ) ^ 2 + 1) ≤ z.re → z.re ≤ 1 →
  ‖AsC W c π (z / 2)‖ ≤ K * ‖z + 1‖ * (B.cond π * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + e)

def Good {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n r : ℕ) (A A' : ℝ) : Prop :=
  r + 1 < Tw.N ∧ ∀ π : Form k, π.out.1.n = r + 1 → ∃ g, IsCompletedContinuation T Tw n gc π 1 g ∧
    ∀ u : ℂ, -1 ≤ u.re → u.re ≤ 1 / 2 → ‖g u‖ ≤ A * ((base T).cond π * (1 + ‖u‖)) ^ A'

def CondGe : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : Form k), 1 ≤ (base T).cond π

def GoodTower : Prop := Ana → ∀ R r : ℕ, r < R → C3 R (r + 1) →
  ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∃ (Tw : Tower2 k) (n : ℕ) (A A' : ℝ), Good T gc Tw n r A A'

def TowInd : Prop := Ana → ∀ (r : ℕ) (C : ℝ), ForallTwistData fun k _ _ k' L K _ _ hS T gc =>
  ∀ (Tw Tw' : Tower2 k) (n n' : ℕ), AsaiStripBoundExactRank (W0 T Tw n gc) (r + 1) C → AsaiStripBoundExactRank (W0 T Tw' n' gc) (r + 1) C

def Poly : Prop := Ana → ∀ r : ℕ, ForallTwistData fun k _ _ k' L K _ _ hS T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (A A' : ℝ), Good T gc Tw n r A A' → ∃ B B' : ℝ, ∀ (c : ℤˣ) (π : Form k),
    (base T).rank π = r + 1 → ∀ w : ℂ, -1 / (2 * (((r + 1 : ℕ) : ℝ) ^ 2 + 1)) ≤ w.re →
      ‖AsC (W0 T Tw n gc) c π w‖ ≤ B * ((base T).cond π * (1 + ‖w‖)) ^ B'

def Right : Prop := Ana → ∀ r : ℕ, ForallTwistData fun k _ _ k' L K _ _ hS T gc =>
  ∃ L₀ : ℝ, ∀ (Tw : Tower2 k) (n : ℕ) (c : ℤˣ) (π : Form k), (base T).rank π = r + 1 →
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w | 1 < w.re} ∧
      ∀ w : ℂ, 1 < w.re → AsC (W0 T Tw n gc) c π w = w * exp (h w) ∧ ‖h w‖ ≤ L₀

def AsaiNonvanishingHalfPlane : Prop := Ana → ∀ r : ℕ, ForallTwistData fun k _ _ k' L K _ _ hS T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (c : ℤˣ) (π : Form k), (base T).rank π = r + 1 →
    ∀ w : ℂ, 0 < w.re → AsC (W0 T Tw n gc) c π w ≠ 0

def Conv : Prop := ∀ θ B B' L₀ : ℝ, 0 < θ → θ ≤ 1 / 2 → ∃ C : ℝ, ∀ e > (0 : ℝ), ∃ K : ℝ, ∀ (Q : ℝ) (f : ℂ → ℂ), 1 ≤ Q →
  AnalyticOnNhd ℂ f {w | -θ < w.re} → (∀ w : ℂ, -θ / 2 ≤ w.re → ‖f w‖ ≤ B * (Q * (1 + ‖w‖)) ^ B') →
  (∀ w : ℂ, 0 < w.re → f w ≠ 0) →
  (∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w | 1 < w.re} ∧ ∀ w : ℂ, 1 < w.re → f w = w * exp (h w) ∧ ‖h w‖ ≤ L₀) →
  ∀ z : ℂ, -θ ≤ z.re → z.re ≤ 1 → ‖f (z / 2)‖ ≤ K * ‖z + 1‖ * (Q * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + e)

end ArtinGaloisProofs.a12_s3a

namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

theorem reg_le (r : ℕ) : -1 / ((r : ℝ) ^ 2 + 1) ≤ -1 / ((((r + 1 : ℕ) : ℝ)) ^ 2 + 1) := by
  have h1 : (0 : ℝ) < (r : ℝ) ^ 2 + 1 := by positivity
  have h2 : (r : ℝ) ^ 2 + 1 ≤ (((r + 1 : ℕ) : ℝ)) ^ 2 + 1 := by
    push_cast; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have := one_div_le_one_div_of_le h1 h2
  rw [neg_div, neg_div]; linarith

theorem mono_bd {K₁ Kf a X p q : ℝ} (hK : K₁ ≤ Kf) (hKf : 0 ≤ Kf) (ha : 0 ≤ a) (hX : 1 ≤ X) (hpq : p ≤ q) :
    K₁ * a * X ^ p ≤ Kf * a * X ^ q := by
  have h0 : 0 ≤ X ^ p := Real.rpow_nonneg (by linarith) p
  calc K₁ * a * X ^ p ≤ Kf * a * X ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK ha) h0
    _ ≤ Kf * a * X ^ q := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hpq) (mul_nonneg hKf ha)

theorem asai_series_bound_of_pieces (hc : CondGe) (hg : GoodTower) (ht : TowInd) (hp : Poly) (hr : Right) (hn : AsaiNonvanishingHalfPlane) (hv : Conv) :
    ArtinGalois.BaseChangeLemmaOfInputs.NS3a := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.NS3a S3a
  intro ha R r hrR h42 h3
  unfold AsaiGrowthBoundOfRank ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb
  obtain ⟨Tw, n, A, A', hgood⟩ := hg ha R r hrR h3 k k' L K hS T gc hb
  obtain ⟨B, B', hB⟩ := hp ha r k k' L K hS T gc hb Tw n A A' hgood
  obtain ⟨L₀, hL⟩ := hr ha r k k' L K hS T gc hb
  set θ : ℝ := 1 / ((((r + 1 : ℕ) : ℝ)) ^ 2 + 1) with hθdef
  have hθ : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨C₂, hC₂⟩ := hv θ B B' L₀ hθ hθ2
  have hx : AsaiStripBoundExactRank (W0 T Tw n gc) (r + 1) C₂ := by
    intro e he
    obtain ⟨K₂, hK₂⟩ := hC₂ e he
    refine ⟨K₂, fun c π hπ z hz1 hz2 => ?_⟩
    have has := (ha.as k k' L K hS T gc hb Tw n c π).1
    have hA : AnalyticOnNhd ℂ (AsC (W0 T Tw n gc) c π) {w | -θ < w.re} := by
      have h := has.choose_spec.1
      have hAs : AsC (W0 T Tw n gc) c π = has.choose := by unfold AsC; rw [dif_pos has]
      rw [hAs]
      intro w hw
      apply h w
      simp only [Set.mem_ofPred_eq] at hw ⊢
      rw [hπ, neg_div]; exact hw
    refine hK₂ ((base T).cond π) _ (hc k k' L K hS T π) hA (fun w hw => hB c π hπ w ?_)
      (hn ha r k k' L K hS T gc hb Tw n c π hπ) (hL Tw n c π hπ) z ?_ hz2
    · have : -θ / 2 = -1 / (2 * ((((r + 1 : ℕ) : ℝ)) ^ 2 + 1)) := by rw [hθdef]; field_simp
      linarith
    · rw [hθdef, ← neg_div]; exact hz1
  have hx' := fun Tw' n' => ht ha r C₂ k k' L K hS T gc hb Tw Tw' n n' hx
  obtain ⟨C₁, hC₁⟩ := h42 k k' L K hS T gc hb
  refine ⟨max C₁ C₂, fun Tw' n' e he => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hC₁ Tw' n' e he
  obtain ⟨K₂, hK₂⟩ := hx' Tw' n' e he
  refine ⟨max (max K₁ K₂) 0, fun c π hπ z hz1 hz2 => ?_⟩
  have hbase : 1 ≤ (base T).cond π * (1 + ‖z‖) :=
    one_le_mul_of_one_le_of_one_le (hc k k' L K hS T π) (by linarith [norm_nonneg z])
  have hm : 0 ≤ max (-z.re) 0 := le_max_right _ _
  rcases Nat.lt_or_ge ((base T).rank π) (r + 1) with h | h
  · have h1 := hK₁ c π (by omega) z (le_trans (reg_le r) hz1) hz2
    refine h1.trans (mono_bd (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _) (norm_nonneg _) hbase ?_)
    have := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hm; linarith
  · have h1 := hK₂ c π (by omega) z hz1 hz2
    refine h1.trans (mono_bd (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _) (norm_nonneg _) hbase ?_)
    have := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hm; linarith

end ArtinGaloisProofs.a12_s3a
