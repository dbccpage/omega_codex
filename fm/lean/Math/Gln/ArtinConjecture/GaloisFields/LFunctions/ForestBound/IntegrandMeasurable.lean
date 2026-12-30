import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.Contours
import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.PairFactorMeasurable
import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.FixedVariableBound
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

theorem continuous_nm_cpow (q : B.P) (hq : ((nm q : ℕ) : ℂ) ≠ 0) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun s => ((nm q : ℕ) : ℂ) ^ (f s) :=
  Continuous.const_cpow hf (Or.inl hq)

theorem continuous_hv (hnm : ∀ q : B.P, ((nm q : ℕ) : ℂ) ≠ 0) (k : Kind B) (h : KindPoint B → List (Ptc B))
    (hh : h = kindPointMembers ∨ h = hmL) (q : B.P) : Continuous fun s : ℂ => hv W (h (k, s)) q := by
  rcases hh with rfl | rfl <;> rcases k with π | ⟨π, π', z⟩ <;>
    simp only [hv, kindPointMembers, hmL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply,
      Pi.zero_apply, add_zero, sh]
  · exact continuous_const.mul (continuous_nm_cpow q (hnm q) continuous_neg)
  · exact (continuous_const.mul (continuous_nm_cpow q (hnm q) continuous_neg)).add
      (continuous_const.mul (continuous_nm_cpow q (hnm q) ((continuous_id.sub continuous_const).neg)))
  · exact continuous_const.mul (continuous_nm_cpow q (hnm q) continuous_neg.neg)
  · exact (continuous_const.mul (continuous_nm_cpow q (hnm q) continuous_neg.neg)).add
      (continuous_const.mul (continuous_nm_cpow q (hnm q) ((continuous_id.sub continuous_const).neg.neg)))

theorem cont_pt (k : Kind B) : Continuous fun t : ℝ => (pt W i M k t).2 := by
  unfold pt; fun_prop

theorem meas_half (hnm : ∀ q : B.P, ((nm q : ℕ) : ℂ) ≠ 0) (a : B.P → ℂ) (σ : ℂ) (S : Finset B.P)
    (h : KindPoint B → List (Ptc B)) (hh : h = kindPointMembers ∨ h = hmL) (k : Kind B) :
    Measurable fun t : ℝ => ArtinGalois.A6.ev (gL a σ S) (hv W (h (pt W i M k t))) := by
  simp only [ev_gL]
  refine Continuous.measurable (continuous_finset_sum _ fun p _ => continuous_const.mul ?_)
  exact (continuous_hv W hnm k h hh (bar p)).comp (cont_pt W i M k)

section pair
variable {m r n : ℕ} (e₁ : ℝ) (a₀ : B.P → ℂ) (d : Dg m r n) (α : Fin m → ℂ)

theorem measurable_pairF (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hFR : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire) (hW : W.Ax c) (hY : 0 < W.T i ^ e₁)
    (hγre : ∀ x y, 0 ≤ (if d.g x = d.g y then 0 else α x + α y).re) (hϑ : 3 * W.ι i ≤ c.ϑ)
    (hIn : ∀ ζ, OnC W c i M ζ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (3 / 2 * W.ι i) ζ) (x y : Fin m) (k k' : Kind B)
    (hk : IsAdmissibleKind W c i M k) (hk' : IsAdmissibleKind W c i M k') (hne : (rng W c i k).Nonempty) (hne' : (rng W c i k').Nonempty) :
    Measurable fun z : ℝ × ℝ => pairF W i e₁ d α x y (pt W i M k z.1) (pt W i M k' z.2) := by
  set γ := if d.g x = d.g y then 0 else α x + α y with hγ
  have hreg : Measurable fun z : ℝ × ℝ => regularPairFactor W (W.T i ^ e₁) γ (pt W i M k z.1) (pt W i M k' z.2) := by
    have hd := (hFR hT B W hW.pl (W.T i ^ e₁) k k' hY).1
    have hc : Continuous fun z : ℝ × ℝ => (γ, (pt W i M k z.1).2, (pt W i M k' z.2).2) :=
      continuous_const.prodMk (((cont_pt W i M k).comp continuous_fst).prodMk ((cont_pt W i M k').comp continuous_snd))
    exact (hd.continuous.comp hc).measurable
  have hmem : ∀ (k : Kind B), IsAdmissibleKind W c i M k → (rng W c i k).Nonempty → ∀ t : ℝ,
      ∀ a ∈ kindPointMembers (k, (pt W i M k t).2), B.rank a.1 ≤ c.R ∧ |a.2.re| ≤ 3 / 2 * W.ι i := by
    intro k hk hne t a ha
    obtain ⟨t₀, ht₀⟩ := hne
    have h0 := hIn (pt W i M k t₀) ⟨hk, t₀, ht₀, rfl⟩
    have h1 := In_pt W c i M _ k t₀ t h0 a ha
    exact ⟨h1.1.1, h1.2⟩
  have hG : Measurable fun z : ℝ × ℝ => pfG W γ (pt W i M k z.1) (pt W i M k' z.2) :=
    meas_pfG W c hW γ k k' (fun z : ℝ × ℝ => (pt W i M k z.1).2) (fun z : ℝ × ℝ => (pt W i M k' z.2).2)
      ((cont_pt W i M k).comp continuous_fst) ((cont_pt W i M k').comp continuous_snd) (3 / 2 * W.ι i)
      (fun z => hmem k hk hne z.1) (fun z => hmem k' hk' hne' z.2) (by have := hγre x y; linarith)
  unfold pairF
  simp only [← hγ]
  split_ifs
  · exact hG.sub hreg
  · exact hreg

theorem meas_srcF (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hFR : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire) (hW : W.Ax c) (hY : 0 < W.T i ^ e₁)
    (ha₀ : (Function.support a₀).Finite) (a : Fin m) (k : Kind B) :
    Measurable fun t : ℝ => srcF W i e₁ a₀ d α a (pt W i M k t) := by
  obtain ⟨-, h2⟩ := hFR hT B W hW.pl (W.T i ^ e₁) k k hY
  obtain ⟨hsr, hs, -⟩ := h2 a₀ ha₀
  have hc : Continuous fun t : ℝ => (α a, (pt W i M k t).2) := continuous_const.prodMk (cont_pt W i M k)
  have m1 : Measurable fun t : ℝ => srcReg W (W.T i ^ e₁) a₀ (α a) (pt W i M k t) := (hsr.continuous.comp hc).measurable
  have m2 : Measurable fun t : ℝ => src W a₀ (α a) (pt W i M k t) := (hs.continuous.comp hc).measurable
  unfold srcF
  split_ifs
  · exact m2.sub m1
  · exact m1
end pair
end ArtinGaloisProofs.A6Rest
