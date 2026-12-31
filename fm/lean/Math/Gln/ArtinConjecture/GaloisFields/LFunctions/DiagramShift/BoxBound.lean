import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.GroupVariables
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

structure Env {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) (e₁ : ℝ) (nB : ℕ) (a₀ : B.P → ℂ)
    {n r : ℕ} (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (m : ℕ) (K63 Ka Ksm Kg Kb M₀ Kw E : ℝ) : Prop where
  shear : ArtinGalois.FactorConvergenceClaims.Shear
  auxiliaryResults₂ : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction
  reg : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire
  ax : W.Ax c
  auxConst_nonneg : 0 ≤ K63
  hKa : 0 ≤ Ka
  smallConst_nonneg : 0 ≤ Ksm
  hKg : 0 ≤ Kg
  hKb : 0 ≤ Kb
  hKw : 0 ≤ Kw
  hE : 0 ≤ E
  hH : 0 ≤ W.H c i
  hT : 0 < W.T i
  hY : 0 < W.T i ^ e₁
  hι : 0 < W.ι i
  hιy : 4 * W.ι i ≤ c.y
  hy1 : 6 * c.y ≤ 1
  hX : 1 ≤ W.X i
  hYX : W.T i ^ e₁ ≤ W.X i ^ c.A
  hXA : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A
  legs : Legs W c i nB e₁ a₀ (List.ofFn med) lg
  fa₀ : (Function.support a₀).Finite
  finiteSupport₂ : ∀ l, (Function.support (lg l)).Finite
  finite_support_medium : ∀ k, (Function.support (med k)).Finite
  fin : {κ | IsAdmissibleKind W c i M κ}.Finite
  hIn : ∀ ξ, OnC W c i M ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (3 / 2 * W.ι i) ξ
  hImB : ∀ ξ, OnC W c i M ξ → ∀ a ∈ kindPointMembers ξ, |a.2.im| ≤ 3 * W.H c i
  absD : ∀ κ κ₁ : Kind B, DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
    {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧ |a.2.re| + |b.2.re| < v.1.re}
  absB : ∀ (γ : ℂ) ξ ξ₁ x x₁, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
    ‖pfG W γ ξ ξ₁‖ ≤ Ka
  sameD : ∀ ξ, OnC W c i M ξ → DifferentiableOn ℂ (fun w => wt W c i (ξ.1, ξ.2 + w)) (OpenShiftStrip W c i) ∧
    ∀ ξ₁, OnC W c i M ξ₁ → DifferentiableOn ℂ (fun w => pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)) (OpenShiftStrip W c i)
  sameB : ∀ ξ, OnC W c i M ξ → ∀ ξ₁, OnC W c i M ξ₁ → ∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y →
    |w.im| ≤ 13 * W.H c i → ‖pfG W 0 (ξ.1, ξ.2 + w) (ξ₁.1, ξ₁.2 + w)‖ ≤ Ksm
  sameW : ∀ ξ, OnC W c i M ξ → ∀ w : ℂ, 0 ≤ w.re → w.re ≤ c.y →
    (∀ a ∈ kindPointMembers (ξ.1, ξ.2 + w), |a.2.im| ≤ 3 * W.H c i) →
    ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ Kw * W.X i ^ (-(kindRank ξ.1 : ℝ) * w.re) ∧
    ((∃ a ∈ kindPointMembers (ξ.1, ξ.2 + w), 5 / 2 * W.H c i ≤ |a.2.im|) → ‖wt W c i (ξ.1, ξ.2 + w)‖ ≤ Kw * E)
  h63 : ∀ (γ : ℂ) ξ, |γ.re| ≤ 1 → Bdd W c i ξ →
    (∀ ξ₁, Bdd W c i ξ₁ → ‖regularPairFactor W (W.T i ^ e₁) γ ξ ξ₁‖ ≤ K63) ∧
    ∀ a, Source W c i nB e₁ a → ‖srcReg W (W.T i ^ e₁) a γ ξ‖ ≤ K63
  legB : ∀ a', Tame W c i nB a' → (∀ p, W.X i ^ c.A < nm p → a' p = 0) → ∀ (β : ℂ) ξ x,
    ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → (x ≤ β.re + 2 * W.ι i → ‖pr a' (sh (chG W ξ) β)‖ ≤ Kg ∧ ‖src W a' β ξ‖ ≤ Kg) ∧
    ∀ y ≥ (0 : ℝ), x ≤ β.re + 2 * W.ι i + y → (∀ p, W.X i ^ (1 / 2 : ℝ) < nm p → a' p = 0) →
      ‖pr a' (sh (chG W ξ) β)‖ ≤ Kg * W.X i ^ (y / 2)
  ball : ∀ (α : Fin m → ℂ) (ξ' : Fin m → KindPoint B), (∀ k, ∃ x, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (ξ' k) ∧ x ≤ (α k).re + c.ϑ / 2) →
    ∀ p, ‖(a₀ + ∑ k, sh (chG W (ξ' k)) (α k)) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)
  ballB : ∀ a' : B.P → ℂ, (∀ p, ‖a' p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a'‖ ≤ Kb
  Γ1 : ∀ α cf o, W.Γs i α cf o = 1
  Γint : ∀ (α : Fin m → ℂ) (ξ' : Fin m → KindPoint B), ‖∫ o, ∏ b, W.Γs i (α b) (kindPointMembers (ξ' b)) o ∂W.μΩ i‖ ≤ 1
  meas : ∀ (d : Dg m r n) (κ : Fin m → Kind B) (ρ x : Fin m → ℝ), (∀ a, IsAdmissibleKind W c i M (κ a)) →
    (∀ a, -c.y ≤ ρ a ∧ 0 ≤ x a ∧ x a ≤ c.y) → Measurable fun v : (Fin m → ℝ) × (Fin m → ℝ) =>
      diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (v.2 a)).2 + x a)) fun a => (ρ a : ℂ) + v.1 a * I

section ParameterBoundLemmas
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {M : Set B.Form} {e₁ : ℝ} {nB : ℕ} {a₀ : B.P → ℂ}
  {n r : ℕ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ} {m : ℕ} {K63 Ka Ksm Kg Kb M₀ Kw E : ℝ}

def rhoOf (c : Consts) (d : Dg m r n) : Fin m → ℝ := fun a => match d.g a with
  | none => 0 | some l => if l ∈ d.s then 3 * c.y else 0
def thOf (d : Dg m r n) (θ : d.s → ℝ) : Fin m → ℝ := fun a => match d.g a with
  | none => 0 | some l => if h : l ∈ d.s then θ ⟨l, h⟩ else 0

lemma alphaOf_eq (d : Dg m r n) (θ : d.s → ℝ) :
    alphaOf c d θ = fun a => (rhoOf c d a : ℂ) + thOf d θ a * I := by
  funext a
  simp only [alphaOf, rhoOf, thOf]
  rcases d.g a with _ | l
  · simp
  · by_cases h : l ∈ d.s <;> simp [h]

lemma measurable_thOf (d : Dg m r n) : Measurable (thOf d) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun a => ?_
  simp only [thOf]
  rcases d.g a with _ | l
  · exact measurable_const
  · by_cases h : l ∈ d.s
    · simp only [h, dif_pos]; exact measurable_pi_apply _
    · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

lemma rhoOf_bd (d : Dg m r n) (hy : 0 ≤ c.y) (a : Fin m) : -c.y ≤ rhoOf c d a := by
  simp only [rhoOf]
  rcases d.g a with _ | l
  · simp; exact hy
  · dsimp only; split_ifs <;> linarith

lemma shv_pt_eq_add_ite (A : Finset (Fin m)) (κ : Fin m → Kind B) (t : Fin m → ℝ) (x : ℝ) :
    shiftPointsOn A (fun b => pt W i M (κ b) (t b)) (x : ℂ) =
      fun b => (κ b, (pt W i M (κ b) (t b)).2 + (((if b ∈ A then x else 0 : ℝ)) : ℂ)) := by
  funext b; by_cases hb : b ∈ A <;> simp [shiftPointsOn, hb, pt]

namespace Env
variable (env : Env W c i M e₁ nB a₀ med lg m K63 Ka Ksm Kg Kb M₀ Kw E)
include env

lemma y_pos : 0 < c.y := by linarith [env.hι, env.hιy]

lemma aestronglyMeasurable_shifted_integrand_box (d : Dg m r n) (a : Fin m) (κ : Fin m → Kind B) (hκ : ∀ b, IsAdmissibleKind W c i M (κ b)) (θ : d.s → ℝ)
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ c.y) :
    AEStronglyMeasurable (fun t : Fin m → ℝ => diagramIntegrand W c i e₁ a₀ med lg d
        (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ)) (alphaOf c d θ))
        (volume.restrict (Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))))) := by
  have hm := env.meas d κ (rhoOf c d) (fun b => if b ∈ Finset.univ.filter (· ∈ d.piece a) then x else 0) hκ
    (fun b => ⟨rhoOf_bd d env.y_pos.le b, by split_ifs <;> linarith, by split_ifs <;> linarith [env.y_pos]⟩)
  have hc : Measurable (fun t : Fin m → ℝ => (thOf d θ, t)) := measurable_const.prodMk measurable_id
  refine (hm.comp hc).aestronglyMeasurable.congr (Eventually.of_forall fun t => ?_)
  simp only [Function.comp, shv_pt_eq_add_ite, alphaOf_eq]
end Env

namespace Env
variable (env : Env W c i M e₁ nB a₀ med lg m K63 Ka Ksm Kg Kb M₀ Kw E)
include env

lemma kappa (d : Dg m r n) (hv : d.Valid) (a : Fin m) (hinactive : d.IsInactiveVertex a) (κ : Fin m → Kind B)
    (hκ : ∀ b, IsAdmissibleKind W c i M (κ b)) (θ : d.s → ℝ) :
    ‖(∫ t in Set.univ.pi (fun b => rng W c i (κ b)),
        diagramIntegrand W c i e₁ a₀ med lg d (fun b => (κ b, (pt W i M (κ b) (t b)).2 + (((0 : Fin m → ℝ) b : ℝ) : ℂ))) (alphaOf c d θ)) -
      ∫ t in Set.univ.pi (fun b => rng W c i (κ b)),
        diagramIntegrand W c i e₁ a₀ med lg d (fun b => (κ b, (pt W i M (κ b) (t b)).2 + ((ArtinGalois.MeanValueIntermediateSteps.ind (d.piece a) c.y b : ℝ) : ℂ)))
          (alphaOf c d θ)‖ ≤
      2 * c.y * ((((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r * (Kg * W.X i ^ (c.y / 2)) ^ n) *
        (Kw ^ m * E) * Kb) * (1 + 52 * W.H c i) ^ (2 * m) :=
  kappa_bound W c i M env.shear env.auxiliaryResults₂ env.reg env.ax e₁ nB a₀ med lg d hv a hinactive κ hκ (alphaOf c d θ)
    (alphaOf_spec c d hv θ) K63 Ka Ksm Kg Kb M₀ Kw E env.auxConst_nonneg env.hKa env.smallConst_nonneg env.hKg env.hKb env.hKw env.hE env.hH
    env.hY env.hι env.hιy env.hy1 env.hX env.hYX env.hXA env.legs env.fa₀ env.finiteSupport₂ env.finite_support_medium env.hIn env.hImB env.absD
    env.absB env.sameD env.sameB env.sameW env.h63 env.legB (env.ball _) env.ballB env.Γ1 (env.Γint _)
    (fun x h0 h1 => env.aestronglyMeasurable_shifted_integrand_box d a κ hκ θ x h0 h1)

lemma inactive_vertex_box_integral_le (d : Dg m r n) (hv : d.Valid) (a : Fin m) (hinactive : d.IsInactiveVertex a) (κ : Fin m → Kind B)
    (hκ : ∀ b, IsAdmissibleKind W c i M (κ b)) (θ : d.s → ℝ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ c.y) :
    ‖∫ t in Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))),
        diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ))
          (alphaOf c d θ)‖ ≤
      (((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r * (Kg * W.X i ^ (c.y / 2)) ^ n) * Kw ^ m * Kb *
        volume.real (Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b)))) := by
  refine norm_setIntegral_le_of_norm_le_const (isCompact_univ_pi fun b => isCompact_Icc).measure_lt_top
    fun t ht => ?_
  have hP0 : 0 ≤ ((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r * (Kg * W.X i ^ (c.y / 2)) ^ n := by
    have := env.auxConst_nonneg; have := env.hKa; have := env.smallConst_nonneg; have := env.hKg
    have : 0 ≤ W.X i := by linarith [env.hX]
    positivity
  have htb := norm_tint_shifted_le W c i M e₁ nB a₀ med lg d hv a hinactive _ (alphaOf c d θ) x h0 h1 K63 Ka Ksm Kg Kb M₀
      env.auxConst_nonneg env.hKa env.smallConst_nonneg env.hKg env.hH env.hι env.hιy env.hy1 env.hYX env.hXA env.legs
      (onC_pt_of_mem_box W c i M κ hκ t ht) env.hIn (alphaOf_spec c d hv θ) env.h63 env.absB env.sameB env.legB
      (env.ball _) env.ballB (env.Γint _)
  have hw := (wt_prod_le W c i (Finset.univ.filter (· ∈ d.piece a)) _ x Kw E env.hKw env.hE
    (fun b => norm_weight_shv_le W c i M (Finset.univ.filter (· ∈ d.piece a)) _ x h0 h1 Kw E env.hX env.hKw
    (onC_pt_of_mem_box W c i M κ hκ t ht) env.hImB env.sameW b)).1
  have := env.hKb
  calc _ ≤ _ := htb
    _ ≤ _ := by gcongr
end Env
end ParameterBoundLemmas

end ArtinGaloisProofs.IdlePieceShift
