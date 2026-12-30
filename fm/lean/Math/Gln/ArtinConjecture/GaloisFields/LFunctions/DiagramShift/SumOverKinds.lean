import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.BoxBound
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section sums
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {M : Set B.Form} {e₁ : ℝ} {nB : ℕ} {a₀ : B.P → ℂ}
  {n r : ℕ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ} {m : ℕ} {K63 Ka Ksm Kg Kb M₀ Kw E : ℝ}

namespace Env
variable (env : Env W c i M e₁ nB a₀ med lg m K63 Ka Ksm Kg Kb M₀ Kw E)
include env

def KindFamilies : Finset (Fin m → Kind B) := Fintype.piFinset fun _ : Fin m => env.fin.toFinset

lemma SOf_eq_sum_over_kinds (d : Dg m r n) (x : Fin m → ℝ) (θ : d.s → ℝ) :
    SOf W c i M e₁ a₀ med lg d x θ = ∑ κ ∈ env.KindFamilies, if (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R then
      ∫ t in Set.univ.pi fun a => rng W c i (κ a),
        diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (t a)).2 + x a)) (alphaOf c d θ) else 0 := by
  unfold SOf
  rw [finsum_eq_sum_of_support_subset _ (s := env.KindFamilies) ?_]
  · exact Finset.sum_congr rfl fun κ _ => finsum_eq_if
  · intro κ hκ
    rw [Function.mem_support, finsum_eq_if] at hκ
    split_ifs at hκ with h
    · exact Fintype.mem_piFinset.2 fun a => (Set.Finite.mem_toFinset _).2 (h.1 a)
    · exact absurd rfl hκ

lemma S_diff (d : Dg m r n) (hv : d.Valid) (a : Fin m) (hinactive : d.IsInactiveVertex a) (θ : d.s → ℝ) :
    ‖SOf W c i M e₁ a₀ med lg d 0 θ - SOf W c i M e₁ a₀ med lg d (ArtinGalois.MeanValueIntermediateSteps.ind (d.piece a) c.y) θ‖ ≤
      env.KindFamilies.card * (2 * c.y * ((((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r *
        (Kg * W.X i ^ (c.y / 2)) ^ n) * (Kw ^ m * E) * Kb) * (1 + 52 * W.H c i) ^ (2 * m)) := by
  have hD0 : 0 ≤ 2 * c.y * ((((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r *
        (Kg * W.X i ^ (c.y / 2)) ^ n) * (Kw ^ m * E) * Kb) * (1 + 52 * W.H c i) ^ (2 * m) := by
    have := env.auxConst_nonneg; have := env.hKa; have := env.smallConst_nonneg; have := env.hKg; have := env.hKb; have := env.hKw
    have := env.hE; have := env.hH; have := env.y_pos
    have : 0 ≤ W.X i := by linarith [env.hX]
    positivity
  rw [env.SOf_eq_sum_over_kinds, env.SOf_eq_sum_over_kinds, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun κ _ => ?_
  split_ifs with h
  · exact env.kappa d hv a hinactive κ h.1 θ
  · simpa using hD0

lemma S_bound (d : Dg m r n) (hv : d.Valid) (a : Fin m) (hinactive : d.IsInactiveVertex a) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ c.y)
    (xv : Fin m → ℝ) (hxv : ∀ (t : Fin m → ℝ) (κ : Fin m → Kind B), (fun b => (κ b, (pt W i M (κ b) (t b)).2 + ((xv b : ℝ) : ℂ))) =
      shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ)) (θ : d.s → ℝ) :
    ‖SOf W c i M e₁ a₀ med lg d xv θ‖ ≤ ∑ κ ∈ env.KindFamilies,
      (((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r * (Kg * W.X i ^ (c.y / 2)) ^ n) * Kw ^ m * Kb *
        volume.real (Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b)))) := by
  rw [env.SOf_eq_sum_over_kinds]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
  split_ifs with h
  · have e : (fun t : Fin m → ℝ => diagramIntegrand W c i e₁ a₀ med lg d (fun b => (κ b, (pt W i M (κ b) (t b)).2 + ((xv b : ℝ) : ℂ)))
        (alphaOf c d θ)) = fun t => diagramIntegrand W c i e₁ a₀ med lg d
          (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ)) (alphaOf c d θ) :=
      funext fun t => by rw [hxv]
    rw [e, rng_pi]
    exact env.inactive_vertex_box_integral_le d hv a hinactive κ h.1 θ x h0 h1
  · have := env.auxConst_nonneg; have := env.hKa; have := env.smallConst_nonneg; have := env.hKg; have := env.hKb; have := env.hKw
    have : 0 ≤ W.X i := by linarith [env.hX]
    simp only [norm_zero]
    have : 0 ≤ volume.real (Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b)))) := measureReal_nonneg
    positivity

lemma S_meas (d : Dg m r n) (xv : Fin m → ℝ) (hxv : ∀ b, 0 ≤ xv b ∧ xv b ≤ c.y) :
    AEStronglyMeasurable (SOf W c i M e₁ a₀ med lg d xv) volume := by
  have e : SOf W c i M e₁ a₀ med lg d xv = fun θ => ∑ κ ∈ env.KindFamilies, if (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R then
      ∫ t in Set.univ.pi fun a => rng W c i (κ a),
        diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (t a)).2 + xv a)) (alphaOf c d θ) else 0 :=
    funext fun θ => env.SOf_eq_sum_over_kinds d xv θ
  rw [e]
  refine Finset.aestronglyMeasurable_fun_sum _ fun κ _ => ?_
  split_ifs with h
  · have hm := env.meas d κ (rhoOf c d) xv h.1 fun b => ⟨rhoOf_bd d env.y_pos.le b, hxv b⟩
    have hc : Measurable (fun p : (d.s → ℝ) × (Fin m → ℝ) => (thOf d p.1, p.2)) :=
      ((measurable_thOf d).comp measurable_fst).prodMk measurable_snd
    have hs : StronglyMeasurable (Function.uncurry fun (θ : d.s → ℝ) (t : Fin m → ℝ) =>
        diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (t a)).2 + xv a)) (alphaOf c d θ)) := by
      have e2 : (Function.uncurry fun (θ : d.s → ℝ) (t : Fin m → ℝ) =>
          diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (t a)).2 + xv a)) (alphaOf c d θ)) =
          (fun v : (Fin m → ℝ) × (Fin m → ℝ) => diagramIntegrand W c i e₁ a₀ med lg d
            (fun a => (κ a, (pt W i M (κ a) (v.2 a)).2 + xv a)) fun a => (rhoOf c d a : ℂ) + v.1 a * I) ∘
            (fun p : (d.s → ℝ) × (Fin m → ℝ) => (thOf d p.1, p.2)) := by
        funext p; simp only [Function.comp, Function.uncurry, alphaOf_eq]
      rw [e2]; exact (hm.comp hc).stronglyMeasurable
    exact (hs.integral_prod_right (ν := volume.restrict (Set.univ.pi fun a => rng W c i (κ a)))).aestronglyMeasurable
  · exact aestronglyMeasurable_const

lemma main (hKc : ArtinGalois.MeanValueIntermediateSteps.KernelTransformProperties) (e₂ : ℝ) (d : Dg m r n) (hv : d.Valid) (a : Fin m) (hinactive : d.IsInactiveVertex a) :
    ‖ArtinGalois.MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) 0 -
      ArtinGalois.MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) (ArtinGalois.MeanValueIntermediateSteps.ind (d.piece a) c.y)‖ ≤
      ‖((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹‖ *
        ((((W.T i ^ e₂) ^ (3 * c.y) * ∫ θ : ℝ, ‖ArtinGalois.MeanValueIntermediateSteps.kc (((3 * c.y : ℝ) : ℂ) + θ * I)‖) ^ Fintype.card d.s) *
        (env.KindFamilies.card * (2 * c.y * ((((1 + Ka + Ksm + K63) ^ m) ^ m * (Kg + K63) ^ m * Kg ^ r *
        (Kg * W.X i ^ (c.y / 2)) ^ n) * (Kw ^ m * E) * Kb) * (1 + 52 * W.H c i) ^ (2 * m)))) := by
  rw [termAt_eq, termAt_eq]
  have pf := pre_facts W c i hKc e₂ env.hT env.y_pos d
  rw [← pf.2]
  have hy := env.y_pos
  refine diff_le volume _ _ _ _ _ _ pf.1 (env.S_meas d 0 fun b => ⟨le_rfl, hy.le⟩)
    (env.S_meas d _ fun b => by unfold ArtinGalois.MeanValueIntermediateSteps.ind; split_ifs <;> constructor <;> linarith)
    (env.S_bound d hv a hinactive 0 le_rfl hy.le 0 (fun t κ => cfg_zero W i M d a κ t))
    (env.S_bound d hv a hinactive c.y hy.le le_rfl _ (fun t κ => cfg_ind W c i M d a κ t))
    (env.S_diff d hv a hinactive)
end Env
end sums
end ArtinGaloisProofs.IdlePieceShift
