import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramSum.ValidDiagrams
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ExpansionCollapse
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (Ctx Sm Pt' xv preFlipVariables wg integrable_lineWeight box box_meas finite_kinds_sum_rkK_le ks kindPool_of_mem_kindTuples exists_small_of_large_parameter finite_KPool_of_large_T th_le)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ}

def wk (W : TowerWithFamilies B) (i : W.Fam) (e₂ : ℝ) (s : Finset (Fin r)) (θ : s → ℝ) : ℂ :=
  ∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)

theorem measurable_wk_and_norm_le (hc : LabelledConfigurationBounds.CutInt) (h0 : 0 < W.ι i) (h1 : 4 * W.ι i ≤ 1) (hT : 0 < W.T i) (e₂ : ℝ)
    (s : Finset (Fin r)) : Measurable (wk W i e₂ s) ∧ ∃ C, ∀ θ, ‖wk W i e₂ s θ‖ ≤ C * ∏ l, wg (θ l) := by
  obtain ⟨hcont, C, -, hC⟩ := norm_cpow_mul_kk_line_le hc (σ := 4 * W.ι i) (by linarith) h1 (Y := W.T i ^ e₂)
    (Real.rpow_pos_of_pos hT _)
  refine ⟨(continuous_finset_prod _ fun l _ => hcont.comp (continuous_apply l)).measurable,
    C ^ Fintype.card s, fun θ => ?_⟩
  rw [wk, norm_prod]
  refine (Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => hC (θ l)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

section main
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg)

include X in
theorem term_eq (e₂ : ℝ) (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) (cL : Fin r → Fin m)
    (cM : Fin n → Fin m) (Ed : Finset (Fin m × Fin m)) (Se : Finset (Fin m)) :
    term W c i e₁ e₂ M a₀ med lg (⟨s, g, cL, cM, Ed, Se⟩ : Dg m r n) =
      ((2 * Real.pi : ℂ) ^ (m + s.card))⁻¹ * ∫ θ : s → ℝ, wk W i e₂ s θ * ∑ κ ∈ ks X m,
        ∫ t in box W c i κ, diagramIntegrand W c i e₁ a₀ med lg (⟨s, g, cL, cM, Ed, Se⟩ : Dg m r n)
          (fun a => pt W i M (κ a) (t a)) (ExpansionCollapseAssembly.alv W i s g θ) := by
  unfold term
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  show wk W i e₂ s θ * _ = _
  congr 1
  exact fs_eq' _ (finite_kinds_sum_rkK_le X)

include X in
theorem fiber_eq (hc : LabelledConfigurationBounds.CutInt) (e₂ : ℝ) (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) :
    ∑ cL ∈ LongLegCarriers s g, ∑ cM : Fin n → Fin m, ∑ Ed ∈ (IncreasingIndexPairs m).powerset, ∑ Se : Finset (Fin m),
      term W c i e₁ e₂ M a₀ med lg (⟨s, g, cL, cM, Ed, Se⟩ : Dg m r n) = ExpansionCollapseAssembly.U W c i e₂ M a₀ med lg s g := by
  simp only [term_eq X e₂, ← Finset.mul_sum]
  unfold ExpansionCollapseAssembly.U
  congr 1
  have h4 : 4 * W.ι i ≤ 1 := by
    have := X.sm.ιy; have := th_le c; have := X.sm.ι0
    have hy : c.y = c.ϑ / 20 := rfl
    linarith
  obtain ⟨hwm, Cw, hCw⟩ := measurable_wk_and_norm_le (W := W) (i := i) hc X.sm.ι0 h4 X.T1 e₂ s
  have hwb : Integrable (fun θ : s → ℝ => Cw * ∏ l, wg (θ l)) :=
    (Integrable.fintype_prod fun _ => integrable_lineWeight).const_mul Cw
  have hflat : ∀ F : (Fin r → Fin m) → (Fin n → Fin m) → Finset (Fin m × Fin m) → Finset (Fin m) → ℂ,
      ∑ cL ∈ LongLegCarriers s g, ∑ cM : Fin n → Fin m, ∑ Ed ∈ (IncreasingIndexPairs m).powerset, ∑ Se : Finset (Fin m), F cL cM Ed Se =
        ∑ dd ∈ LongLegCarriers s g ×ˢ (Finset.univ ×ˢ ((IncreasingIndexPairs m).powerset ×ˢ Finset.univ)), F dd.1 dd.2.1 dd.2.2.1 dd.2.2.2 := by
    intro F; simp only [Finset.sum_product]
  rw [hflat]
  have hm : ∀ dd ∈ LongLegCarriers s g ×ˢ (Finset.univ ×ˢ ((IncreasingIndexPairs m).powerset ×ˢ Finset.univ)), ∀ κ ∈ ks X m,
      Measurable (fun z : (s → ℝ) × (Fin m → ℝ) => diagramIntegrand W c i e₁ a₀ med lg
        (⟨s, g, dd.1, dd.2.1, dd.2.2.1, dd.2.2.2⟩ : Dg m r n) (fun a => pt W i M (κ a) (z.2 a))
          (ExpansionCollapseAssembly.alv W i s g z.1)) := fun dd _ κ hκ =>
    (Gd_tint_lineWeight X (kindPool_of_mem_kindTuples X hκ) (d := (⟨s, g, dd.1, dd.2.1, dd.2.2.1, dd.2.2.2⟩ : Dg m r n))).meas
  have hb : ∀ dd ∈ LongLegCarriers s g ×ˢ (Finset.univ ×ˢ ((IncreasingIndexPairs m).powerset ×ˢ Finset.univ)), ∀ κ ∈ ks X m,
      ∃ C, ∀ θ : s → ℝ, ∀ᵐ t ∂(volume.restrict (box W c i κ)), ‖diagramIntegrand W c i e₁ a₀ med lg
        (⟨s, g, dd.1, dd.2.1, dd.2.2.1, dd.2.2.2⟩ : Dg m r n) (fun a => pt W i M (κ a) (t a))
          (ExpansionCollapseAssembly.alv W i s g θ)‖ ≤ C := by
    intro dd _ κ hκ
    obtain ⟨C, hC⟩ := (Gd_tint_lineWeight X (kindPool_of_mem_kindTuples X hκ) (d := (⟨s, g, dd.1, dd.2.1, dd.2.2.1, dd.2.2.2⟩ : Dg m r n))).bd
    exact ⟨C, fun θ => (ae_restrict_iff' (box_meas κ)).2
      (Filter.Eventually.of_forall fun t ht => hC (θ, t) fun a => ht a (Set.mem_univ _))⟩
  have e := sum_through (μ := (volume : Measure (s → ℝ))) (ν := fun κ => volume.restrict (box W c i κ))
    hwb hwm hCw (ks X m) (LongLegCarriers s g ×ˢ (Finset.univ ×ˢ ((IncreasingIndexPairs m).powerset ×ˢ Finset.univ)))
    (fun dd κ θ t => diagramIntegrand W c i e₁ a₀ med lg (⟨s, g, dd.1, dd.2.1, dd.2.2.1, dd.2.2.2⟩ : Dg m r n)
      (fun a => pt W i M (κ a) (t a)) (ExpansionCollapseAssembly.alv W i s g θ)) hm hb
  rw [e]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    show wk W i e₂ s θ * _ = _
    congr 1
    rw [fs_eq' _ (finite_kinds_sum_rkK_le X)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1; funext t
    simp only [Finset.sum_product]
    exact sum_tint_eq_Psi e₁ a₀ med lg s g _ _

end main
end ArtinGaloisProofs.ExpansionCollapse
