import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.ContourShift
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LoneResidue
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ} {d : Dg m r n}
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) (e₂ : ℝ) (l : Fin r)
variable (hk : MeanValueIntermediateSteps.KernelTransformProperties) (hsh : A6.VShift)

include X in
theorem finite_kinds_sum_rkK_le :
    {κ : Fin m → Kind B | (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R}.Finite :=
  (Set.Finite.pi fun _ : Fin m => X.admissibleKindsFinite).subset fun _ h a _ => h.1 a

abbrev ks (X : Ctx W c i e₁ M a₀ med lg) (m : ℕ) : Finset (Fin m → Kind B) :=
  (finite_kinds_sum_rkK_le (m := m) X).toFinset

theorem kindPool_of_mem_kindTuples {κ : Fin m → Kind B} (h : κ ∈ ks X m) : ∀ a, IsAdmissibleKind W c i M (κ a) :=
  ((Set.Finite.mem_toFinset _).1 h).1

include X hk in
theorem inner_line {κ : Fin m → Kind B} (hκ : ∀ a, IsAdmissibleKind W c i M (κ a)) (hv : d.Valid)
    (hl : d.LoneTrue l) (x : ℝ) (hx : x = -c.y ∨ x = 4 * W.ι i) :
    Integrable (fun q : ℝ × (d.s → ℝ) => ∫ t in box W c i κ,
        FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ x (q.1, (q.2, t))) ((volume : Measure ℝ).prod volume) ∧
    ∫ q : ℝ × (d.s → ℝ), (∫ t in box W c i κ,
        FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ x (q.1, (q.2, t))) ∂((volume : Measure ℝ).prod volume) =
      ∫ q, FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ x q ∂((volume : Measure ℝ).prod (mu W c i d κ)) := by
  have hI := integrable_Hq e₂ X l hk hκ hv hl x hx
  have hp := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (d.s → ℝ))
    (volume.restrict (box W c i κ))
  have hI' := (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 hI
  refine ⟨hI'.integral_prod_left, ?_⟩
  rw [mu, ← hp.integral_comp' (FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ x)]
  exact (integral_prod _ hI').symm

theorem prod_ins_eq_wP_mul_wQ (hl : l ∉ d.s) (x : ℝ) (q : ℝ × (d.s → ℝ)) :
    ∏ j : ↥(insert l d.s), wP W i e₂ (((Function.update (fun _ => 4 * W.ι i) l x j.1 : ℝ) : ℂ) +
      ins l d.s hl q j * I) = wP W i e₂ ((x : ℂ) + q.1 * I) * otherVariablesWeight W i e₂ d q.2 := by
  let e : ↥(insert l d.s) ≃ Option d.s := Finset.subtypeInsertEquivOption hl
  rw [← e.symm.prod_comp, Fintype.prod_option, otherVariablesWeight]
  congr 1
  · simp [e, ins, Finset.subtypeInsertEquivOption, hl]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have : (j : Fin r) ≠ l := fun h => hl (h ▸ j.2)
    simp [e, ins, Finset.subtypeInsertEquivOption, j.2, this]

theorem update_add_ins_eq_av (hv : d.Valid) (hl : d.LoneTrue l) (x : ℝ) (q : ℝ × (d.s → ℝ)) :
    (fun a => match (d.flip l).g a with
      | none => (0 : ℂ)
      | some j => if h : j ∈ (d.flip l).s then
          ((Function.update (fun _ => 4 * W.ι i) l x j : ℝ) : ℂ) + ins l d.s hl.1 q ⟨j, h⟩ * I else 0) =
      av W i d l ((x : ℂ) + q.1 * I) q.2 := by
  funext a
  have hmem : ∀ j, (d.flip l).g a = some j → j ∈ insert l d.s := by
    intro j hj
    by_cases h : a ∈ d.comp (d.cL l) <;> simp only [Dg.flip, h, if_true, if_false] at hj
    · rw [← Option.some.inj hj]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hv.1 a j hj)
  unfold av
  rcases hg : (d.flip l).g a with _ | j
  · rfl
  · have hj : j ∈ (d.flip l).s := hmem j hg
    simp only [hj, dite_true]
    by_cases hjs : j ∈ d.s
    · have : j ≠ l := fun h => hl.1 (h ▸ hjs)
      simp [ins, hjs, this]
    · have : j = l := (Finset.mem_insert.1 (hmem j hg)).resolve_right hjs
      subst this
      simp [ins, hjs]

include X hk in
theorem line_eq (hv : d.Valid) (hl : d.LoneTrue l) (x : ℝ) (hx : x = -c.y ∨ x = 4 * W.ι i) :
    MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg (d.flip l) (Function.update (fun _ => 4 * W.ι i) l x) 0 =
      ((2 * Real.pi : ℂ) ^ (m + (d.s.card + 1)))⁻¹ * ∑ κ ∈ ks X m,
        ∫ q, FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ x q ∂((volume : Measure ℝ).prod (mu W c i d κ)) := by
  unfold MeanValueIntermediateSteps.termAt
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [show (d.flip l).s.card = d.s.card + 1 from Finset.card_insert_of_notMem hl.1]
  refine (integral_eq_integral_comp_ins l d.s hl.1 _).trans ?_
  have h := fun κ (hκ : κ ∈ ks X m) => inner_line X e₂ l hk (kindPool_of_mem_kindTuples X hκ) hv hl x hx
  rw [← Finset.sum_congr rfl fun κ hκ => (h κ hκ).2, ← integral_finsetSum _ fun κ hκ => (h κ hκ).1]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  refine (congrArg₂ (· * ·) (prod_ins_eq_wP_mul_wQ (W := W) (i := i) e₂ l hl.1 x q)
    (finsum_mem_eq_finite_toFinset_sum _ (finite_kinds_sum_rkK_le X))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [FlippedLineIntegrand, mul_assoc]
  refine congrArg (wP W i e₂ _ * ·) (congrArg (otherVariablesWeight W i e₂ d q.2 * ·) ?_)
  refine congrArg₂ (diagramIntegrand W c i e₁ a₀ med lg (d.flip l)) ?_ (update_add_ins_eq_av l hv hl x q)
  funext a
  simp [xv, pt]

theorem kk_eq_kc_on_line (hk : MeanValueIntermediateSteps.KernelTransformProperties) (hs : 0 < W.ι i) (u : ℝ) :
    kk (((4 * W.ι i : ℝ) : ℂ) + u * I) = MeanValueIntermediateSteps.kc (((4 * W.ι i : ℝ) : ℂ) + u * I) :=
  (hk.1 _ (by simp; linarith)).symm

include X hk in
theorem flip_eq :
    term W c i e₁ e₂ M a₀ med lg (d.flip l) =
      MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg (d.flip l)
        (Function.update (fun _ => 4 * W.ι i) l (4 * W.ι i)) 0 := by
  rw [Function.update_eq_self l (fun _ => 4 * W.ι i)]
  unfold MeanValueIntermediateSteps.termAt term
  simp only [kk_eq_kc_on_line hk X.sm.ι0, Pi.zero_apply, Complex.ofReal_zero, add_zero]
  rfl

include X hk in
theorem base_eq (hv : d.Valid) (hl : d.LoneTrue l) :
    term W c i e₁ e₂ M a₀ med lg d = ((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹ * ∑ κ ∈ ks X m,
      ∫ z, otherVariablesWeight W i e₂ d z.1 * FlippedIntegrand l W c i e₁ M a₀ med lg d κ 0 z ∂(mu W c i d κ) := by
  unfold term
  refine congrArg (HMul.hMul (((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹)) ?_
  have h := fun κ (hκ : κ ∈ ks X m) => integrable_weight_mul_flippedIntegrand_zero e₂ X l hk (kindPool_of_mem_kindTuples X hκ) hv hl
  rw [Finset.sum_congr rfl fun κ hκ => show ∫ z, otherVariablesWeight W i e₂ d z.1 *
      FlippedIntegrand l W c i e₁ M a₀ med lg d κ 0 z ∂(mu W c i d κ) = _ from integral_prod _ (h κ hκ),
    ← integral_finsetSum _ fun κ hκ => (h κ hκ).integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  refine (congrArg₂ (· * ·) (show _ = otherVariablesWeight W i e₂ d θ by simp only [otherVariablesWeight, wP, kk_eq_kc_on_line hk X.sm.ι0])
    (finsum_mem_eq_finite_toFinset_sum _ (finite_kinds_sum_rkK_le X))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  refine congrArg (otherVariablesWeight W i e₂ d θ * ·) ?_
  refine Eq.trans ?_ (tint_flip_av_zero l hv hl θ _).symm
  refine congrArg (diagramIntegrand W c i e₁ a₀ med lg d _) (funext fun a => ?_)
  unfold preFlipVariables
  rcases d.g a <;> rfl

include X hk hsh in
theorem term_flip_eq_term_add_termAt (hv : d.Valid) (hl : d.LoneTrue l) :
    term W c i e₁ e₂ M a₀ med lg (d.flip l) = term W c i e₁ e₂ M a₀ med lg d +
      MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg (d.flip l)
        (Function.update (fun _ => 4 * W.ι i) l (-c.y)) 0 := by
  rw [flip_eq X e₂ l hk, line_eq X e₂ l hk hv hl _ (Or.inr rfl), line_eq X e₂ l hk hv hl _ (Or.inl rfl),
    base_eq X e₂ l hk hv hl,
    Finset.sum_congr rfl fun κ hκ => shift_eq e₂ X l hk hsh (kindPool_of_mem_kindTuples X hκ) hv hl,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← Nat.add_assoc, pow_succ]
  field_simp
  ring

end ArtinGaloisProofs.LoneResidue
