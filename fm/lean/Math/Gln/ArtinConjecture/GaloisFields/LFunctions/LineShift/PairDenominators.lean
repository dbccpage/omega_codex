import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.StepStatement
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} (W : TowerWithFamilies B)

lemma inv_pairL_eq_ite (α β : B.Form) (w : ℂ) :
    (W.DL α β w)⁻¹ = if α = β then w * ((w + 1) * W.DD α β w)⁻¹ else (W.DD α β w)⁻¹ := by
  unfold TowerWithFamilies.DL
  split_ifs
  · rw [inv_div, div_eq_mul_inv, mul_comm (W.DD α β w)]
  · rfl

lemma analyticAt_DL (α β : B.Form) (w₀ : ℂ) (hD : AnalyticAt ℂ (W.DD α β) w₀) (h0 : w₀ ≠ 0) :
    AnalyticAt ℂ (W.DL α β) w₀ := by
  by_cases h : α = β
  · have e : W.DL α β = fun w => W.DD α β w * (w + 1) / w := by
      funext w; simp [TowerWithFamilies.DL, h]
    rw [e]
    exact (hD.mul (analyticAt_id.add analyticAt_const)).div analyticAt_id h0
  · have e : W.DL α β = W.DD α β := by
      funext w; simp [TowerWithFamilies.DL, h]
    rw [e]; exact hD

lemma analyticAt_inv_pairL (α β : B.Form) (w₀ : ℂ) (hD : AnalyticAt ℂ (W.DD α β) w₀) (h0 : W.DD α β w₀ ≠ 0)
    (h1 : w₀ + 1 ≠ 0) : AnalyticAt ℂ (fun w => (W.DL α β w)⁻¹) w₀ := by
  have e : (fun w => (W.DL α β w)⁻¹) =
      fun w => if α = β then w * ((w + 1) * W.DD α β w)⁻¹ else (W.DD α β w)⁻¹ := by
    funext w; exact inv_pairL_eq_ite W α β w
  rw [e]
  by_cases h : α = β
  · simp only [h, if_true]
    subst h
    exact analyticAt_id.mul (((analyticAt_id.add analyticAt_const).mul hD).inv (mul_ne_zero h1 h0))
  · simp only [h, if_false]
    exact hD.inv h0

def PairDenominators (β ρ : B.Form) (y s : ℂ) : ℂ := (W.DL β ρ (s - y))⁻¹ * (W.DL ρ β (y - s))⁻¹

lemma pairFactor_eq_mul_pairDenominators (β ρ : B.Form) (s y : ℂ) : W.pf 0 (β, s) (ρ, y) =
    (W.DL (B.star β) ρ (-s - y) * W.DL β (B.star ρ) (s + y)) * PairDenominators W β ρ y s := by
  simp only [TowerWithFamilies.pf, PairDenominators, zero_sub, zero_add]
  ring

lemma pairFactor_swap_eq_mul_pairDenominators (β ρ : B.Form) (s y : ℂ) : W.pf 0 (ρ, y) (β, s) =
    (W.DL (B.star ρ) β (-y - s) * W.DL ρ (B.star β) (y + s)) * PairDenominators W β ρ y s := by
  simp only [TowerWithFamilies.pf, PairDenominators, zero_sub, zero_add]
  ring

lemma analyticAt_comp_mul_add {f : ℂ → ℂ} (u v s₀ : ℂ) (h : AnalyticAt ℂ f (u * s₀ + v)) :
    AnalyticAt ℂ (fun s => f (u * s + v)) s₀ :=
  by
  have hl : AnalyticAt ℂ (fun s : ℂ => u * s + v) s₀ := by fun_prop
  exact AnalyticAt.comp (g := f) (f := fun s : ℂ => u * s + v) h hl

lemma analyticAt_Dv (β ρ : B.Form) (y s₀ : ℂ) (h1 : AnalyticAt ℂ (W.DD β ρ) (s₀ - y))
    (h2 : AnalyticAt ℂ (W.DD ρ β) (y - s₀)) (n1 : W.DD β ρ (s₀ - y) ≠ 0) (n2 : W.DD ρ β (y - s₀) ≠ 0)
    (o1 : s₀ - y + 1 ≠ 0) (o2 : y - s₀ + 1 ≠ 0) : AnalyticAt ℂ (PairDenominators W β ρ y) s₀ := by
  have a1 := analyticAt_comp_mul_add 1 (-y) s₀ (f := fun w => (W.DL β ρ w)⁻¹)
    (by simpa [sub_eq_add_neg] using analyticAt_inv_pairL W β ρ _ h1 n1 o1)
  have a2 := analyticAt_comp_mul_add (-1) y s₀ (f := fun w => (W.DL ρ β w)⁻¹)
    (by simpa [neg_mul, one_mul, neg_add_eq_sub] using analyticAt_inv_pairL W ρ β _ h2 n2 o2)
  have e : PairDenominators W β ρ y = fun s => (fun w => (W.DL β ρ w)⁻¹) (1 * s + -y) * (fun w => (W.DL ρ β w)⁻¹) (-1 * s + y) := by
    funext s; simp only [PairDenominators, one_mul, neg_mul, neg_add_eq_sub, sub_eq_add_neg]
  rw [e]; exact a1.mul a2


lemma analyticAt_comp_affine {f : ℂ → ℂ} (L : ℂ → ℂ) (u v s₀ : ℂ) (hL : ∀ s, L s = u * s + v) (h : AnalyticAt ℂ f (L s₀)) :
    AnalyticAt ℂ (fun s => f (L s)) s₀ := by
  have e : (fun s => f (L s)) = fun s => f (u * s + v) := by funext s; rw [hL]
  rw [e]; exact analyticAt_comp_mul_add u v s₀ (by rw [← hL]; exact h)

def DenominatorRegularPartAtZero (β ρ : B.Form) (z₀ y s : ℂ) : ℂ := -((W.DL β ρ (s - y))⁻¹ * (dslope (W.DD ρ β) z₀ (y - s))⁻¹)

lemma Dv_eq_Qp_div_sub (β ρ : B.Form) (hne : ρ ≠ β) (z₀ : ℂ) (hz : W.DD ρ β z₀ = 0) (y s : ℂ) :
    PairDenominators W β ρ y s = DenominatorRegularPartAtZero W β ρ z₀ y s / (s - (y - z₀)) := by
  have h1 : W.DL ρ β (y - s) = W.DD ρ β (y - s) := by simp [TowerWithFamilies.DL, hne]
  have h2 : W.DD ρ β (y - s) = (y - s - z₀) * dslope (W.DD ρ β) z₀ (y - s) := by
    have := sub_smul_dslope (W.DD ρ β) z₀ (y - s)
    rw [hz, sub_zero, smul_eq_mul] at this; exact this.symm
  have h3 : y - s - z₀ = -(s - (y - z₀)) := by ring
  simp only [PairDenominators, DenominatorRegularPartAtZero, h1, h2, h3, div_eq_mul_inv, mul_inv, neg_mul, inv_neg, mul_neg]
  ring

lemma analyticAt_dslope_of_isOpen (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hA : AnalyticOnNhd ℂ f U) (z₀ w : ℂ) (hz₀ : z₀ ∈ U)
    (hw : w ∈ U) : AnalyticAt ℂ (dslope f z₀) w :=
  ((differentiableOn_dslope (hU.mem_nhds hz₀)).2 hA.differentiableOn).analyticAt (hU.mem_nhds hw)

lemma dslope_ne (f : ℂ → ℂ) (z₀ w : ℂ) (hz : f z₀ = 0) (h : (w = z₀ ∧ deriv f z₀ ≠ 0) ∨ f w ≠ 0) :
    dslope f z₀ w ≠ 0 := by
  rcases h with ⟨rfl, h⟩ | h
  · rwa [dslope_same]
  · have hw : w ≠ z₀ := by rintro rfl; exact h hz
    rw [dslope_of_ne _ hw, slope_def_module, hz, sub_zero, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 hw)) h

lemma analyticAt_Qp (β ρ : B.Form) (z₀ y s₀ : ℂ) (U : Set ℂ) (hU : IsOpen U) (hA : AnalyticOnNhd ℂ (W.DD ρ β) U)
    (hz₀ : z₀ ∈ U) (hz : W.DD ρ β z₀ = 0) (hw : y - s₀ ∈ U)
    (hd : (y - s₀ = z₀ ∧ deriv (W.DD ρ β) z₀ ≠ 0) ∨ W.DD ρ β (y - s₀) ≠ 0)
    (h1 : AnalyticAt ℂ (W.DD β ρ) (s₀ - y)) (n1 : W.DD β ρ (s₀ - y) ≠ 0) (o1 : s₀ - y + 1 ≠ 0) :
    AnalyticAt ℂ (DenominatorRegularPartAtZero W β ρ z₀ y) s₀ := by
  have a1 := analyticAt_comp_affine (f := fun w => (W.DL β ρ w)⁻¹) (fun s => s - y) 1 (-y) s₀ (fun s => by ring)
    (analyticAt_inv_pairL W β ρ _ h1 n1 o1)
  have a2 := analyticAt_comp_affine (f := dslope (W.DD ρ β) z₀) (fun s => y - s) (-1) y s₀ (fun s => by ring)
    (analyticAt_dslope_of_isOpen _ U hU hA z₀ _ hz₀ hw)
  exact (a1.mul (a2.inv (dslope_ne _ z₀ _ hz hd))).neg

def SameFormDenominatorRegularPart (β : B.Form) (y s : ℂ) : ℂ := -(((s - y + 1) * W.DD β β (s - y))⁻¹ * ((y - s + 1) * W.DD β β (y - s))⁻¹)

lemma Dv_self_eq_sq_mul_Qz (β : B.Form) (y s : ℂ) : PairDenominators W β β y s = (s - y) ^ 2 * SameFormDenominatorRegularPart W β y s := by
  simp only [PairDenominators, SameFormDenominatorRegularPart, inv_pairL_eq_ite, if_true]
  ring

lemma analyticAt_Qz (β : B.Form) (y s₀ : ℂ) (h1 : AnalyticAt ℂ (W.DD β β) (s₀ - y)) (h2 : AnalyticAt ℂ (W.DD β β) (y - s₀))
    (n1 : W.DD β β (s₀ - y) ≠ 0) (n2 : W.DD β β (y - s₀) ≠ 0) (o1 : s₀ - y + 1 ≠ 0) (o2 : y - s₀ + 1 ≠ 0) :
    AnalyticAt ℂ (SameFormDenominatorRegularPart W β y) s₀ := by
  have a1 := analyticAt_comp_affine (f := fun w => ((w + 1) * W.DD β β w)⁻¹) (fun s => s - y) 1 (-y) s₀ (fun s => by ring)
    (((analyticAt_id.add analyticAt_const).mul h1).inv (mul_ne_zero o1 n1))
  have a2 := analyticAt_comp_affine (f := fun w => ((w + 1) * W.DD β β w)⁻¹) (fun s => y - s) (-1) y s₀ (fun s => by ring)
    (((analyticAt_id.add analyticAt_const).mul h2).inv (mul_ne_zero o2 n2))
  exact (a1.mul a2).neg


def PairNumerators (β : B.Form) (o : Bool) (m : Ptc B) (s : ℂ) : ℂ :=
  if o then W.DL (B.star m.1) β (-m.2 - s) * W.DL m.1 (B.star β) (m.2 + s)
  else W.DL (B.star β) m.1 (-s - m.2) * W.DL β (B.star m.1) (s + m.2)

def ListPairFactor (β : B.Form) (o : Bool) (L : List (Ptc B)) (s : ℂ) : ℂ :=
  (L.map fun m => PairNumerators W β o m s * PairDenominators W β m.1 m.2 s).prod

lemma generalPairFactor_inl_right_eq (β : B.Form) (ξ : KindPoint B) (s : ℂ) : pfG W 0 ξ (.inl β, s) = ListPairFactor W β true (kindPointMembers ξ) s := by
  unfold pfG ListPairFactor
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [pairFactor_swap_eq_mul_pairDenominators]; rfl

lemma generalPairFactor_inl_left_eq (β : B.Form) (ξ : KindPoint B) (s : ℂ) : pfG W 0 (.inl β, s) ξ = ListPairFactor W β false (kindPointMembers ξ) s := by
  unfold pfG ListPairFactor
  simp only [kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  apply List.map_congr_left
  intro m _
  rw [pairFactor_eq_mul_pairDenominators]; rfl

end ArtinGaloisProofs.ContourShiftStep
