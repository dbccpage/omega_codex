import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.Embedding

open Matrix VectorField
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E → Prop}

abbrev AnA (p : E → Prop) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) : Prop := ∀ w, p w → AnalyticAt ℂ f w
def AnalyticRestrictionSubring (p : E → Prop) : Subring ({w // p w} → ℂ) where
  carrier := {f | ∃ F : E → ℂ, AnA p F ∧ f = fun w => F w.1}
  mul_mem' := by rintro _ _ ⟨F, a, rfl⟩ ⟨G, b, rfl⟩; exact ⟨F * G, fun w h => (a w h).mul (b w h), rfl⟩
  add_mem' := by rintro _ _ ⟨F, a, rfl⟩ ⟨G, b, rfl⟩; exact ⟨F + G, fun w h => (a w h).add (b w h), rfl⟩
  neg_mem' := by rintro _ ⟨F, a, rfl⟩; exact ⟨-F, fun w h => (a w h).neg, rfl⟩
  one_mem' := ⟨1, fun _ _ => analyticAt_const, rfl⟩
  zero_mem' := ⟨0, fun _ _ => analyticAt_const, rfl⟩
def res (F : E → ℂ) (h : AnA p F) : AnalyticRestrictionSubring p := ⟨fun w => F w.1, F, h, rfl⟩
theorem res_ind {P : AnalyticRestrictionSubring p → Prop} (h : ∀ F a, P (res F a)) (f) : P f := by
  obtain ⟨_, F, a, rfl⟩ := f
  exact h F a
def ev (w : {w // p w}) : AnalyticRestrictionSubring p →+* ℂ := (Pi.evalRingHom _ w).comp (AnalyticRestrictionSubring p).subtype
theorem ev_ext {f f' : AnalyticRestrictionSubring p} (h : ∀ w, ev w f = ev w f') : f = f' := Subtype.ext (funext h)
@[simp] theorem ev_res (w F) (h : AnA p F) : ev w (res F h) = F w.1 := rfl
def cs (c : ℂ) : AnalyticRestrictionSubring p := res (fun _ => c) fun _ _ => analyticAt_const
@[simp] theorem ev_cs (w : {w // p w}) (c) : ev w (cs c) = c := rfl
theorem unit_of {f : AnalyticRestrictionSubring p} (h : ∀ w, ev w f ≠ 0) : IsUnit f := by
  induction f using res_ind with
  | h F a => exact IsUnit.of_mul_eq_one (res F⁻¹ fun w hw => (a w hw).inv (h ⟨w, hw⟩)) (ev_ext fun w => mul_inv_cancel₀ (h w))

theorem analytic_fderiv_apply_vectorField {F : E → ℂ} {V : E → E} (a : AnA p F) (b : AnA p V) : AnA p fun w => fderiv ℂ F w (V w) := fun w h =>
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((a w h).fderiv.prod (b w h))
def IsDerivativeAlong (δ : Derivation ℤ (AnalyticRestrictionSubring p) (AnalyticRestrictionSubring p)) (V : E → E) : Prop := AnA p V ∧ ∀ F a w, ev w (δ (res F a)) = fderiv ℂ F w.1 (V w.1)
theorem exists_derivation_of_vectorField (δ : ({w // p w} → ℂ) → {w // p w} → ℂ) (V : E → E) (b : AnA p V)
    (e : ∀ F, AnA p F → ∀ w, δ (fun w => F w.1) w = fderiv ℂ F w.1 (V w.1)) : ∃ D, IsDerivativeAlong D V ∧ ∀ f, (D f).1 = δ f.1 := by
  have m : ∀ f : AnalyticRestrictionSubring p, δ f.1 ∈ AnalyticRestrictionSubring p := res_ind fun F a => ⟨_, analytic_fderiv_apply_vectorField a b, funext (e F a)⟩
  refine ⟨mkD (fun f => ⟨_, m f⟩) (res_ind fun F a => res_ind fun G c => ev_ext fun w => ?_)
    (res_ind fun F a => res_ind fun G c => ev_ext fun w => ?_), ⟨b, e⟩, fun _ => rfl⟩
  · show δ (fun w => (F + G) w.1) w = δ (fun w => F w.1) w + δ (fun w => G w.1) w
    rw [e _ a, e _ c, e _ fun w h => (a w h).add (c w h), fderiv_add (a _ w.2).differentiableAt (c _ w.2).differentiableAt]; rfl
  · show δ (fun w => (F * G) w.1) w = F w.1 * δ (fun w => G w.1) w + G w.1 * δ (fun w => F w.1) w
    rw [e _ a, e _ c, e _ fun w h => (a w h).mul (c w h), fderiv_mul (a _ w.2).differentiableAt (c _ w.2).differentiableAt]; rfl
variable {δ δ' : Derivation ℤ (AnalyticRestrictionSubring p) (AnalyticRestrictionSubring p)} {V V' : E → E}
theorem IsDerivativeAlong.res (h : IsDerivativeAlong δ V) (F a) : δ (res F a) = res _ (analytic_fderiv_apply_vectorField a h.1) := ev_ext (h.2 F a)
theorem IsDerivativeAlong.cs (h : IsDerivativeAlong δ V) (c) : δ (cs c) = 0 := ev_ext fun w => by rw [Q.cs, h.2]; simp
theorem IsDerivativeAlong.br (h : IsDerivativeAlong δ V) (h' : IsDerivativeAlong δ' V') (w) : ∃ B : E, ∀ F a, ev w (δ (δ' (Q.res F a)) - δ' (δ (Q.res F a))) = fderiv ℂ F w.1 B := by
  refine ⟨lieBracket ℂ V V' w.1, fun F a => ?_⟩
  rw [map_sub, h'.res, h.2, h.res, h'.2, fderiv_apply_lieBracket (n := ⊤) (a _ w.2).contDiffAt le_top (h'.1 _ w.2).differentiableAt (h.1 _ w.2).differentiableAt]

theorem analyticAt_matrix_det₅ {m : Type} [Fintype m] [DecidableEq m] {M : E → Matrix m m ℂ} {w} (h : ∀ i j, AnalyticAt ℂ (fun x => M x i j) w) :
    AnalyticAt ℂ (fun x => (M x).det) w := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => h _ _)
theorem analyticAt_matrix_inv_entry {m : Type} [Fintype m] [DecidableEq m] {M : E → Matrix m m ℂ} {w} (h : ∀ i j, AnalyticAt ℂ (fun x => M x i j) w)
    (h0 : (M w).det ≠ 0) (i j) : AnalyticAt ℂ (fun x => (M x)⁻¹ i j) w := by
  simp only [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine ((analyticAt_matrix_det₅ h).inv h0).mul (analyticAt_matrix_det₅ fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h _ _]

variable {g : ℕ}
def Tr (w a b : Fin g → ℂ) (f : (Fin g → ℂ) → ℂ) : (Fin g → ℂ) → ℂ := fun z => Complex.exp (-(w ⬝ᵥ (a + z))) * f (b + z)
abbrev Ent (f : (Fin g → ℂ) → ℂ) : Prop := ∀ z, AnalyticAt ℂ f z
theorem Ent.pd {f : (Fin g → ℂ) → ℂ} (h : Ent f) (k) : Ent (pd k f) := fun z =>
  analytic_fderiv_apply_vectorField (p := fun _ => True) (V := fun _ => Pi.single k 1) (fun z _ => h z) (fun _ _ => analyticAt_const) z trivial
theorem line {f : (Fin g → ℂ) → ℂ} (h : Ent f) (k z) : HasDerivAt (fun t : ℂ => f (z + t • Pi.single k 1)) (pd k f z) 0 :=
  (h z).differentiableAt.hasFDerivAt.hasLineDerivAt _
theorem Ent.tr {f : (Fin g → ℂ) → ℂ} (h : Ent f) (w a b) : Ent (Tr w a b f) := fun z => by
  refine AnalyticAt.mul (AnalyticAt.cexp' ?_) (AnalyticAt.comp (f := fun z => b + z) (h _) (analyticAt_const.add analyticAt_id))
  unfold dotProduct
  exact (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_const.add (analyticAt_pi_iff.1 analyticAt_id i))).neg
theorem partialDeriv_translate {f : (Fin g → ℂ) → ℂ} (h : Ent f) (w a b k) : pd k (Tr w a b f) = Tr w a b fun z => pd k f z - w k * f z := by
  funext z
  refine (line (h.tr w a b) k z).unique ?_
  have := ((((hasDerivAt_id' (0 : ℂ)).mul_const (w k)).const_add (w ⬝ᵥ (a + z))).neg.cexp).mul (line h k (b + z))
  convert this using 1
  · funext t; simp [Tr, add_assoc]
  · simp [Tr]; ring
theorem partialDeriv_sub_const_mul₄ {f f' : (Fin g → ℂ) → ℂ} (h : Ent f) (h' : Ent f') (c k z) : pd k (fun z => f z - c * f' z) z = pd k f z - c * pd k f' z :=
  (line (f := fun z => f z - c * f' z) (fun z => (h z).sub (analyticAt_const.mul (h' z))) k z).unique ((line h k z).sub ((line h' k z).const_mul c))

end MumfordTateTateForms.LG.LevelRing.Q
