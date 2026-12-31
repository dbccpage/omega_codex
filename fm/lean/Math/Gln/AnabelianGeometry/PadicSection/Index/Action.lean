import Gln.AnabelianGeometry.PadicSection.Index.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.GaloisModel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv deg ord)
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y)
  {V : Place (PadicAlgCl p) Y.F} {D : Dv (PadicAlgCl p) Y.F} {f : Y.F} {x : J Y}

instance instCompactSpaceSubtypeAbsGaloisMemSubgroupΓ : CompactSpace M.Γ :=
  isCompact_iff_compactSpace.1 (M.Γ.isClosed_of_isOpen M.isOpen).isCompact

theorem semi (γ : M.Γ) : Semi (X := Y) (Y := Y) γ.1.toRingEquiv (M.ρ γ) := M.isModel.2.1 γ

private theorem apply_mul (γ δ : M.Γ) (f : Y.F) : M.ρ (γ * δ) f = M.ρ γ (M.ρ δ f) := by
  rw [map_mul]
  rfl

private theorem apply_one (f : Y.F) : M.ρ 1 f = f := by
  rw [map_one]
  rfl

private theorem mem_actPlace' (γ : M.Γ) : f ∈ (M.actPlace γ V).1 ↔ M.ρ γ⁻¹ f ∈ V.1 := Iff.rfl

theorem mem_actPlace (γ : M.Γ) : M.ρ γ f ∈ (M.actPlace γ V).1 ↔ f ∈ V.1 := by
  rw [mem_actPlace', ← apply_mul, inv_mul_cancel, apply_one]

theorem tr_actPlace (γ : M.Γ) (V) : Tr (M.ρ γ) V (M.actPlace γ V) :=
  ValuationSubring.ext _ _ fun _ => M.mem_actPlace γ

@[simp] theorem actPlace_one (V) : M.actPlace 1 V = V :=
  Subtype.ext <| ValuationSubring.ext _ _ fun f => by rw [mem_actPlace', inv_one, apply_one]

theorem actPlace_mul (γ δ : M.Γ) (V) : M.actPlace (γ * δ) V = M.actPlace γ (M.actPlace δ V) :=
  Subtype.ext <| ValuationSubring.ext _ _ fun f => by
    rw [mem_actPlace', mem_actPlace', mem_actPlace', mul_inv_rev, apply_mul]

theorem actPlace_bijective (γ : M.Γ) : Function.Bijective (M.actPlace γ) :=
  Function.bijective_iff_has_inverse.2 ⟨M.actPlace γ⁻¹,
    fun V => by rw [← actPlace_mul, inv_mul_cancel, actPlace_one],
    fun V => by rw [← actPlace_mul, mul_inv_cancel, actPlace_one]⟩

theorem ord_actPlace (γ : M.Γ) (V) (f : Y.F) : ord (M.actPlace γ V) (M.ρ γ f) = ord V f := by
  obtain ⟨π, hπ, h, -⟩ := AbsoluteGrothendieck.GoodReductionLogForms.semilinear_preserves_place_orders (X := Y) _ _ (M.semi γ)
  rw [(hπ _ _).1 (M.tr_actPlace γ V)]
  exact (h V f).1

theorem val_actPlace (γ : M.Γ) {c : PadicAlgCl p} (h : Val V f c) :
    Val (M.actPlace γ V) (M.ρ γ f) (γ.1 c) :=
  AbsoluteGrothendieck.CurvePlaceCharts.placeValue_tr_val (M.semi γ) (M.tr_actPlace γ V) h

theorem act_single (γ : M.Γ) (V) (n : ℤ) :
    M.act γ (Finsupp.single V n) = Finsupp.single (M.actPlace γ V) n :=
  Finsupp.mapDomain_single

theorem act_actPlace (γ : M.Γ) (D V) : M.act γ D (M.actPlace γ V) = D V := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp [hD, hE]
  | single W n => simp only [act_single, Finsupp.single_apply, (M.actPlace_bijective γ).1.eq_iff]

theorem act_apply (γ : M.Γ) (D V) : M.act γ D V = D (M.actPlace γ⁻¹ V) := by
  rw [← M.act_actPlace γ D, ← actPlace_mul, mul_inv_cancel, actPlace_one]

@[simp] theorem act_one (D) : M.act 1 D = D :=
  Finsupp.ext fun V => by rw [act_apply, inv_one, actPlace_one]

theorem act_mul (γ δ : M.Γ) (D) : M.act (γ * δ) D = M.act γ (M.act δ D) :=
  Finsupp.ext fun V => by simp only [act_apply, mul_inv_rev, actPlace_mul]

@[simp] theorem deg_act (γ : M.Γ) (D) : deg (M.act γ D) = deg D :=
  Finsupp.sum_mapDomain_index_inj (M.actPlace_bijective γ).1

theorem isDiv_act (γ : M.Γ) (h : IsDiv Y f D) : IsDiv Y (M.ρ γ f) (M.act γ D) := by
  refine ⟨(map_ne_zero _).2 h.1, fun W => ?_⟩
  obtain ⟨V, rfl⟩ := (M.actPlace_bijective γ).2 W
  rw [act_actPlace, ord_actPlace, h.2]

theorem act_mem_principal (γ : M.Γ) (h : D ∈ PrincipalDivisors₂ Y) : M.act γ D ∈ PrincipalDivisors₂ Y := by
  obtain ⟨f, hf⟩ := (mem_Pr_iff_exists_isDiv D).1 h
  exact (mem_Pr_iff_exists_isDiv _).2 ⟨_, M.isDiv_act γ hf⟩

theorem rep_act (γ : M.Γ) (h : Rep x D) : Rep (aJ (M.ρ γ) x) (M.act γ D) := by
  obtain ⟨π, hπ, -, -, H⟩ := AbsoluteGrothendieck.GoodReductionLogForms.semilinear_preserves_place_orders (X := Y) _ _ (M.semi γ)
  have e : M.actPlace γ = π := funext fun V => (hπ _ _).1 (M.tr_actPlace γ V)
  rw [act, e]
  exact H _ (AbsoluteGrothendieck.CurvePlaceCharts.isPull_of_semi (M.semi γ)) x D h

theorem galoisAction_divisorClass_one (x : J Y) : aJ (M.ρ 1) x = x := by
  rw [map_one, (actionOnCurveDatum_holds₂ _ Y).1]
  rfl

theorem galoisAction_divisorClass_mul (γ δ : M.Γ) (x : J Y) : aJ (M.ρ (γ * δ)) x = aJ (M.ρ γ) (aJ (M.ρ δ) x) := by
  rw [map_mul, ((actionOnCurveDatum_holds₂ _ Y).2 _ _ (M.semi γ)).2 _ _ (M.semi δ)]
  rfl

theorem mem_points_iff (h : Rep x D) : x ∈ M.points ↔ ∀ γ, M.act γ D - D ∈ PrincipalDivisors₂ Y :=
  forall_congr' fun γ => (divisorClass_eq_iff_isDiv_sub_of_rep (M.rep_act γ h) h).trans (mem_Pr_iff_exists_isDiv _).symm

private theorem isLocallyConstant_of_eventually {α : Type} (a : M.Γ → α → α) (v : α)
    (hmul : ∀ γ δ, a (γ * δ) v = a γ (a δ v)) (h : ∀ᶠ γ in nhds 1, a γ v = v) :
    IsLocallyConstant fun γ => a γ v := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun γ => ?_
  rw [← map_mul_left_nhds_one γ, Filter.eventually_map]
  exact h.mono fun δ hδ => by rw [hmul, hδ]

private theorem eventually_apply_eq (f : Y.F) : ∀ᶠ γ in nhds 1, M.ρ γ f = f :=
  (M.isModel.2.2 f).mem_nhds (M.apply_one f)

theorem isLocallyConstant_apply (f : Y.F) : IsLocallyConstant fun γ => M.ρ γ f :=
  M.isLocallyConstant_of_eventually (fun γ => M.ρ γ) f (fun _ _ => M.apply_mul _ _ _)
    (M.eventually_apply_eq f)

theorem isLocallyConstant_actPlace (V) : IsLocallyConstant fun γ => M.actPlace γ V := by
  classical
  refine M.isLocallyConstant_of_eventually _ V (fun _ _ => M.actPlace_mul _ _ _) ?_
  obtain ⟨t, -, ht⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_ord_eq V 1
  obtain ⟨f, hf⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.approx (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_finite (k := PadicAlgCl p) t).toFinset (fun _ => 0)
    fun W => if W = V then 1 else 0
  filter_upwards [M.eventually_apply_eq t, M.eventually_apply_eq f] with γ h₁ h₂
  have e₁ := M.ord_actPlace γ V t
  have e₂ := M.ord_actPlace γ V f
  rw [h₁] at e₁
  rw [h₂] at e₂
  have e₃ := (hf V (by simp [ht])).2
  have e₄ := (hf (M.actPlace γ V) (by simp [e₁, ht])).2
  rw [sub_zero] at e₃ e₄
  by_contra hne
  simp [e₃, e₄, hne] at e₂

theorem isLocallyConstant_act (D) : IsLocallyConstant fun γ => M.act γ D := by
  induction D using Finsupp.induction_linear with
  | zero => exact .of_constant _ (by simp)
  | add D E hD hE => simpa only [map_add] using hD.comp₂ hE (· + ·)
  | single V n =>
    simp only [act_single]
    exact (M.isLocallyConstant_actPlace V).comp fun W => Finsupp.single W n

theorem isLocallyConstant_jacobianAction (x : J Y) : IsLocallyConstant fun γ => aJ (M.ρ γ) x := by
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun γ => ?_
  filter_upwards [(M.isLocallyConstant_act D).eventually_eq γ] with δ hδ
  exact divisorClass_eq_of_rep_of_rep (hδ ▸ M.rep_act δ hD) (M.rep_act γ hD)

def closedPoint (V : Place (PadicAlgCl p) Y.F) : Dv (PadicAlgCl p) Y.F :=
  ∑ W ∈ (M.isLocallyConstant_actPlace V).range_finite.toFinset, Finsupp.single W 1

open Classical in
theorem closedPoint_apply (V W) :
    M.closedPoint V W = if ∃ γ, M.actPlace γ V = W then 1 else 0 := by
  simp only [closedPoint, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset, Set.mem_range]

theorem deg_closedPoint (V) :
    deg (M.closedPoint V) = (Set.range fun γ => M.actPlace γ V).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (M.isLocallyConstant_actPlace V).range_finite]
  refine (map_sum (AddMonoidHom.mk' (deg (k := PadicAlgCl p) (F := Y.F)) AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_add) _ _).trans ?_
  simp [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_single]

theorem closedPoint_mem (V) : M.closedPoint V ∈ M.rationalDivisors := fun γ => by
  classical
  refine Finsupp.ext fun W => ?_
  obtain ⟨W, rfl⟩ := (M.actPlace_bijective γ).2 W
  rw [act_actPlace, closedPoint_apply, closedPoint_apply]
  refine if_congr ((Equiv.mulLeft γ).exists_congr fun δ => ?_) rfl rfl
  rw [Equiv.coe_mulLeft, actPlace_mul, (M.actPlace_bijective γ).1.eq_iff]

theorem rationalDivisors_eq_closure :
    M.rationalDivisors = AddSubgroup.closure (Set.range M.closedPoint) := by
  classical
  refine le_antisymm (fun D hD => ?_)
    ((AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 M.closedPoint_mem))
  obtain ⟨s, hs⟩ : ∃ s : Finset _, ∀ W ∉ s, D W = 0 := ⟨D.support, by simp⟩
  induction s using Finset.induction_on generalizing D with
  | empty =>
    rw [show D = 0 from Finsupp.ext fun W => hs W (by simp)]
    exact zero_mem _
  | insert V s _ ih =>
    rw [← sub_add_cancel D (D V • M.closedPoint V)]
    refine add_mem (ih _ (sub_mem hD (zsmul_mem (M.closedPoint_mem V) _)) fun W hW => ?_)
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self V)) _)
    rw [Finsupp.sub_apply, Finsupp.smul_apply, closedPoint_apply]
    split_ifs with h
    · obtain ⟨γ, rfl⟩ := h
      rw [← M.act_actPlace γ D V, hD γ]
      simp
    · have : W ≠ V := fun e => h ⟨1, by rw [actPlace_one, e]⟩
      simp [hs W (by simp [hW, this])]

end MainClauses.AnabelianReciprocity.PadicSection.Index.GaloisModel
