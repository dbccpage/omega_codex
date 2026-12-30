import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFunctional
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedUnipotentSubgroups
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions

section gen
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (ρ : Fin n → Fin n → ℝ) (hρ0 : ∀ a b, 0 ≤ ρ a b) (hρ : ∀ a c b, a < c → c < b → ρ a c * ρ c b ≤ ρ a b)
include hρ0 hρ
theorem unipotent_mul_entry_norm_le (y y' : GL (Fin n) K) (hy : Uni y) (hy' : Uni y') (h : ∀ a b, a < b → ‖y.val a b‖ ≤ ρ a b) (h' : ∀ a b, a < b → ‖y'.val a b‖ ≤ ρ a b) :
    ∀ a b, a < b → ‖(y * y').val a b‖ ≤ ρ a b := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hρ0 a b) fun c _ => ?_
  rcases lt_trichotomy c a with hc | rfl | hc
  · rw [hy a c hc.le, if_neg hc.ne', zero_mul, norm_zero]; exact hρ0 a b
  · rw [hy c c le_rfl, if_pos rfl, one_mul]; exact h' c b hab
  · rcases lt_trichotomy c b with hb | rfl | hb
    · rw [norm_mul]; exact le_trans (mul_le_mul (h a c hc) (h' c b hb) (norm_nonneg _) (hρ0 a c)) (hρ a c b hc hb)
    · rw [hy' c c le_rfl, if_pos rfl, mul_one]; exact h a c hab
    · rw [hy' c b hb.le, if_neg hb.ne', mul_zero, norm_zero]; exact hρ0 a b
theorem entry_bound_inv (y : GL (Fin n) K) (hy : Uni y) (hyi : Uni y⁻¹) (h : ∀ a b, a < b → ‖y.val a b‖ ≤ ρ a b) : ∀ a b, a < b → ‖y⁻¹.val a b‖ ≤ ρ a b := by
  have key : ∀ (d : ℕ) (a b : Fin n), a < b → b.val - a.val ≤ d → ‖y⁻¹.val a b‖ ≤ ρ a b := by
    intro d
    induction d with
    | zero => intro a b hab hd; exact absurd hd (by have : a.val < b.val := hab; omega)
    | succ d ih =>
      intro a b hab hd
      have h0 : (y⁻¹ * y).val a b = 0 := by rw [inv_mul_cancel]; simp [hab.ne]
      rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), hy b b le_rfl, if_pos rfl, mul_one] at h0
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hρ0 a b) fun c hc => ?_
      have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
      rcases lt_trichotomy c a with hc | rfl | hc
      · rw [hyi a c hc.le, if_neg hc.ne', zero_mul, norm_zero]; exact hρ0 a b
      · rw [hyi c c le_rfl, if_pos rfl, one_mul]; exact h c b hab
      · rcases lt_or_gt_of_ne hcb with hb | hb
        · rw [norm_mul]
          have hb' : c.val < b.val := hb
          have hc' : a.val < c.val := hc
          exact le_trans (mul_le_mul (ih a c hc (by omega)) (h c b hb) (norm_nonneg _) (hρ0 a c)) (hρ a c b hc hb)
        · rw [hy c b hb.le, if_neg hb.ne', mul_zero, norm_zero]; exact hρ0 a b
  exact fun a b hab => key _ a b hab le_rfl
end gen

theorem gen {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] {n : ℕ} (M : ReductionTheory.MatApi K n) (ρ : Fin n → Fin n → ℝ) (hρ0 : ∀ a b, 0 ≤ ρ a b) (hρ : ∀ a c b, a < c → c < b → ρ a c * ρ c b ≤ ρ a b) :
    ∃ J : Subgroup (GL (Fin n) K), (∀ y, y ∈ J ↔ Uni y ∧ ∀ a b, a < b → ‖y.val a b‖ ≤ ρ a b) ∧ IsCompact (J : Set (GL (Fin n) K)) := by
  have u1 : Uni (1 : GL (Fin n) K) := ((M.z0 1).1).2 (M.qs 0).1
  have um : ∀ g h : GL (Fin n) K, Uni g → Uni h → Uni (g * h) := fun g h hg hh => ((M.z0 _).1).2 ((M.qs 0).2.1 g h (((M.z0 g).1).1 hg) (((M.z0 h).1).1 hh))
  have ui : ∀ g : GL (Fin n) K, Uni g → Uni g⁻¹ := fun g hg => ((M.z0 _).1).2 ((M.qs 0).2.2 g (((M.z0 g).1).1 hg))
  let J : Subgroup (GL (Fin n) K) :=
    { carrier := {y | Uni y ∧ ∀ a b, a < b → ‖y.val a b‖ ≤ ρ a b}
      one_mem' := ⟨u1, fun a b hab => by simp [hab.ne, hρ0 a b]⟩
      mul_mem' := fun {y y'} h h' => ⟨um y y' h.1 h'.1, unipotent_mul_entry_norm_le ρ hρ0 hρ y y' h.1 h'.1 h.2 h'.2⟩
      inv_mem' := fun {y} h => ⟨ui y h.1, entry_bound_inv ρ hρ0 hρ y h.1 (ui y h.1) h.2⟩ }
  refine ⟨J, fun y => Iff.rfl, ?_⟩
  set B : Set (Mx n K) := Set.univ.pi fun a => Set.univ.pi fun b => if b ≤ a then {if a = b then (1 : K) else 0} else Metric.closedBall 0 (ρ a b) with hB
  have hBk : IsCompact B := isCompact_univ_pi fun a => isCompact_univ_pi fun b => by
    show IsCompact (if b ≤ a then ({if a = b then (1 : K) else 0} : Set K) else Metric.closedBall 0 (ρ a b))
    by_cases h : b ≤ a
    · rw [if_pos h]; exact isCompact_singleton
    · rw [if_neg h]; exact isCompact_closedBall (0 : K) (ρ a b)
  have memB : ∀ x : Mx n K, x ∈ B ↔ (∀ a b, b ≤ a → x a b = if a = b then 1 else 0) ∧ ∀ a b, a < b → ‖x a b‖ ≤ ρ a b := fun x => by
    constructor
    · intro h
      refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
      · have this : x a b ∈ (if b ≤ a then ({if a = b then (1 : K) else 0} : Set K) else Metric.closedBall 0 (ρ a b)) := h a (Set.mem_univ _) b (Set.mem_univ _)
        rw [if_pos hab] at this; exact this
      · have this : x a b ∈ (if b ≤ a then ({if a = b then (1 : K) else 0} : Set K) else Metric.closedBall 0 (ρ a b)) := h a (Set.mem_univ _) b (Set.mem_univ _)
        rw [if_neg (not_le.2 hab)] at this; simpa using this
    · rintro ⟨h1, h2⟩ a _ b _
      show x a b ∈ (if b ≤ a then ({if a = b then (1 : K) else 0} : Set K) else Metric.closedBall 0 (ρ a b))
      by_cases hab : b ≤ a
      · rw [if_pos hab]; exact h1 a b hab
      · rw [if_neg hab]; simpa using h2 a b (not_le.1 hab)
  have hBu : ∀ x ∈ B, IsUnit (of x) := fun x hx => by
    have h1 := ((memB x).1 hx).1
    have ht : (of x).BlockTriangular id := fun a b hab => by
      have hab' : b < a := hab
      show x a b = 0
      rw [h1 a b hab'.le, if_neg hab'.ne']
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular ht]
    have : ∏ i, (of x) i i = 1 := Finset.prod_eq_one fun i _ => by
      show x i i = 1
      rw [h1 i i le_rfl, if_pos rfl]
    rw [this]; exact isUnit_one
  have hdet : Continuous fun x : Mx n K => (of x).det := Continuous.matrix_det continuous_id
  let σ : {x : Mx n K // IsUnit (of x)} → GL (Fin n) K := fun x => x.2.unit
  have hσ : Continuous σ := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    have e : (fun x : {x : Mx n K // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) K).val) = fun x => ((of x.1).det)⁻¹ • (of x.1).adjugate := by
      funext x
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    show Continuous fun x : {x : Mx n K // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) K).val
    rw [e]
    refine Continuous.smul ((hdet.comp continuous_subtype_val).inv₀ fun x => ?_) (Continuous.matrix_adjugate continuous_subtype_val)
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 x.2)
  have hs : IsCompact {x : {x : Mx n K // IsUnit (of x)} | x.1 ∈ B} := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' {x : {x : Mx n K // IsUnit (of x)} | x.1 ∈ B}) = B := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hBu x hx⟩, hx, rfl⟩
    rw [this]; exact hBk
  have : (J : Set (GL (Fin n) K)) = σ '' {x : {x : Mx n K // IsUnit (of x)} | x.1 ∈ B} := by
    ext y
    constructor
    · intro hy
      refine ⟨⟨of.symm y.val, y.isUnit⟩, (memB _).2 ⟨hy.1, hy.2⟩, Units.ext rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨((memB _).1 hx).1, ((memB _).1 hx).2⟩
  rw [this]
  exact hs.image hσ

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → UnipotentSubgroupsCompact := by
  intro hbas hmat _ hq hlc _ _ _ _ _ _ k _ _ v n
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((hbas k).nrm v x).2.2 y).2
  have hq0 : (0 : ℝ) < q v := by have := (hq k).1 v; linarith
  refine ⟨fun r => ?_, fun t ht => ?_⟩
  · obtain ⟨J, hJ, hc⟩ := gen (hmat (v.adicCompletion k) n) (fun a b => (q v : ℝ) ^ (r * ((b.val : ℤ) - a.val))) (fun a b => (zpow_pos hq0 _).le) (fun a c b _ _ => by
      rw [← zpow_add₀ hq0.ne']; apply le_of_eq; congr 1; ring)
    exact ⟨J, hJ, hc⟩
  · obtain ⟨J, hJ, hc⟩ := gen (hmat (v.adicCompletion k) n) (fun _ _ => ‖t‖) (fun _ _ => norm_nonneg _) (fun _ _ _ _ _ => by
      have := norm_nonneg t; nlinarith)
    refine ⟨J, fun y => ?_, hc⟩
    rw [hJ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun a b hab => ?_⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact h2 a b h
      · rw [h1 a b h.le, if_neg hab, norm_zero]; exact norm_nonneg _
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a b hab => h2 a b hab.ne⟩

end GeneralLinearForms.Proofs₂.BoundedUnipotentSubgroups
