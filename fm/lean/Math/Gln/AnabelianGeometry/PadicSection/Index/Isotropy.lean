import Gln.AnabelianGeometry.PadicSection.Index.Action
import Gln.AnabelianGeometry.PadicSection.Index.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv ord)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
open AbsoluteGrothendieck.PicTorsionPairing (val ev IsWeilPairingValue)

namespace Isotropy

section Evaluation
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {Y : Cv k} {f g : Y.F} {D E : Dv k Y.F}

def IsUnitOn (f : Y.F) (E : Dv k Y.F) : Prop := ∀ V ∈ E.support, ∃ c ≠ 0, Val V f c

theorem val_eq {V : Place k Y.F} {c : k} (h : Val V f c) : val V f = c := vl_eq_of_val h

theorem isUnitOn_of_isDiv (hf : IsDiv Y f D) (h : ∀ V, E V ≠ 0 → D V = 0) : IsUnitOn f E := by
  intro V hV
  have hord : ord V f = 0 := (hf.2 V).symm.trans (h V (Finsupp.mem_support_iff.1 hV))
  have hval := val_vl_of_mem ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord V f).2 hord.ge)
  refine ⟨_, fun h0 => ?_, hval⟩
  rw [h0, place_val_zero_iff, hord] at hval
  exact hf.1 (hval.resolve_right (by norm_num))

theorem IsUnitOn.val_ne_zero (h : IsUnitOn f E) {V : Place k Y.F} (hV : V ∈ E.support) :
    val V f ≠ 0 := by
  obtain ⟨c, h0, hc⟩ := h V hV
  rwa [val_eq hc]

theorem IsUnitOn.ev_ne_zero (h : IsUnitOn f E) : ev f E ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hV => zpow_ne_zero _ (h.val_ne_zero hV)

omit [IsAlgClosed k] [CharZero k] in
theorem IsUnitOn.sub (hD : IsUnitOn f D) (hE : IsUnitOn f E) : IsUnitOn f (D - E) := by
  classical
  exact fun V hV => (Finset.mem_union.1 (Finsupp.support_sub hV)).elim (hD V) (hE V)

theorem ev_div (hf : IsUnitOn f E) (hg : IsUnitOn g E) : ev (f / g) E = ev f E / ev g E := by
  simp only [ev, Finsupp.prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun V hV => ?_
  obtain ⟨a, -, ha⟩ := hf V hV
  obtain ⟨b, h0, hb⟩ := hg V hV
  rw [val_eq ha, val_eq hb, ← div_zpow, div_eq_mul_inv, div_eq_mul_inv,
    val_eq (place_val_mul₃ ha (place_val_inv₂ hb h0))]

theorem ev_sub (hD : IsUnitOn f D) (hE : IsUnitOn f E) : ev f (D - E) = ev f D / ev f E := by
  classical
  rw [eq_div_iff hE.ev_ne_zero]
  conv_rhs => rw [← sub_add_cancel D E]
  exact (Finsupp.prod_add_index (fun _ _ => zpow_zero _) fun V hV =>
    zpow_add₀ ((Finset.mem_union.1 hV).elim (hD.sub hE).val_ne_zero hE.val_ne_zero)).symm

theorem exists_move (E : Dv k Y.F) {S : Set (Place k Y.F)} (hS : S.Finite) :
    ∃ P ∈ PrincipalDivisors₂ Y, ∀ V ∈ S, (E + P) V = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨W, hW⟩
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨f, hf⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.approx hS.toFinset (fun _ => (0 : Y.F)) fun V => -E V
  simp only [Set.Finite.mem_toFinset, sub_zero] at hf
  refine ⟨AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dv k f, (mem_Pr_iff_exists_isDiv _).2 ⟨f, (hf W hW).1, fun _ => rfl⟩, fun V hV => ?_⟩
  rw [Finsupp.add_apply, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.principal_divisor_apply_eq_ord, (hf V hV).2, add_neg_cancel]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y) {N : ℕ} {f : Y.F}
  {D E E' : Dv (PadicAlgCl p) Y.F}

theorem map_ev (γ : M.Γ) (h : IsUnitOn f E) : γ.1 (ev f E) = ev (M.ρ γ f) (M.act γ E) := by
  refine Eq.trans ?_ (Finsupp.prod_mapDomain_index_inj (M.actPlace_bijective γ).1).symm
  rw [ev, map_finsuppProd]
  refine Finsupp.prod_congr fun V hV => ?_
  obtain ⟨c, -, hc⟩ := h V hV
  rw [map_zpow₀, val_eq hc, val_eq (M.val_actPlace γ hc)]

def conjSupport (E : Dv (PadicAlgCl p) Y.F) : Set (Place (PadicAlgCl p) Y.F) :=
  {V | ∃ γ, M.act γ E V ≠ 0}

theorem conjSupport_finite (E : Dv (PadicAlgCl p) Y.F) : (conjSupport M E).Finite :=
  ((M.isLocallyConstant_act E).range_finite.biUnion fun D _ => D.support.finite_toSet).subset
    fun _ ⟨γ, h⟩ => Set.mem_biUnion (Set.mem_range_self γ) (Finsupp.mem_support_iff.2 h)

def ConjDisjoint (E E' : Dv (PadicAlgCl p) Y.F) : Prop :=
  ∀ σ τ V, M.act σ E V = 0 ∨ M.act τ E' V = 0

theorem conjDisjoint_of_avoids (h : ∀ V ∈ conjSupport M E, E' V = 0) : ConjDisjoint M E E' := by
  refine fun σ τ V => or_iff_not_imp_left.2 fun hV => ?_
  rw [M.act_apply]
  exact h _ ⟨τ⁻¹ * σ, by rwa [M.act_mul, M.act_actPlace]⟩

theorem exists_move_kummer {z : M.Γ → J Y} (hE : N • E - D ∈ PrincipalDivisors₂ Y)
    (hz : ∀ γ, Rep (z γ) (M.act γ E - E)) {S : Set (Place (PadicAlgCl p) Y.F)} (hS : S.Finite) :
    ∃ E' f, IsDiv Y f (N • E' - D) ∧ (∀ γ, Rep (z γ) (M.act γ E' - E')) ∧ ∀ V ∈ S, E' V = 0 := by
  obtain ⟨P, hP, hPS⟩ := exists_move E hS
  obtain ⟨f, hf⟩ := (mem_Pr_iff_exists_isDiv _).1 (add_mem hE (nsmul_mem hP N))
  refine ⟨E + P, f, by rwa [smul_add, add_sub_right_comm], fun γ => ?_, hPS⟩
  obtain ⟨g, hg⟩ := (mem_Pr_iff_exists_isDiv _).1 (sub_mem (M.act_mem_principal γ hP) hP)
  rw [map_add, add_sub_add_comm]
  exact (AbsoluteGrothendieck.GoodReductionLogForms.pic_of (X := Y)).2.2.1 _ _ _ g (hz γ) hg

theorem isUnitOn_conj (hf : IsDiv Y f (N • E - D)) (hE : ConjDisjoint M E E')
    (hD : ConjDisjoint M D E') (σ τ : M.Γ) : IsUnitOn (M.ρ σ f) (M.act τ E') :=
  isUnitOn_of_isDiv (M.isDiv_act σ hf) fun V hV => by
    rw [map_sub, map_nsmul, Finsupp.sub_apply, Finsupp.smul_apply, (hE σ τ V).resolve_right hV,
      (hD σ τ V).resolve_right hV, smul_zero, sub_zero]

theorem isDiv_conj_div (hf : IsDiv Y f (N • E - D)) (hD : D ∈ M.rationalDivisors) (σ τ : M.Γ) :
    IsDiv Y (M.ρ σ f / M.ρ τ f) (N • (M.act σ E - M.act τ E)) := by
  have h := isDiv_mul_add (M.isDiv_act σ hf) (isDiv_inv_neg (M.isDiv_act τ hf))
  rwa [← div_eq_mul_inv, ← sub_eq_add_neg, map_sub, map_sub, hD σ, hD τ, sub_sub_sub_cancel_right,
    map_nsmul, map_nsmul, ← smul_sub] at h

variable (h : ∀ σ τ, IsUnitOn (M.ρ σ f) (M.act τ E))
include h

theorem map_ev_conj (γ σ τ : M.Γ) :
    γ.1 (ev (M.ρ σ f) (M.act τ E)) = ev (M.ρ (γ * σ) f) (M.act (γ * τ) E) := by
  rw [map_ev M γ (h σ τ), M.act_mul, map_mul]
  rfl

theorem ev_conj_div_sub (σ σ' τ τ' : M.Γ) :
    ev (M.ρ σ f / M.ρ σ' f) (M.act τ E - M.act τ' E) =
      ev (M.ρ σ f) (M.act τ E) / ev (M.ρ σ f) (M.act τ' E) /
        (ev (M.ρ σ' f) (M.act τ E) / ev (M.ρ σ' f) (M.act τ' E)) := by
  rw [ev_div ((h _ _).sub (h _ _)) ((h _ _).sub (h _ _)), ev_sub (h _ _) (h _ _),
    ev_sub (h _ _) (h _ _)]

end Isotropy

open Isotropy in
theorem GaloisModel.kummerIsotropic {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}
    (M : GaloisModel Y) : M.KummerIsotropic := by
  rintro N e z z' hN he ⟨D, hD, E₀, hE₀, hz₀⟩ ⟨D', hD', E₀', hE₀', hz₀'⟩
  obtain ⟨E, f, hf, hz, hE⟩ := exists_move_kummer M hE₀ hz₀ (conjSupport_finite M D')
  obtain ⟨E', f', hf', hz', hE'⟩ :=
    exists_move_kummer M hE₀' hz₀' ((conjSupport_finite M E).union (conjSupport_finite M D))
  have hdisj : ConjDisjoint M E E' := conjDisjoint_of_avoids M fun V hV => hE' V (.inl hV)
  have hu := isUnitOn_conj M hf hdisj (conjDisjoint_of_avoids M fun V hV => hE' V (.inr hV))
  have hu' := isUnitOn_conj M hf' (fun σ τ V => (hdisj τ σ V).symm) (conjDisjoint_of_avoids M hE)
  have h0 := fun σ τ => (hu σ τ).ev_ne_zero
  have h0' := fun σ τ => (hu' σ τ).ev_ne_zero
  refine ⟨fun σ => ev (M.ρ 1 f) (M.act σ E') / ev (M.ρ 1 f) (M.act 1 E') /
    (ev (M.ρ σ f') (M.act 1 E) / ev (M.ρ 1 f') (M.act 1 E)), ?_, fun σ => ?_, fun σ τ => ?_⟩
  · exact (((M.isLocallyConstant_act E').comp (ev (M.ρ 1 f))).div (.const _)).div
      (((M.isLocallyConstant_apply f').comp (ev · (M.act 1 E))).div (.const _))
  · exact div_ne_zero (div_ne_zero (h0 _ _) (h0 _ _)) (div_ne_zero (h0' _ _) (h0' _ _))
  have hweil := he.eq N (z σ) (aJ (M.ρ σ) (z' τ)) _ hN
    ⟨M.act σ E - M.act 1 E, M.act (σ * τ) E' - M.act σ E', _, _, by rw [M.act_one]; exact hz σ,
      by rw [M.act_mul, ← map_sub]; exact M.rep_act σ (hz' τ), isDiv_conj_div M hf hD _ _,
      isDiv_conj_div M hf' hD' _ _, fun V => by
        have := hdisj σ (σ * τ) V
        have := hdisj σ σ V
        have := hdisj 1 (σ * τ) V
        have := hdisj 1 σ V
        simp only [Finsupp.sub_apply]
        omega, rfl⟩
  simp only [hweil, ev_conj_div_sub M hu, ev_conj_div_sub M hu', map_div₀, map_ev_conj M hu,
    map_ev_conj M hu', mul_one]
  have := h0 1 (σ * τ)
  have := h0' (σ * τ) 1
  field_simp [h0, h0']

end MainClauses.AnabelianReciprocity.PadicSection.Index
