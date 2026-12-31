import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.Reciprocity.ProjectiveLine
import Mathlib.FieldTheory.RatFunc.IntermediateField

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open scoped IntermediateField
noncomputable section

def projectiveLineCurve (k : Type) [Field k] : Cv k := { F := RatFunc k }

variable {k : Type} [Field k] [IsAlgClosed k]

theorem exists_ramificationIdx_ord_map {X Z : Cv k} (a : X.F →ₐ[k] Z.F) (W : Place k Z.F) :
    ∃ e : ℤ, 1 ≤ e ∧ ∀ y : X.F, ord W (a y) = e * ord (ps_b a W) y :=
  ⟨_, one_le_ord_map_of_isUnif (ps_b_spec a W) (isUnif_uniformizer _), ord_map_eq_ord_map_unif_mul_ord (ps_b_spec a W) (isUnif_uniformizer _)⟩

theorem val_map_eq_val_restrict_place {X Z : Cv k} (a : X.F →ₐ[k] Z.F) (W : Place k Z.F) {y : X.F} (hy : 0 ≤ ord (ps_b a W) y) :
    val W (a y) = val (ps_b a W) y := by
  refine val_eq W ?_
  obtain ⟨e, he, h⟩ := exists_ramificationIdx_ord_map a W
  rw [← a.commutes, ← map_sub, val_lt_one_iff]
  rcases (val_lt_one_iff _ _).1 (val_spec _ hy) with h1 | h1
  · exact Or.inl (by rw [h1, map_zero])
  · exact Or.inr (by rw [h]; nlinarith)

theorem ev_mapDomain_eq_ev_map_of_un {X Z : Cv k} (a : X.F →ₐ[k] Z.F) {y : X.F} {D : Dv k Z.F} (h : IsUnitOnSupport (a y) D) :
    ev y (Finsupp.mapDomain (ps_b a) D) = ev (a y) D := by
  have y0 : y ≠ 0 := fun e => h.1 (by rw [e, map_zero])
  have hb : ∀ W : Place k Z.F, D W ≠ 0 → ord (ps_b a W) y = 0 := fun W hW => by
    obtain ⟨e, he, h1⟩ := exists_ramificationIdx_ord_map a W
    have h2 := h.2 W hW
    rw [h1] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by omega)
  have key : ∀ S : Finset (Place k Z.F), (∀ W ∈ S, D W ≠ 0) →
      IsUnitOnSupport y (∑ W ∈ S, Finsupp.single (ps_b a W) (D W)) ∧
        ev y (∑ W ∈ S, Finsupp.single (ps_b a W) (D W)) = ∏ W ∈ S, val W (a y) ^ D W := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨⟨y0, fun V hV => absurd rfl hV⟩, by rw [Finset.sum_empty, Finset.prod_empty, ev_zero]⟩
    | insert W s hW ih =>
      intro hs
      obtain ⟨h1, h2⟩ := ih fun V hV => hs V (Finset.mem_insert_of_mem hV)
      have h3 := hb W (hs W (Finset.mem_insert_self _ _))
      have h4 : IsUnitOnSupport y (Finsupp.single (ps_b a W) (D W)) :=
        ⟨y0, fun V hV => by rw [(Finsupp.single_apply_ne_zero.1 hV).1]; exact h3⟩
      rw [Finset.sum_insert hW, Finset.prod_insert hW, ev_add h4 h1, h2, ev_single, val_map_eq_val_restrict_place a W h3.ge]
      refine ⟨⟨y0, fun V hV => ?_⟩, rfl⟩
      by_contra hc
      exact hV (by rw [Finsupp.add_apply, not_not.1 fun e => hc (h4.2 V e), not_not.1 fun e => hc (h1.2 V e), add_zero])
  exact (key D.support fun W hW => Finsupp.mem_support_iff.1 hW).2

theorem reciprocity_of_norm : Nrm_Cut → WeilReciprocity₃ := fun hN k _ _ X f g D E hf hg hDE => by
  obtain ⟨f0, rfl⟩ := (isDiv_iff_ne_zero_and_eq_div f D).1 hf
  obtain ⟨g0, rfl⟩ := (isDiv_iff_ne_zero_and_eq_div g E).1 hg
  by_cases hal : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := const_of_algebraic hal
    have e : dv k (algebraMap k X.F c) = 0 := Finsupp.ext fun V => by rw [principalDivisor_apply₂, ord_const]; rfl
    rw [e, ev_zero, ev_const fun h => g0 (by rw [h, map_zero]), deg_principal_divisor_eq_zero₃, zpow_zero]
  obtain ⟨a, t, rfl, ht, hT⟩ : ∃ (a : (projectiveLineCurve k).F →ₐ[k] X.F) (t : (projectiveLineCurve k).F), a t = g ∧ Transcendental k t ∧
      k⟮t⟯ = ⊤ :=
    ⟨k⟮g⟯.val.comp (RatFunc.algEquivOfTranscendental g hal).toAlgHom, RatFunc.X,
      RatFunc.algEquivOfTranscendental_X g hal, RatFunc.transcendental_X, RatFunc.adjoin_X⟩
  obtain ⟨h, h0, h1, h2⟩ := hN k (projectiveLineCurve k) X a f f0
  have hu : ∀ W : Place k X.F, ord (ps_b a W) t ≠ 0 → ord W f = 0 := fun W hW => by
    obtain ⟨e, he, h3⟩ := exists_ramificationIdx_ord_map a W
    refine (hDE W).resolve_right ?_
    rw [principalDivisor_apply₂, h3]
    exact mul_ne_zero (by omega) hW
  have e1 := ((isDiv_iff_ne_zero_and_eq_div _ _).1 (h1 _ _ hf ((ps_push_iff a _ _).2 rfl))).2
  have e2 := h2 (dv k t) (dv k (a t)) ((pull_iff_eq_divisorConorm _ _ _).2 (conorm_dv (ps_cst a) t).symm)
    fun W V hW hV => hu W (by rw [ps_b_iff.1 hW]; exact hV)
  rw [← e2, ← ev_mapDomain_eq_ev_map_of_un a ⟨g0, fun W hW => (hDE W).resolve_left hW⟩, e1]
  refine weil_reciprocity_projective_line ht hT h0 fun V hV => ?_
  classical
  rw [← principalDivisor_apply₂, ← e1, (ps_push_iff a _ _).2 rfl V]
  refine Finset.sum_eq_zero fun W hW => if_neg fun e => Finsupp.mem_support_iff.1 hW (hu W ?_)
  rw [ps_b_iff.1 e]; exact hV

end
end AbsoluteGrothendieck.PicTorsionPairing
