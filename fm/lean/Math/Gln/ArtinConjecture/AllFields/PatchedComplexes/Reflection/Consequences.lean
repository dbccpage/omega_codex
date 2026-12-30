import Gln.ArtinConjecture.AllFields.CharacterSpaces.Ends.ModulesToSheet
namespace ArtinAllFields.CyclicPatchedModules.Reflection₂
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] [IsLocalRing R] {D : Ends E O} {Th : Theory E O} (P : D.PartI) (Q : Th.ComplexesTheorems) (gv : D.Gives Th) (hS : S.Large)
  {x : Pt O (S.Tor (n + 1)) R}
include P Q gv hS

theorem T_eq_hat [IsNoetherianRing R] (hx : S.Near x) : Th.T x = D.hat D.e₀ x := by
  have k (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q] :
      Th.T x ≤ RingHom.ker q ↔ D.hat D.e₀ x ≤ RingHom.ker q := by
    rw [← Ideal.map_eq_bot_iff_le_ker, ← Ideal.map_eq_bot_iff_le_ker, ← (Q.atLevel hS n).T_map x q hx (AdicCompletionLimits.near_map hx q),
      gv.T_eq hS _ (AdicCompletionLimits.nil_map hx.seed q), (P.atLevel hS n).T_map_eq_hat_map_of_artinian _ hx C q (AdicCompletionLimits.nil_map hx.seed q)]
  exact le_antisymm (fun r h => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => (k C q).2 le h) fun r h => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => (k C q).1 le h

theorem sheet_eq (hx : S.Near x) : Th.sheet x = D.theory.sheet x := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := AdicCompletionLimits.exists_fac hx
  rw [(Q.atLevel hS n).sheet_map u g hu.near hx, AdicCompletionLimits.sheet_map (P.atLevel hS n) hu.near hx]
  refine congrArg _ (Ideal.ext fun r => ?_)
  rw [(Q.atLevel hS n).mem_sheet u hu.near hu.isAdicCompletion.flat, AdicCompletionLimits.mem_sheet (P.atLevel hS n) hu.near hu.isAdicCompletion.flat, T_eq_hat P Q gv hS hu.near]
  rfl

theorem on_theory (h : Th.IsPointOfSheet x) : D.theory.IsPointOfSheet x := ⟨h.1, sheet_eq P Q gv hS h.1 ▸ h.2⟩

theorem hecke_noeth [IsNoetherianRing R] (h : Th.IsPointOfSheet x) {w : Place p} (hw : w ∉ S) : Th.hecke x (F.prime w) = D.theory.hecke x (F.prime w) := by
  have o := AdicCompletionLimits.onT (P.atLevel hS n) (on_theory P Q gv hS h)
  refine Polynomial.ext fun i => sub_eq_zero.1 (Ideal.mem_bot.1 (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ _ => ?_))
  have nq := AdicCompletionLimits.near_map h.1 q
  rw [map_sub, ← Polynomial.coeff_map, ← Polynomial.coeff_map, ← o.hecke (P.atLevel hS n) q hw,
    ← (Q.atLevel hS n).hecke_map x q h.1 ⟨nq, by rw [(Q.atLevel hS n).sheet_map x q h.1 nq, h.2, Ideal.map_bot]⟩ w hw,
    gv.hecke_eq hS _ (o.art (P.atLevel hS n) q) w hw, sub_self]

theorem hecke_eq (h : Th.IsPointOfSheet x) {w : Place p} (hw : w ∉ S) : Th.hecke x (F.prime w) = D.theory.hecke x (F.prime w) := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := AdicCompletionLimits.exists_fac h.1
  have : Nontrivial (B ⧸ RingHom.ker g) := g.kerLift.domain_nontrivial
  have : IsLocalRing (B ⧸ RingHom.ker g) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have nq := hu.near.map_finite (RingHom.Finite.of_surjective (Ideal.Quotient.mk (RingHom.ker g)) Ideal.Quotient.mk_surjective)
  have o : Th.IsPointOfSheet _ := ⟨nq, by
    rw [(Q.atLevel hS n).sheet_map u _ hu.near nq, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← Ideal.map_eq_bot_iff_le_ker,
      ← (Q.atLevel hS n).sheet_map u g hu.near h.1, h.2]⟩
  rw [show u.map g = (u.map (Ideal.Quotient.mk (RingHom.ker g))).map g.kerLift from rfl] at h ⊢
  rw [(Q.atLevel hS n).hecke_map _ _ nq h w hw, AdicCompletionLimits.hecke_map (P.atLevel hS n) nq (AdicCompletionLimits.onT (P.atLevel hS n) (on_theory P Q gv hS h)) hw,
    hecke_noeth P Q gv hS o hw]

theorem isKatz {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (h : D.theory.IsKatz θ) : Th.IsKatz θ where
  seed := h.seed
  reduce := h.reduce
  euler T d w hw dw φ hφ _ _ _ y o le := by
    rw [hecke_eq P Q gv hS o fun k => hw (d.le k)]
    exact h.euler T d w hw dw φ hφ y (on_theory P Q gv hS o) le
  cut T d hT _ _ _ x hx z ρ e ρ₀ e₀ o un o₀ le r := (sheet_eq P Q gv hT hx).trans <|
    h.cut T d hT x hx z ρ e ρ₀ e₀ (on_theory P Q gv hT o) un (on_theory P Q gv hS o₀) le <| r.imp_right fun r =>
      ⟨r.1, r.2.1, fun w a b φ hφ => (hecke_eq P Q gv hS o₀ b).symm.trans (r.2.2 w a b φ hφ)⟩
  law x o := h.law x (on_theory P Q gv hS o)

end ArtinAllFields.CyclicPatchedModules.Reflection₂
