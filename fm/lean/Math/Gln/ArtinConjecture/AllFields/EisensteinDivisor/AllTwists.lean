import Gln.ArtinConjecture.AllFields.EisensteinDivisor.AllTwists.Main
namespace ArtinAllFields.Theory
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O} {S T : F.Lev} {n : ℕ}

theorem EisensteinDivisorTheorem.isXi (P₃ : Th.EisensteinDivisorTheorem) (P₁ : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hF : F.F1) (hd : S.IsDeep) (hS : S.Large)
    {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ) (he : Th.Extends θ) (hT : S.DeepLE T) : Th.GeneratesXiIdeal θ T := by
  obtain _ | n := n
  · exact EisensteinLadder.katzXi_zero P₁ hS hT hθ
  obtain ⟨U, le, new, hU, inf⟩ := AllTwists.exists_level_large_forall_inf hS.toFull T _ (AllTwists.fresh_inf hS.toFull hθ.seed)
  have su : S.DeepLE U := ⟨le, fun w a b => (new w a b).1⟩
  have dV : (T ⊔ U).IsDeep := fun w m => m.elim (hd.of_deepLE hT w) (hd.of_deepLE su w)
  have i : U.InfOrder U (T ⊔ U) := fun w a b => inf w (a.resolve_right b)
  refine AllTwists.isXi_of_larger P₁ P₂ hF hd hS (fun a b => (P₃ hF a b _).carries) hT hθ hU le le_sup_right (dV.deepLE le_sup_left)
    (fun w a b => (new w a b).2) i (fun w a b => (new w (a.resolve_left b) (mt (hT.le ·) b)).2)
    ((P₃ hF (hd.of_deepLE su) hU _).katz _ (dV.deepLE le_sup_right) i) fun z y on' u r' _ on r hc e1 e2 => ?_
  obtain ⟨θ', h, a⟩ := he U su hU _ (dV.deepLE le_sup_right) z on' u r' _ e1 on r hc
  exact ⟨θ', h, e2 ▸ a⟩

end ArtinAllFields.Theory
