import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.HilbertPolynomials

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.SheafComparison

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Tests.Filtration
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)

variable {P A R L : Type} [Divisors P] [Ring A] [Ring R] [BigLength R] [OpField L] {d K : ℕ} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex} {g : Deg H}
  {M : GrMod (F.deg H) (Spaces Lᵐᵒᵖ)} {η : ℝ} {p : Deg H → ℝ} (V : Grand.Lift.Carrier L R)

theorem exists_same (F : Tests.Filtration (convex P) d A) (H) : ∃ f : Grand.AxesMap (F.axes H) (F.axes H), Fact f.Affine ∧ (∀ a, f.deg a + 0 = a) ∧ (∀ x, f.ring x = x) ∧
    ∀ M : GrMod (F.deg H) (Spaces Lᵐᵒᵖ), Nonempty ((Prime.Lift.moved f 0 M).map (Prime.Lift.onSpaces V) ≅ (GrMod.mapCoefficientsFunctor _ (Prime.Lift.onSpaces V)).obj M) :=
  let f : Grand.AxesMap (F.axes H) (F.axes H) := ⟨.id _, .id _, fun _ _ => id, (F.axes H).central, fun i => ⟨1, Ideal.subset_span (by simp)⟩⟩
  ⟨f, ⟨f.noZero⟩, add_zero, fun _ => rfl, fun M => ⟨(GrMod.mapCoefficientsFunctor _ _).mapIso (show Prime.Lift.moved f 0 M ≅ M from
    Hom.isoMk' (fun c => castIso M (add_zero c)) fun a b _ m => Hom.cast_comm M (add_zero a) (add_zero b) (Prime.Lift.moved_act f 0 _ m) rfl rfl)⟩⟩

theorem Shape.change (h : Shape g K η M p) (one : moduleLength R V.V = 1) : Shape g K η ((GrMod.mapCoefficientsFunctor _ (Prime.Lift.onSpaces V)).obj M) p := by
  obtain ⟨f, _, deg, ring, iso⟩ := exists_same V F H
  refine h.map (GrMod.mapCoefficientsFunctor _ (Prime.Lift.onSpaces V)) (fun u a => (Prime.Lift.isoError_onSpaces V (u.app a)).trans (by simp [one])) (Near.Second.wildTensorOnComplex V f 0).obj
    (fun Q => (Prime.Lift.nonempty_coh_onCx_iso V f 0 Q).map2 Iso.trans (iso _)) (fun Q j a => ?_) fun Q j a θ _ => ?_
  · rw [Near.Second.len_coh_onCx, one, deg, ENNReal.toReal_one, one_mul]
  · rw [Near.Second.rank_coh_act_onCx _ _ _ _ _ (by simpa using of_mem ..), one, deg, deg, ring, ENNReal.toReal_one, one_mul]

end FormsAsCovers.Summit.Diagonal.SheafComparison
