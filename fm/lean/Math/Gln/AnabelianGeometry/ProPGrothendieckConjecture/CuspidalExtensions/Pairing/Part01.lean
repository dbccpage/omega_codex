import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.TrivialActions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem pairing_PK_holds : CuspPullbackLemma := by
  intro p _ g n B F E B' P E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ M r A C _ _ _ i hi
  let D : Subgroup (E' × C) := (A.N.π.toMonoidHom.comp (.fst _ _)).eqLocus (i.comp (.snd _ _))
  have Dc : IsClosed (D : Set (E' × C)) := isClosed_eq (A.N.π.continuous.comp continuous_fst) (hi.comp continuous_snd)
  have : CompactSpace D := isCompact_iff_compactSpace.1 Dc.isCompact
  have hD : ∀ e : D, A.N.π e.1.1 = i e.1.2 := fun e => e.2
  let j : P →ₜ* D := ⟨(A.N.j.toMonoidHom.prod 1).codRestrict D fun q => (Mx_proj_comp_j A.N q).trans (map_one i).symm,
    (A.N.j.continuous.prodMk continuous_const).subtype_mk _⟩
  let π : D →ₜ* C := ⟨(MonoidHom.snd _ _).comp D.subtype, continuous_snd.comp continuous_subtype_val⟩
  let f : D →ₜ* E' := ⟨(MonoidHom.fst _ _).comp D.subtype, continuous_fst.comp continuous_subtype_val⟩
  refine ⟨D, _, _, {}, ⟨⟨A.N.S, j, π, fun a b h => A.N.inj (congrArg f h), fun x => ?_, fun e => ⟨fun h => ?_, ?_⟩, fun e σ h => ?_⟩,
    A.f.comp f, A.φ, A.fj, fun e => (A.base _).trans (congrArg (fun x => M.π (r x)) (hD e)), A.onto, A.ker, A.old, A.orientationCompat, fun x => ?_⟩,
    fun _ => rfl, fun _ => .refl _, ⟨1, map_one _, by simp⟩, fun e _ => ⟨e.1.1, hD e, rfl, fun q s h => congrArg f h⟩⟩
  · obtain ⟨e, h⟩ := A.N.surj (i x)
    exact ⟨⟨(e, x), h⟩, rfl⟩
  · obtain ⟨q, hq⟩ := (A.N.ex e.1.1).1 ((hD e).trans ((congrArg i h).trans (map_one i)))
    exact ⟨q, Subtype.ext (Prod.ext hq h.symm)⟩
  · rintro ⟨q, rfl⟩; rfl
  · have := A.N.mark e.1.1 σ fun q => congrArg f (h q)
    rwa [hD] at this
  · obtain ⟨e, h1, h2, h3⟩ := A.pt (i x)
    exact ⟨⟨(e, x), h1⟩, rfl, h2, Subtype.ext (Prod.ext h3 (show x * 1 * x⁻¹ = 1 by simp))⟩
end ProPGrothendieck.CuspidalExtension
