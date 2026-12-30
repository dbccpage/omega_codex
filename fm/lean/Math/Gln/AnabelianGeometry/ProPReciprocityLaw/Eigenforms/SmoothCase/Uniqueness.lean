import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.GeometricallyProPModels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.MapsOfFunctionFields
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.FunctionFieldStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open AnabelianReciprocityLaw

theorem existsUnique_inducesIdentity {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {X : Extension K} (hp : p ≠ 2) (hX : ∃ x y : X.Δ, x * y ≠ y * x) (M M' : ProModel p X K) :
    ∃! f, InducesIdentity M M' f := by
  obtain ⟨A, hA⟩ := M.C.fg
  obtain ⟨e, he, hconst⟩ := exists_equiv_constants M M'
  have hone (s : ProPGrothendieck.Ge M'.C.F) : M'.f s = 1 ↔ s ∈ ProPGrothendieck.NuS M'.C.F M'.C.cusps {p} :=
    (M'.eq_one_iff s).trans (mem_proKernel_iff M'.C s).symm
  have hrange : M.f.range = ⊤ := M.f.range_eq_top.2 (surjective M)
  have hker : M'.f.ker = (ProPGrothendieck.NuS M'.C.F M'.C.cusps {p}).map (ProPGrothendieck.Ge M'.C.F).subtype := by
    refine le_antisymm (fun s hs => ⟨⟨s, ker_le_geometric M' hs⟩, (hone _).1 hs, rfl⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (hone s).2 hs
  have hnonab : ∃ s t : ProPGrothendieck.Ge M'.C.F, s * t * s⁻¹ * t⁻¹ ∉ ProPGrothendieck.NuS M'.C.F M'.C.cusps {p} := by
    obtain ⟨x, y, hxy⟩ := hX
    obtain ⟨s, hs, hx⟩ := M'.map.ge x.2
    obtain ⟨t, ht, hy⟩ := M'.map.ge y.2
    refine ⟨⟨s, hs⟩, ⟨t, ht⟩, fun h => hxy (Subtype.ext ?_)⟩
    have h : M'.f (s * t * s⁻¹ * t⁻¹) = 1 := (hone _).2 h
    simp only [map_mul, map_inv, hx, hy] at h
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h)
  have h := ProPGrothendieck.hs_main p {p} K M.C.Ω M'.C.Ω X.E M.C.F M'.C.F M'.C.cusps A e M.f M'.f hp rfl
    (Complements.Uniqueness.exists_embedding_padic K p) hA.symm M'.C.fg M'.C.trdeg M'.C.finite M'.continuous
    (surjective M') hker hnonab M.continuous (hrange ▸ isOpen_univ) (fun _ hK _ _ => map_inertia_eq_one M hK) hconst
  exact (existsUnique_congr fun _ => exists_congr fun θ => and_congr_left' (he θ)).1 h

theorem modelIsUnique : ModelIsUnique := fun _ _ _ _ _ _ _ M M' hp hg hX =>
  nonempty_algEquiv M M' (existsUnique_inducesIdentity hp (exists_mul_ne hg hX))

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
