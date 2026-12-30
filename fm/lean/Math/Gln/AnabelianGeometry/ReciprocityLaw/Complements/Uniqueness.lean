import Gln.AnabelianGeometry.ReciprocityLaw.Complements.UniquenessMaps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open Uniqueness

theorem Uniqueness.existsUnique_inducesIdentity {K : Type} [Field K] [NumberField K]
    {X : Extension K} (hX : X.IsHyperbolic) (M M' : X.Model K) : ∃! f, InducesIdentity M M' f := by
  obtain ⟨A, hA, hunr⟩ := Uniqueness.exists_generators M
  obtain ⟨e, he, hconst⟩ := exists_equiv_constants M M'
  obtain ⟨_, -, hM'⟩ := M'.exists_geometric hX
  obtain ⟨-, -, -, -, hnonab, -⟩ := hM' 3 Nat.prime_three
  have hrange : M.f.range = ⊤ := M.f.range_eq_top.2 (Uniqueness.surjective M)
  have hker : M'.f.ker = (ProPGrothendieck.NuS M'.C.F M'.C.cusps Set.univ).map (ProPGrothendieck.Ge M'.C.F).subtype := by
    refine (ker_eq_kernel M').trans (le_antisymm (fun s hs => ?_) ?_)
    · exact ⟨⟨s, M'.C.kernel_le_geometric hs⟩, (Layers.Library.mem_kernel_iff M'.C _).1 hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact (Layers.Library.mem_kernel_iff M'.C s).2 hs
  have h := ProPGrothendieck.hs_main 3 Set.univ K M.C.Ω M'.C.Ω X.E M.C.F M'.C.F M'.C.cusps A e M.f M'.f
    (by decide) trivial (exists_embedding_padic K 3) hA M'.C.fg M'.C.trdeg M'.C.finite
    M'.continuous (Uniqueness.surjective M') hker hnonab M.continuous (hrange ▸ isOpen_univ) hunr
    hconst
  exact (existsUnique_congr fun _ => exists_congr fun θ => and_congr_left' (he θ)).1 h

theorem modelUnique : ModelUnique := fun _ _ _ _ hX =>
  exists_matchesCusps hX (existsUnique_inducesIdentity hX)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
