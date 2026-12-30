import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.GroupAlgebraLocalHomomorphism
open ArtinSoluble Iwasawa IsLocalRing

theorem isLocalHom_of_group {p : ℕ} {W R G : Type} [CommRing W] [IsLocalRing W] [PComplete p W] [CommRing R]
    [IsLocalRing R] [Algebra W R] [IsLocalHom (algebraMap W R)] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    (f : Iwasawa W G →ₐ[W] R) (hf : ∀ c, f (of W c) - 1 ∈ maximalIdeal R) : IsLocalHom f.toRingHom := by
  refine ⟨fun x hx => by_contra fun hn => ?_⟩
  have hm : x ∈ adicIdeal G (maximalIdeal W) :=
    (mem_adicIdeal (p := p) _ x).2 fun hu => hn ((isUnit_iff (p := p) x).2 hu)
  have hle : adicIdeal G (maximalIdeal W) ≤ (maximalIdeal R).comap f.toRingHom :=
    sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => by
        simpa [Ideal.mem_comap] using map_nonunit (algebraMap W R) a ha)
      (augIdeal_le.2 fun g _ => by simpa [Ideal.mem_comap] using hf g)
  exact (mem_maximalIdeal _).1 (hle hm) hx

end ArtinAllFieldsLemmas.GroupAlgebraLocalHomomorphism

open ArtinSoluble in
theorem ArtinAllFieldsProofs.C.Spec.local_holds : ArtinAllFieldsProofs.C.Spec.Local := by
  unfold ArtinAllFieldsProofs.C.Spec.Local
  intro p _ K S W R _ _ _ _ _ _ _ hS f hf
  have := System.zpFinite hS
  exact ArtinAllFieldsLemmas.GroupAlgebraLocalHomomorphism.isLocalHom_of_group (p := p) f hf

end
