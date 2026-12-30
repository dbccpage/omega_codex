import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.NoetherianDescent
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa

variable {p : ℕ} {Λ B : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing B] [Algebra Λ B]

theorem LocalExt.p_mem (E : LocalExt Λ) (hp : (p : Λ) ∈ maximalIdeal Λ) : (p : E.A) ∈ maximalIdeal E.A := by
  simpa only [map_natCast] using map_nonunit (algebraMap Λ E.A) _ hp

instance [PComplete p Λ] (E : LocalExt Λ) : PComplete p E.A :=
  .of_mem (maximalIdeal E.A) (E.p_mem (PComplete.mem_maximalIdeal p Λ))

theorem LocalExt.exists_domain_dvd [IsDomain Λ] [PComplete p Λ] (E : LocalExt Λ) (j : E.A →ₐ[Λ] B) (J : Ideal B)
    [IsAdicComplete J B] (hinj : Function.Injective (algebraMap Λ B))
    (hj : ∀ a ∈ maximalIdeal E.A, j a ∈ J.radical) :
    ∃ (D : LocalExt Λ) (q : E.A →ₐ[Λ] D.A), IsDomain D.A ∧ Function.Surjective q ∧
      ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (θ : Iwasawa Λ G) (x : Iwasawa E.A G),
        IsPrimitive θ → mapCoeff G (algebraMap Λ B) θ ∣ mapCoeff G j.toRingHom x →
          mapCoeff G (algebraMap Λ D.A) θ ∣ mapCoeff G q.toRingHom x := by
  obtain ⟨E', s, i, hs, hi, rfl⟩ : ∃ (E' : LocalExt Λ) (s : E.A →ₐ[Λ] E'.A) (i : E'.A →ₐ[Λ] B),
      Function.Surjective s ∧ Function.Injective i ∧ i.comp s = j :=
    ⟨E.quot (RingHom.ker j) (eq_bot_iff.2 fun x hx => hinj (by simpa using hx)),
      Ideal.Quotient.mkₐ Λ (RingHom.ker j), Ideal.kerLiftAlg j, Ideal.Quotient.mk_surjective,
      Ideal.kerLiftAlg_injective j, rfl⟩
  obtain ⟨D, q, hD, hq⟩ := E'.exists_domain
  refine ⟨D, q.comp s, hD, hq.comp hs, fun G _ _ _ θ x hθ h => ?_⟩
  have h1 : mapCoeff G (algebraMap Λ E'.A) θ ∣ mapCoeff G s.toRingHom x := by
    refine ((isPrimitive_mapCoeff (algebraMap Λ E'.A)).2 hθ).dvd_of_mapCoeff_dvd i.toRingHom J ?_ hi ?_
    · intro a ha
      obtain ⟨a, rfl⟩ := hs a
      exact hj a fun hu => ha (hu.map s)
    · rw [mapCoeff_mapCoeff, mapCoeff_mapCoeff, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
      exact h
  have h2 := map_dvd (mapCoeff G q.toRingHom) h1
  rwa [mapCoeff_mapCoeff, mapCoeff_mapCoeff, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h2

end ArtinSoluble.R.Main
