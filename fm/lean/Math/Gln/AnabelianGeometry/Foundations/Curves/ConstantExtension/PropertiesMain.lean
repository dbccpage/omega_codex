import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PicardInjective
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceOfEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ExtendAutomorphism

namespace PadicSections.G.LocalCurveModels

open PadicSections.B PadicSections.G.ConstantExtensionPicardMap

theorem X1g_holds : X1g := by
  intro κ F K L _ _ _ _ _ _ _ _ hκ hK hF hL hE hc
  refine ⟨⟨phi hF hE hc, PadicSections.G.LtL_X1_Pi.phi_inj hF hL hE hc, fun W => ⟨⟨psi hF hE hc W, psi_spec hF hE hc W,
    fun W' h => psi_eq hF hE hc h⟩, fun W' hW' => ⟨fun t ht => ?_, ?_⟩⟩⟩,
    PadicSections.G.LtL_X1_C2c.clause2 hF hL hE hc, fun s g hsg hon => PadicSections.G.LtL_X1_C3.clause3 hE hc s g hsg hon⟩
  · rw [psi_eq hF hE hc hW']; exact psi_unif hF hE hc W ht
  · rw [phi_mk, Finsupp.mapDomain_single, psi_eq hF hE hc hW']

theorem exists_preimage_algebraMap_of_mapsTo {κ K : Type} [Field κ] [Field K] [Algebra κ K] (hb : PadicSections.V.IsAlgebraicOverFiniteField κ) (g : K ≃+* K)
    (hg : ∀ c, ∃ c', g (algebraMap κ K c) = algebraMap κ K c') :
    ∀ c', ∃ c, g (algebraMap κ K c) = algebraMap κ K c' := by
  intro c'
  obtain ⟨p, hpm, hp⟩ := hb c'
  have hp0 : p.map (Int.castRingHom K) ≠ 0 := (hpm.map _).ne_zero
  let S : Set K := (p.map (Int.castRingHom K)).rootSet K ∩ Set.range (algebraMap κ K)
  have hS : S.Finite := (Polynomial.rootSet_finite _ _).subset Set.inter_subset_left
  have hroot : ∀ x : K, Polynomial.eval₂ (Int.castRingHom K) x p = 0 → x ∈ (p.map (Int.castRingHom K)).rootSet K := by
    intro x hx
    rw [Polynomial.mem_rootSet]
    refine ⟨hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simpa using hx
  have hev : ∀ x : K, Polynomial.eval₂ (Int.castRingHom K) (g x) p = g (Polynomial.eval₂ (Int.castRingHom K) x p) := by
    intro x
    have h := Polynomial.hom_eval₂ p (Int.castRingHom K) (g : K →+* K) x
    rw [RingHom.ext_int ((g : K →+* K).comp (Int.castRingHom K)) (Int.castRingHom K)] at h
    exact h.symm
  have hmaps : Set.MapsTo g S S := by
    rintro x ⟨hx1, ⟨c, rfl⟩⟩
    obtain ⟨d, hd⟩ := hg c
    refine ⟨hroot _ ?_, ⟨d, hd.symm⟩⟩
    rw [Polynomial.mem_rootSet, Polynomial.aeval_def, Polynomial.eval₂_map,
      RingHom.ext_int ((algebraMap K K).comp (Int.castRingHom K)) (Int.castRingHom K)] at hx1
    rw [hev, hx1.2, map_zero]
  have hbij := (hS.injOn_iff_bijOn_of_mapsTo hmaps).mp g.injective.injOn
  have hc' : algebraMap κ K c' ∈ S := by
    refine ⟨hroot _ ?_, ⟨c', rfl⟩⟩
    have := congrArg (algebraMap κ K) hp
    rw [map_zero, Polynomial.hom_eval₂,
      RingHom.ext_int ((algebraMap κ K).comp (algebraMap ℤ κ)) (Int.castRingHom K)] at this
    exact this
  obtain ⟨x, ⟨-, ⟨c, rfl⟩⟩, hx⟩ := hbij.surjOn hc'
  exact ⟨c, hx⟩

theorem X1_holds : X1 := by
  intro l κ F K L _ _ _ _ _ _ _ _ hX
  obtain ⟨-, -, hκ, hb, hK, hF, hL, hE, hc⟩ := hX
  obtain ⟨h1, h2, h3⟩ := X1g_holds κ F K L hκ hK hF hL hE hc
  refine ⟨h1, h2, fun s g hsg => h3 s g hsg (exists_preimage_algebraMap_of_mapsTo hb g fun c => ?_)⟩
  obtain ⟨c', -, h⟩ := hsg c
  exact ⟨c', h⟩

end PadicSections.G.LocalCurveModels
