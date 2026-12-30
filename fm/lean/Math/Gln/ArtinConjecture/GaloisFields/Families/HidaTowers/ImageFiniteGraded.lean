import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite02
import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.GradedLevelMaps
set_option autoImplicit false

theorem ArtinGalois.ReachedDataRamification.towImFinD_holds : ArtinGalois.ReachedDataRamification.TowImFinD := by
  classical
  unfold ArtinGalois.ReachedDataRamification.TowImFinD
  intro p _ B star Mx G 𝒯 O₀ W' W Δ _ _ _ _ _ _ _ _ _ κ₀ ν Bc hB δ e hν hs _ hker htr _ hΔ Φ hΦ
  obtain ⟨n, hn⟩ := hΔ
  have hk : ∀ j (h : W'), algebraMap (ArtinSoluble.Iwasawa O₀ W') (MonoidAlgebra (ArtinSoluble.Iwasawa O₀ W') Δ)
      (ArtinSoluble.Iwasawa.of O₀ (h ^ p ^ j)) - 1 ∈ RingHom.ker (e j) := fun j h => by
    rw [hker j]
    exact Ideal.subset_span (Or.inl ⟨h, rfl⟩)
  have hcomp : Φ.comp (ArtinGaloisProofs.TowerImagePushforward.L 𝒯 e hk htr) =
      (ArtinSoluble.Iwasawa.mapCoeff W (Subring.inclusion hB)).comp (ArtinSoluble.Iwasawa.push (ArtinGalois.Z.WittExtendedSubring G.O) ν).toRingHom :=
    RingHom.ext fun μ => ArtinGaloisProofs.TowerImagePushforward.phi_L 𝒯 ν Bc hB δ e hk htr n hn Φ hΦ μ
  apply RingHom.Finite.of_comp_finite (f := ArtinGaloisProofs.TowerImagePushforward.L 𝒯 e hk htr)
  rw [hcomp]
  obtain ⟨s, hsB, hs⟩ := hs
  refine RingHom.Finite.comp (ArtinGaloisProofs.TowerImagePushforward.mapCoeff_finite (p := p) _ s
    (fun t => if h : t ∈ Bc then (⟨t, h⟩ : Bc) else 0) fun b => ?_) (ArtinGaloisProofs.TowerImagePushforward.push_finite ν hν)
  obtain ⟨a, ha, hb⟩ := hs b b.2
  refine ⟨fun t => ⟨a t, ha t⟩, Subtype.ext ?_⟩
  rw [hb]
  push_cast
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [dif_pos (hsB t ht)]
  rfl
