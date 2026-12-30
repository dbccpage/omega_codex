import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.FiniteExtensionComplete
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrameExistenceUniqueness
open ArtinGalois.ReciprocityTheoremAssembly

theorem toHat_mvPowerSeries_surjective (hB : HatBasic) {O : Type} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    [IsPrecomplete (maximalIdeal O) O] (m : ℕ) :
    Function.Surjective (toHat (maximalIdeal (MvPowerSeries (Fin m) O))) := by
  set 𝔪 := maximalIdeal (MvPowerSeries (Fin m) O)
  obtain ⟨⟨hnoeth, hl, -⟩, -, hu, -, -, -⟩ := hB _ 𝔪
  set I : Ideal (MvPowerSeries (Fin m) O) := Ideal.span (Set.range MvPowerSeries.X)
  set J := I.map (toHat 𝔪)
  have hmax : maximalIdeal (Hat 𝔪) = 𝔪.map (toHat 𝔪) := ArtinSoluble.CompletedLocal.maximalIdeal_eq _
  have hC : ∀ s : MvPowerSeries (Fin m) O, s ∈ 𝔪 ↔ MvPowerSeries.constantCoeff s ∈ maximalIdeal O := by
    intro s
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff]
  have hI : I ≤ 𝔪 := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hC _).2 (by simp))
  have hJ : J ≤ maximalIdeal (Hat 𝔪) := hmax ▸ Ideal.map_mono hI
  have hJt : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hJ
  have : IsHausdorff J (Hat 𝔪) := IsHausdorff.of_isLocalRing _ _ hJt
  apply surjective_of_mk_map_comp_surjective (I := I) (toHat 𝔪)
  have : Nontrivial (Hat 𝔪 ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJt
  have : IsLocalRing (Hat 𝔪 ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hloc : IsLocalHom (Ideal.Quotient.mk J) :=
    isLocalHom_of_le_jacobson_bot J (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hJ)
  let f : O →+* Hat 𝔪 ⧸ J := (Ideal.Quotient.mk J).comp ((toHat 𝔪).comp MvPowerSeries.C)
  have hK : (maximalIdeal O).map f ≤ maximalIdeal (Hat 𝔪 ⧸ J) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h1 := (isUnit_map_iff (Ideal.Quotient.mk J) _).1 hunit
    exact (hu _).1 h1 ((hC _).2 (by simpa using ha))
  have : IsHausdorff ((maximalIdeal O).map f) (Hat 𝔪 ⧸ J) :=
    IsHausdorff.of_isLocalRing _ _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hK)
  have hle : 𝔪 ≤ I ⊔ (maximalIdeal O).map MvPowerSeries.C := by
    intro s hs
    have e : s = (s - MvPowerSeries.C (MvPowerSeries.constantCoeff s)) +
      MvPowerSeries.C (MvPowerSeries.constantCoeff s) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (mem_span_X _ (by simp)))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ((hC s).1 hs)))
  have hf : Function.Surjective f := by
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal O) f
    intro w
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, hb⟩ := residue_approx hB 𝔪 x
    refine ⟨MvPowerSeries.constantCoeff b, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq]
    set c := MvPowerSeries.constantCoeff b
    have h1 : toHat 𝔪 (MvPowerSeries.C c) - x ∈ (I ⊔ (maximalIdeal O).map MvPowerSeries.C).map (toHat 𝔪) := by
      have e : toHat 𝔪 (MvPowerSeries.C c) - x = -(x - toHat 𝔪 b) - toHat 𝔪 (b - MvPowerSeries.C c) := by
        rw [map_sub]; ring
      rw [e]
      refine sub_mem (neg_mem (Ideal.map_mono hle (hmax ▸ (mem_maximalIdeal _).2 hb)))
        (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (mem_span_X _ (by simp [c]))))
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) h1
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_map, Ideal.map_map] at h2
    rw [RingHom.comp_assoc] at h2
    have h3 : f c - Ideal.Quotient.mk J x = Ideal.Quotient.mk J (toHat 𝔪 (MvPowerSeries.C c) - x) := by
      simp [f]
    rw [h3]
    exact h2
  intro y
  obtain ⟨c, hc⟩ := hf y
  exact ⟨MvPowerSeries.C c, hc⟩

end ArtinGaloisProofs.FrameExistenceUniqueness
