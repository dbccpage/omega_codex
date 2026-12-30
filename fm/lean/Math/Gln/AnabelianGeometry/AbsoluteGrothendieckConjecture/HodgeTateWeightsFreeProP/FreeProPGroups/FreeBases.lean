import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomUniqueness

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem existsUnique_continuousPadicAddHom_of_freeBasis {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hV : IsFreeProPBasis p V d g) (c : Fin d → ℤ_[p]) :
    ∃! f : V → ℤ_[p], IsContinuousPadicAddHom p f ∧ ∀ i, f (g i) = c i := by
  obtain ⟨F0, ⟨hc, hv⟩, hu⟩ := existsUnique_continuous_hom_proP_of_freeBasis (P := Multiplicative ℤ_[p]) hV
    (index_eq_prime_pow_of_pow_tendsto_one exists_pow_prime_pow_mem_of_mem_nhds_one) (fun i => Multiplicative.ofAdd (c i))
  refine ⟨fun v => Multiplicative.toAdd (F0 v), ⟨⟨continuous_toAdd.comp hc, fun a b => ?_⟩,
    fun i => ?_⟩, ?_⟩
  · show Multiplicative.toAdd (F0 (a * b)) = Multiplicative.toAdd (F0 a) + Multiplicative.toAdd (F0 b)
    rw [map_mul]
    rfl
  · show Multiplicative.toAdd (F0 (g i)) = c i
    rw [hv]
    rfl
  · rintro f' ⟨⟨hf'c, hf'a⟩, hf'g⟩
    let G : V →* Multiplicative ℤ_[p] :=
      MonoidHom.mk' (fun v => Multiplicative.ofAdd (f' v)) (fun a b => by rw [hf'a]; rfl)
    have hG : G = F0 := hu G ⟨continuous_ofAdd.comp hf'c, fun i => by
      show Multiplicative.ofAdd (f' (g i)) = _
      rw [hf'g]⟩
    funext v
    show f' v = Multiplicative.toAdd (F0 v)
    rw [← hG]
    rfl

theorem existsUnique_crossedHom_of_freeProPBasis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] {V : Subgroup F} (hVo : IsOpen (V : Set F)) {d : ℕ} {g : Fin d → V}
    (hV : IsFreeProPBasis p V d g) (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ) (c : Fin d → ℂ_[p]) :
    ∃! φ : V → ℂ_[p], φ ∈ crossedHomSubmodule p V ψ ∧ ∀ i, φ (g i) = c i := by
  obtain ⟨φ, hφ, hφg⟩ := cross_exists hV ψ hψ c
  exact ⟨φ, ⟨hφ, hφg⟩, fun φ' ⟨h', hg'⟩ =>
    cross_unique hVo hV ψ hψ h' hφ (fun i => (hg' i).trans (hφg i).symm)⟩

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

theorem free_basis_exists_homs (p : ℕ) [Fact p.Prime] : freeBasisHoms p := by
  intro F _ _ _ _ _ _ V d g hVo hV
  refine ⟨?_, fun c => RootsOfUnityAffineGroup₂.existsUnique_continuousPadicAddHom_of_freeBasis hV c, fun ψ hψ c => RootsOfUnityAffineGroup₂.existsUnique_crossedHom_of_freeProPBasis hVo hV ψ hψ c⟩
  intro P _ _ _ _ _ _ hP a
  exact RootsOfUnityAffineGroup₂.existsUnique_continuous_hom_proP_of_freeBasis hV hP a

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
