import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.FactorSystem

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] {π : E →* Γ} {s : Γ → E}

theorem sectionConj_marked (hs : ∀ σ, π (s σ) = σ) {n : ℕ} (x : Fin n → π.ker) (hME : IsMarkedExtension p π x) (c : Fin n) :
    ∃ e : Multiplicative ℤ_[p] →* π.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ σ : Γ, ∃ t : π.ker, rdR π s σ (x c) =
        t * e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ := by
  obtain ⟨u, hu, h1, h⟩ := hME c
  refine ⟨u, hu, h1, fun σ => ?_⟩
  obtain ⟨t, ht⟩ := h (s σ)
  refine ⟨t, Subtype.ext ?_⟩
  rw [coe_sectionConj, ht, hs σ]

theorem sectionConj_hodgeTate [IsTopologicalGroup E] (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hs : ∀ σ, π (s σ) = σ)
    (hsc : Continuous s) (hs1 : s 1 = 1) (hW : KernelHomologyHodgeTateZeroOne p π) : AbsoluteGrothendieck.CrossedProductExtension.L0.HomologyIsHodgeTate (G1 := Γ) (rdR π s) := by
  intro V hV φ hφ
  refine Submodule.span_mono ?_ (hW V hV φ hφ)
  rintro ψ ⟨hψ, k, U, -, hUo, hU⟩
  have hO : IsOpen {σ : Γ | s σ ∈ U} := hUo.preimage hsc
  have hV' : IsOpen (Subtype.val '' {σ : Γ | s σ ∈ U}) :=
    hΓ.isOpenEmbedding_subtypeVal.isOpenMap _ hO
  have h1 : (1 : Γ) ∈ {σ : Γ | s σ ∈ U} := by
    show s 1 ∈ U
    rw [hs1]
    exact U.one_mem
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV' ⟨1, h1, rfl⟩
  refine ⟨hψ, k, N.toSubgroup, N.isOpen, fun σ hσ u => ?_⟩
  obtain ⟨σ', hσ', e⟩ := hN hσ
  obtain rfl : σ' = σ := Subtype.ext e
  obtain ⟨hy, hψ'⟩ := hU (s σ') hσ' u (rdR π s σ' (u : π.ker)) (coe_sectionConj π s σ' (u : π.ker))
  refine ⟨hy, ?_⟩
  rw [hψ', hs σ']

end
end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
