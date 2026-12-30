import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.ConjugationAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.OpenSubgroupDefs

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem Ext_conj_section (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (s : G3 →* E) (hsc : Continuous s) (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) {n : ℕ}
    (x : Fin n → π.ker) (hME : IsMarkedExtension p π x) :
    AbsoluteGrothendieck.L0.Ext p (MulAut.conjNormal.comp s : G3 →* MulAut π.ker)
      ((MulAut.conjNormal.comp s : G3 →* MulAut π.ker).comp (inertiaInclusion p G3)) x := by
  have hv : ∀ σ (v : π.ker), (((MulAut.conjNormal.comp s : G3 →* MulAut π.ker) σ v : π.ker) : E) =
      s σ * v * (s σ)⁻¹ := fun σ v => MulAut.conjNormal_apply _ _
  refine ⟨hG3, ?_, fun τ => Iff.rfl, fun τ σ h => ?_, fun c => ?_⟩
  · refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun q : G3 × π.ker => (MulAut.conjNormal.comp s : G3 →* MulAut π.ker) q.1 q.2) =
        fun q => s q.1 * (q.2 : E) * (s q.1)⁻¹ := by
      funext q; exact hv q.1 q.2
    rw [this]
    exact ((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
      (hsc.comp continuous_fst).inv
  · have : σ = inertiaInclusion p G3 τ := Subtype.ext h
    subst this
    rfl
  · obtain ⟨u, hu, hu1, hconj⟩ := hME c
    refine ⟨u, hu, hu1, fun σ => ?_⟩
    obtain ⟨t, ht⟩ := hconj (s σ)
    refine ⟨t, Subtype.ext ?_⟩
    rw [hv, ht, hs σ]

theorem HT1_conj_section (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (s : G3 →* E) (hsc : Continuous s) (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) (hWE : KernelHomologyHodgeTateZeroOne p π) :
    AbsoluteGrothendieck.L0.HasHodgeTateHomology (MulAut.conjNormal.comp s : G3 →* MulAut π.ker) := by
  intro V hV φ hφ
  refine Submodule.span_mono ?_ (hWE V hV φ hφ)
  rintro ψ ⟨hψ, k, U, -, hUo, hU⟩
  refine ⟨hψ, k, (U.comap s).map G3.subtype, ?_, fun σ hσ u => ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_comap]
    exact hG3.isOpenMap_subtype_val _ (hUo.preimage hsc)
  · obtain ⟨σ', hσ', e⟩ := Subgroup.mem_map.1 hσ
    have h' : σ' = σ := Subtype.ext e
    subst h'
    obtain ⟨hy, e2⟩ := hU (s σ') hσ' u ((MulAut.conjNormal.comp s : G3 →* MulAut π.ker) σ' (u : π.ker))
      (MulAut.conjNormal_apply _ _)
    refine ⟨hy, ?_⟩
    rw [e2, hs σ']

theorem NS1_conj_section [CompactSpace E] (π : E →* Γ) (hπ : Continuous π) (G3 : Subgroup (padicAbsGaloisGroup p))
    (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (s : G3 →* E) (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ)
    {n : ℕ} (x : Fin n → π.ker) (hNS : NoStableNoncuspidalClassInExtension p π x) :
    AbsoluteGrothendieck.L0.NoStableNoncuspidalProcyclic p (MulAut.conjNormal.comp s : G3 →* MulAut π.ker) x := by
  rintro c hc hcx ⟨H, hHo, hH⟩
  exact hNS c hc hcx (exists_finset_conjCyc_of_conj p π hπ G3 hG3 s hs H hHo c hH)
end

end
end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
