import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.TwistReadingStatements
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.TwistedEulerDegrees
open ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Gal Ine)

set_option maxHeartbeats 800000 in
theorem asm (hch : CyclicCharacterIdentification) (hpl : Ppl) (hram : TwistDegreePosOfRamified) (hsym : TwistDegreeConjSymm) : ArtinGaloisProofs.rk5_d.N_ReadTw := by
  unfold ArtinGaloisProofs.rk5_d.N_ReadTw ArtinGaloisProofs.rk5_d.ReadTw
  intro _ hF hS B Δ D₀ 𝓦 hW i' i h n C τ hP k hk Y hYL hYγ hYs j β hβ hSv hInv hD
  obtain ⟨e, he1, he2, he3⟩ := hch hF hS B Δ D₀ 𝓦 hW h n C τ hP k hk Y hYL hYγ hYs
  obtain ⟨hcz, hpz⟩ := hpl hF hS B Δ D₀ 𝓦 hW h n C τ hP k hk Y hYL hYγ hYs j β hβ hSv hInv hD
  choose w w' hw using hpz
  have hD' := fun (z : Place B.p) (hz : Tame z) (hz' : C.TotRam z) =>
    hD (w z hz hz') (w' z hz hz') (hw z hz hz').1.1 (hw z hz hz').1.2.1 (hw z hz hz').1.2.2
  choose _hloc H hHp hHi using hD'
  set eT := (hW.lk i k j).2.eT with heT
  have hid : eT.toRingHom.comp eT.symm.toRingHom = RingHom.id _ := by ext x; simp
  let Hη : Place B.p → (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) → (𝓦.X i k j).T[X] := fun z η =>
    if hz : Tame z ∧ C.TotRam z then (H z hz.1 hz.2 (e η)).map eT.symm.toRingHom else 1
  have hHη : ∀ z (hz : Tame z) (hz' : C.TotRam z) η, Hη z η = (H z hz hz' (e η)).map eT.symm.toRingHom := by
    intro z hz hz' η
    simp only [Hη, dif_pos (And.intro hz hz')]
  have hdeg : ∀ z (hz : Tame z) (hz' : C.TotRam z) η, (Hη z η).natDegree = (H z hz hz' (e η)).natDegree := by
    intro z hz hz' η
    rw [hHη z hz hz' η]
    exact natDegree_map_eq_of_injective eT.symm.injective _
  refine ⟨Hη, fun z hz hz' => ⟨?_, ?_, ?_, ?_⟩⟩
  · apply map_injective eT.toRingHom eT.injective
    rw [Polynomial.map_map]
    have h1 : eT.toRingHom.comp β.b = ((eT.toRingHom.comp β.b).comp (hW.l₀ i' k).eT.symm.toRingHom).comp
        (hW.l₀ i' k).eT.toRingHom := by
      ext x; simp
    rw [h1, ← Polynomial.map_map, (hw z hz hz').2.1, hHp z hz hz']
    have hm := MonoidHom.map_finprod_of_injective (Polynomial.mapRingHom eT.toRingHom).toMonoidHom
      (Polynomial.map_injective _ eT.injective) (fun η => Hη z η)
    rw [show (∏ᶠ η, Hη z η).map eT.toRingHom = ∏ᶠ η, (Hη z η).map eT.toRingHom from hm]
    simp_rw [hHη z hz hz', Polynomial.map_map, hid, Polynomial.map_id]
    exact (finprod_comp_equiv e).symm
  · intro hr
    obtain ⟨η₀, ⟨g, hg⟩, hpos⟩ := hram hF hS B Δ D₀ 𝓦 hW h n C τ hP k hk Y hYL hYγ hYs j β hβ hSv hInv hD
      z hz hz' hr (w z hz hz') (w' z hz hz') (hw z hz hz').1 (hw z hz hz').2.2 (H z hz hz')
      (fun η P hP' => (hHi z hz hz' η).2 P hP')
    refine ⟨e.symm η₀, fun h1 => hg ?_, ?_⟩
    · have := (he3 (e.symm η₀)).2 h1
      simpa using this g
    · rw [hdeg z hz hz', Equiv.apply_symm_apply]
      exact hpos
  · intro η
    obtain ⟨hc1, hc2⟩ := hcz z hz hz'
    rw [hdeg _ hc1 hc2, hdeg z hz hz']
    exact hsym hF hS B Δ D₀ 𝓦 hW h n C τ hP k hk Y hYL hYγ hYs j β hβ hSv hInv hD z hz hz' (w z hz hz')
      (w' z hz hz') (hw z hz hz').1 (hw z hz hz').2.2 (w _ hc1 hc2) (w' _ hc1 hc2) (hw _ hc1 hc2).1
      (hw _ hc1 hc2).2.2 (H z hz hz') (H _ hc1 hc2) (fun η P hP' => (hHi z hz hz' η).2 P hP')
      (fun η P hP' => (hHi _ hc1 hc2 η).2 P hP') (e η) (e η⁻¹) (he2 η)
  · intro η
    rw [hW.eul]
    intro g hg v w₀ η' hzv hl hm
    obtain rfl := (hw z hz hz').2.2 g hg v w₀ hzv hl
    obtain rfl := he1 η η' hm
    rw [hHη z hz hz', Polynomial.map_map, hid, Polynomial.map_id]
    exact (hHi z hz hz' (e η)).1

end ArtinGaloisProofs.TwistedEulerDegrees
