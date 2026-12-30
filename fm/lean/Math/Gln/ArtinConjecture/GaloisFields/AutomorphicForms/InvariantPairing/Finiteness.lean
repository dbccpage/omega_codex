import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.StrongMultiplicityOne
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs DworkFamily.St

theorem ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs.xPairFin_holds : ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs.XPairFin := by
  intro hB hNr hL k _ _ N Sg F hN0 hA hF
  obtain ⟨Q, c, hc, hf⟩ := hL k N Sg F hN0 hA hF
  let sys : AutomorphicRepresentationsGL.Cusp k (Fin N) → (RamanujanSelberg.Pl k → Multiset ℂ) := fun π w => if w ∈ Sg then 0 else RamanujanSelberg.satR π w
  let P : Set (RamanujanSelberg.Pl k → Multiset ℂ) := sys '' {π | PairsW F π}
  have hfin : P.Finite := by
    by_contra hinf
    obtain ⟨C, c0, hBTZ⟩ := hB k N
    have hI : Infinite P := Set.infinite_coe_iff.mpr hinf
    let emb : ℕ ↪ P := Infinite.natEmbedding P
    let m : ℕ := ⌈c0 * (max Q 1) ^ C⌉₊ + 1
    have hmem : ∀ i : Fin m, ∃ π, PairsW F π ∧ sys π = (emb i : RamanujanSelberg.Pl k → Multiset ℂ) := fun i => (emb i).2
    choose π hπ hsys using hmem
    choose f hfN hfn hfc hfs using fun i => hf (π i) (hπ i)
    have key := hBTZ (max Q 1) m f (le_max_right _ _)
      (fun i => ⟨hfN i, (hfn i).le, (hfc i).trans (le_max_left _ _)⟩) (fun i j hij => by
        have e : sys (π i) = sys (π j) := by
          funext w
          by_cases hw : w ∈ Sg
          · simp [sys, hw]
          · have h := hNr k (f i) (f j) (hfN i) (hfN j) hij w _ _ (hfs i w hw) (hfs j w hw)
            have := Multiset.map_injective (mul_right_injective₀ (hc w)) h
            simp [sys, hw, this]
        rw [hsys i, hsys j] at e
        have := emb.injective (Subtype.ext e)
        exact Fin.ext this)
    have h1 : c0 * (max Q 1) ^ C < (m : ℝ) := by
      have := Nat.le_ceil (c0 * (max Q 1) ^ C)
      simp only [m, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro s hs w hw
    rw [Set.Finite.mem_toFinset] at hs
    obtain ⟨π, hπ, rfl⟩ := hs
    obtain ⟨f, -, hfn, -, hfs⟩ := hf π hπ
    have h := (hfs w hw).1
    rw [Multiset.card_map, hfn] at h
    simpa [sys, hw] using h
  · intro π hπ
    refine ⟨sys π, (Set.Finite.mem_toFinset hfin).2 ⟨π, hπ, rfl⟩, fun w hw => ?_⟩
    simp [sys, hw]
