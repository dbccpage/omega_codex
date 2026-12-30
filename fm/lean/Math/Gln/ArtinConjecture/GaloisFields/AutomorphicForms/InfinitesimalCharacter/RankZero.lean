import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.InfinitesimalCharacterParameters
variable {F : Type} [Field F] [NumberField F]

theorem g0_sub (x y : RamanujanSelberg.G F 0) : x = y := Units.ext (Matrix.ext fun i => i.elim0)

theorem infinitesimalCharacter_rank_zero (τ : F →+* ℂ) (φ : RamanujanSelberg.G F 0 → ℂ) : RamanujanSelberg.HasInfinitesimalCharacter τ φ 0 := by
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin 0) 𝕜 →* RamanujanSelberg.G F 0), RamanujanSelberg.InfAt j φ 0 := by
    intro 𝕜 _ j
    refine ⟨rfl, fun g => ⟨fun _ => φ g, contDiffOn_const, fun h => by rw [g0_sub (g * j h) g]⟩, fun u g => ?_⟩
    simp [RamanujanSelberg.capelli]
  exact ⟨fun e => key _, fun e _ _ => key _⟩

theorem self_mem_span_rank_zero (φ : RamanujanSelberg.G F 0 → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hs, hc, Filter.Eventually.of_forall fun _ _ h => h⟩

theorem realParameter_eq_zero_rank_zero (w : InfinitePlace F) (hw : w.IsReal) (φ : RamanujanSelberg.G F 0 → ℂ) (P : Multiset (SymmetricPowerDeduction.RI × ℝ))
    (hP : ArtinGalois.Aut.HasRealLocalParameter w hw φ P) : P = 0 := by
  unfold ArtinGalois.Aut.HasRealLocalParameter AutomorphicRepresentationsGL.HasRealParameter at hP
  obtain ⟨β, a, ε, hd, -, rfl, -⟩ := hP
  have : IsEmpty (Fin β.r) := ⟨fun i => by
    have h1 := hd i
    have h2 : Fintype.card (β.B i) = 0 := Fintype.card_eq_zero
    have h3 : 0 < (a i).1.dim := by unfold SymmetricPowerDeduction.RI.dim; cases (a i).1 <;> simp
    omega⟩
  simp [Finset.univ_eq_empty]

theorem complexParameter_eq_zero_rank_zero (w : InfinitePlace F) (hw : w.IsComplex) (φ : RamanujanSelberg.G F 0 → ℂ) (P : Multiset (ℤ × ℂ))
    (hP : ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) : P = 0 := by
  unfold ArtinGalois.Aut.HasComplexLocalParameter AutomorphicRepresentationsGL.HasComplexParameter at hP
  obtain ⟨a, -, rfl, -⟩ := hP
  simp

end ArtinGaloisProofs.InfinitesimalCharacterParameters
