import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LevelCocycles
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.Splitting

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta ArtinGaloisProofs.RigidityLimitStep
open Filter
noncomputable section

namespace ArtinGaloisProofs.UltrafilterPigeonhole

theorem pigeon {Y : Type} {T : Set Y} (hT : T.Finite) (f : ℕ → Y)
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ T) :
    ∃ y ∈ T, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = y :=
  Ultrafilter.finite_biUnion_mem_iff (s := fun y => {n | f n = y}) hT |>.1
    (h.mono fun n hn => Set.mem_biUnion hn rfl)

end ArtinGaloisProofs.UltrafilterPigeonhole

theorem ArtinGaloisProofs.LevelCocyclesUnramified.pinningOfUnramifiedLevel_holds : ArtinGaloisProofs.LevelCocyclesUnramified.PinningOfUnramifiedLevel := by
  intro hU hL hFin p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hP hOk hFull A _ _ _
    hJet d hd ρ ρ' hρ hρ' η hη hηm hηk X hX Y hY hτ g hg j
  obtain ⟨Xf, iA, iF, a, z, ha, hk, ha1, ha0, hev, hpin⟩ :=
    hL p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hP hOk hFull A hJet d hd ρ ρ' hρ hρ'
      η hη hηm hηk X hX Y hY hτ j
  have hFd : FiniteDimensional ℚ d9.F := ArtinGaloisProofs.SplitUltrafilterReindexing.fdF d11
  have hT := hFin p d9.F Xf a hFd ha
  obtain ⟨w, -, hw⟩ := ArtinGaloisProofs.UltrafilterPigeonhole.pigeon hT z (hev.mono fun n ⟨hz, hc, h0, hzτ, hI⟩ =>
    ⟨hz, hU p d9.F d11.gs (Q n) Xf a (z n) (hOk n).tame hk ha1 ha0 hI hz hc hzτ, h0⟩)
  obtain ⟨x, -, hx⟩ := ArtinGaloisProofs.UltrafilterPigeonhole.pigeon (Set.toFinite (Set.univ : Set Xf)) (fun m => w (g m))
    (Eventually.of_forall fun _ => Set.mem_univ _)
  filter_upwards [hpin g hg, hx] with n hn hxn
  refine hn ?_
  filter_upwards [hw, hx] with m hm hxm
  rw [hm]
  exact hxm.trans hxn.symm
