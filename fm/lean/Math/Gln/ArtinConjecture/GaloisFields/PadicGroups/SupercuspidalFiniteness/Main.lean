import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalFiniteness.BoundedConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.FixedVector
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFinitenessMain
open DworkFamily.St ArtinGalois.FieldTowers

theorem main (hpre : ArtinGalois.AutomorphicHeckeAnalysis.MemK2.Pre) (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (n : ℕ)
    (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sf) : ∃ (M : ℕ) (τ : Fin M → LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)),
    (∀ j, ∃ (e : ℕ) (t : Tw.Dat) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ),
      Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ ∧ ArtinGalois.Aut.Loc w φ (τ j)) ∧
    ∀ (e : ℕ) (t : Tw.Dat) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ),
      Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1), ArtinGalois.Aut.Loc w φ σ →
      ∃ (j : Fin M) (χ : (LocalCorrespondence.lf w).Kˣ →* ℂˣ), ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ ∧ (τ j).IsDetCharacterTwist χ σ := by
  obtain ⟨-, tr, -, -, -, hsl, -, -, hsp, hfin⟩ := hpre
  let Comp : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1) → Prop := fun σ => ∃ (e : ℕ) (t : Tw.Dat) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (hφ : RamanujanSelberg.IsCuspForm φ), Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ ∧ ArtinGalois.Aut.Loc w φ σ
  have step : ∀ σ, Comp σ → ∃ σ0, Comp σ0 ∧ Good Tw.e₀ (2 * n + 1) σ0 ∧ σ0.Iso σ := by
    rintro σ ⟨e, t, φ, hφ, hm, hl⟩
    obtain ⟨σ0, hl0, hsc⟩ := (hm.2.2.2.2 w hw).2
    refine ⟨σ0, ⟨e, t, φ, hφ, hm, hl0⟩, ⟨hsc, ⟨_, ArtinGaloisProofs.FamilyCount.isCentralCharacter_local_component _ w σ0 hl0⟩,
      ArtinGaloisProofs.a12_wt.fixed_ne' hsp hsl hm w hw σ0 hl0⟩, ?_⟩
    exact ArtinGaloisProofs.FamilyCount.comp_uniq tr _ (ArtinGaloisProofs.FamilyCount.member_sph hm) w hl0 hl
  obtain ⟨B, hB⟩ := bound hfin (LocalCorrespondence.lf w) (2 * n + 1) Tw.e₀ (Nat.succ_pos _)
  let P : ℕ → Prop := fun m => ∃ τ : Fin m → LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1),
    (∀ i, Comp (τ i) ∧ Good Tw.e₀ (2 * n + 1) (τ i)) ∧ ∀ i j, ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (τ i) (τ j) → i = j
  have hP : ∀ m, P m → m ≤ B := fun m ⟨τ, hτ, hs⟩ => hB m τ (fun i => (hτ i).2) hs
  have hP0 : P 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨τ, hτ, hsep⟩ : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le B) hP0
  refine ⟨Nat.findGreatest P B, τ, fun j => (hτ j).1, fun e t φ hφ hm σ hl => ?_⟩
  obtain ⟨σ0, hc0, hg0, hi0⟩ := step σ ⟨e, t, φ, hφ, hm, hl⟩
  have hex : ∃ j, ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (τ j) σ0 := by
    by_contra hno
    push Not at hno
    have hPs : P (Nat.findGreatest P B + 1) := by
      refine ⟨Fin.cons σ0 τ, fun i => ?_, fun i j h => ?_⟩
      · cases i using Fin.cases with
        | zero => simpa using ⟨hc0, hg0⟩
        | succ i => simpa using hτ i
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd (ArtinGaloisProofs.FamilyCount.unrTw_symm h) (hno j)
        | succ i =>
          cases j using Fin.cases with
          | zero => simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h (hno i)
          | succ j => simp only [Fin.cons_succ] at h; rw [hsep i j h]
    have h1 := Nat.le_findGreatest (hP _ hPs) hPs
    omega
  obtain ⟨j, hj⟩ := hex
  obtain ⟨χ, hχ, htw⟩ := ArtinGaloisProofs.FamilyCount.unrTw_trans hj (ArtinGaloisProofs.FamilyCount.unrTw_of_iso hi0)
  exact ⟨j, χ, unrC_of_unr1 hχ, htw⟩

end ArtinGaloisProofs.SupercuspidalFinitenessMain

theorem ArtinGalois.AutomorphicHeckeAnalysis.MemK2.finiteSupercuspidalList_holds : ArtinGalois.AutomorphicHeckeAnalysis.MemK2.FiniteSupercuspidalList := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.MemK2.FiniteSupercuspidalList
  intro hpre k _ _ _ Tw n _ w hw
  exact ArtinGaloisProofs.SupercuspidalFinitenessMain.main hpre k Tw n w hw
