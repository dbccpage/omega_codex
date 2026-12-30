import Gln.ArtinConjecture.GaloisFields.RealGroups.CapelliOperator.Words
import Gln.ArtinConjecture.GaloisFields.RealGroups.CapelliOperator.MeasureIteration
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchCapelliSobolev
open ArtinGalois.AdelicMeasuresSpectralDensities

def CapMeas : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k))
  (p : InfinitePlace k) (cj : Bool) (u : ℂ), ∃ e : ArtinGalois.Pair.Dat k → ℂ, Measurable e ∧
    ∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = ArtinGalois.AutomorphicHeckeAnalysis.L4.capEig S p cj u

theorem archCap_of_capMeas (hCM : CapMeas) : ArtinGalois.AutomorphicHeckeAnalysis.L4.ArchCap := by
  intro _ hA hC k _ _ r Z hr
  obtain ⟨ja, Ca, hA'⟩ := hA k r Z hr
  obtain ⟨jc, hC'⟩ := hC k r Z hr
  refine ⟨ja + jc, r, Ca, fun l => ⟨Ca * Kw r l, ?_⟩⟩
  intro Sg w L B ν d hU hI hL hLev hB hS hSM
  choose e he using fun q : InfinitePlace k × Bool × ℂ => hCM k r Sg q.1 q.2.1 q.2.2
  have hInH : ∀ (w' : RamanujanSelberg.G k r → ℂ) (B' : ℝ) (p : InfinitePlace k) (cj : Bool) (u : ℂ), Z.InPoincareClosure Sg w' → Lev L w' →
      Z.Sob jc B' w' → Z.InPoincareClosure Sg (RamanujanSelberg.capelli (Jof p cj) u w') :=
    fun w' B' p cj u h1 h2 h3 => (hC' Sg w' L B' p cj u (fun _ => 0) 0 (fun _ => 0) 0 (fun _ => 0) hU h1 hL h2 h3).1
  have hreg : ∀ l' : List (InfinitePlace k × Bool × ℂ), l'.length ≤ l.length →
      Z.InPoincareClosure Sg (capWd l' w) ∧ Lev L (capWd l' w) ∧ Z.Sob (ja + jc) (Kw r l' * B) (capWd l' w) := by
    intro l' hl'
    refine iter Z Sg L jc hInH l' (ja + jc) w B (by omega) hB hI hLev (sobolev_mono Z ?_ le_rfl hS)
    have := Nat.mul_le_mul_left r hl'
    omega
  have hKB : ∀ l' : List (InfinitePlace k × Bool × ℂ), 0 ≤ Kw r l' * B :=
    fun l' => mul_nonneg (by linarith [one_le_Kw (r := r) l']) hB
  have hSMex : ∀ l' : List (InfinitePlace k × Bool × ℂ), l'.length ≤ l.length → ∃ ν' d',
      Z.IsWhittakerSpectralMeasure Sg (capWd l' w) ν' d' ∧ ν' Set.univ ≤ ENNReal.ofReal (Ca * L ^ Ca * (Kw r l' * B)) := by
    intro l' hl'
    obtain ⟨h1, h2, h3⟩ := hreg l' hl'
    exact (hA' Sg (capWd l' w) L (Kw r l' * B) hU h1 hL h2 (hKB l') (sobolev_mono Z (by omega) le_rfl h3)).1
  obtain ⟨νl, dl, hSMl, hmass⟩ := hSMex l le_rfl
  have hid := iterM (P := fun l' ν' d' => Z.IsWhittakerSpectralMeasure Sg (capWd l' w) ν' d') e (fun q => (he q).1)
    (fun l' => l'.length ≤ l.length) (fun q l' h => by simp at h; omega)
    (fun l' hl' => by obtain ⟨ν', d', h, -⟩ := hSMex l' hl'; exact ⟨ν', d', h⟩)
    (fun ν1 d1 ν2 d2 h1 h2 F hF hFb =>
      (hA' Sg w L B hU hI hL hLev hB (sobolev_mono Z (by omega) le_rfl hS)).2 ν1 d1 ν2 d2 h1 h2 F hF hFb)
    (fun q l' ν1 d1 ν2 d2 hadm h1 h2 F hF hFb hFe => by
      have hl' : l'.length ≤ l.length := by simp at hadm; omega
      obtain ⟨i1, i2, i3⟩ := hreg l' hl'
      exact (hC' Sg (capWd l' w) L (Kw r l' * B) q.1 q.2.1 q.2.2 (e q) ν1 d1 ν2 d2 hU i1 hL i2
        (sobolev_mono Z (by omega) le_rfl i3)).2 (he q).1 (fun S x hx => (he q).2 S x hx) h1 h2 F hF hFb hFe)
    l le_rfl ν d νl dl hSM hSMl
  have := hSM.1
  have := hSMl.1
  refine ⟨fun x => ENNReal.ofReal ‖(l.map fun q => e q x).prod‖, (meas_prod e (fun q => (he q).1) l).norm.ennreal_ofReal,
    Filter.Eventually.of_forall fun x _ S hX => le_of_eq ?_, ?_⟩
  · congr 2
    unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.capelliEigenvalueProduct
    congr 1
    apply List.map_congr_left
    intro q _
    exact ((he q).2 S x hX).symm
  · refine (dual ν νl d dl _ _ hSM.2.1 hSM.2.2.1 hSMl.2.2.1 (meas_prod e (fun q => (he q).1) l)
      (measurable_list_prod_add_norm e (fun q => (he q).1) l) (fun x => norm_prod_le e x l) hid).trans (hmass.trans (le_of_eq ?_))
    congr 1
    ring

end ArtinGaloisProofs.ArchCapelliSobolev
