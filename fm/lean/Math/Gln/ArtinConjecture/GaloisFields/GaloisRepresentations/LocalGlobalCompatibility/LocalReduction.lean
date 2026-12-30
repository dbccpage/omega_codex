import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem iso_trans {x : LocalCorrespondence.LF} {n : ℕ} {U V T : WD x n} (h₁ : U.Iso V) (h₂ : V.Iso T) : U.Iso T := by
  obtain ⟨X, hN, hρ⟩ := h₁
  obtain ⟨Y, hN', hρ'⟩ := h₂
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · simp only [Units.val_mul]
    rw [← mul_assoc, hN', mul_assoc, hN, mul_assoc]
  · simp only [Units.val_mul]
    rw [← mul_assoc, hρ', mul_assoc, hρ, mul_assoc]

theorem iso_symm {x : LocalCorrespondence.LF} {n : ℕ} {U V : WD x n} (h : U.Iso V) : V.Iso U := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) hN
    simp only [← mul_assoc, Units.inv_mul, one_mul] at this
    simpa [mul_assoc] using this.symm
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) (hρ w)
    simp only [← mul_assoc, Units.inv_mul, one_mul] at this
    simpa [mul_assoc] using this.symm

theorem ofForm_transfer (hllc : LocalCorrespondence.LLC) {a ε r a' ε' r'} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r')
    {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} {φ : Fam F} (H : OfForm r f φ) : OfForm r' f φ := by
  obtain ⟨hn, π, ψ, hR, ⟨hfin, hinf⟩, hX⟩ := H
  refine ⟨hn, π, ψ, hR, ⟨fun v => ?_, hinf⟩, hX⟩
  obtain ⟨σ, hl, hi⟩ := hfin v
  exact ⟨σ, hl, iso_trans (hllc.2.2.2.2.2.1 a' ε' r' a ε r h' h (lf v) f.n σ) hi⟩

theorem sph_of_ofForm {r : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} {φ : Fam F}
    (H : OfForm r f φ) : Sph f.φ := by
  obtain ⟨_, π, _, hR, _⟩ := H
  exact hR.2.2.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩

theorem n_eq_of_infEq {F : Type} [Field F] [NumberField F] {φ ψ : Fam F} (h : InfEq φ ψ) : φ.n = ψ.n := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  by_cases hw : w.IsReal
  · rw [← φ.dimR w hw, ← ψ.dimR w hw, h.1]
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    rw [← φ.dimC w hc, ← ψ.dimC w hc, h.2]

theorem N_zero_of {x : LocalCorrespondence.LF} (hb : SmallIsoOfTraceEq) {n m : ℕ} (h : n = m) (U : WD x n) (V : WD x m) (hU : SmallF U)
    (hV : SmallF V) (ht : U.tr = V.tr) (hN : V.N = 0) : U.N = 0 := by
  subst h
  obtain ⟨P, hP, -⟩ := hb x n U V hU hV ht
  rw [hN, zero_mul] at hP
  have := congrArg (fun M => (P⁻¹ : GL (Fin n) ℂ).val * M) hP
  simpa [← mul_assoc] using this.symm

def LocEq : Prop := AllL fun _ _ r => ∀ (F : Fld) [NumberField F], CharacterInductionHypothesis F → ∀ (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ)
  (A X : Fam F) (f : RamanujanSelberg.Form F), ArtinRep F ρ → ArtinIrr F ρ → OfArtin F ρ A → OfForm r f X → ArtinGalois.Par.Near X A →
  InfEq X A → ∀ v, (X.fin v).tr = (A.fin v).tr

theorem strongArtinUnderHypothesis_of (hLoc : LocEq) (M : Main) (O : Ops) (MF : MonoFun) (hb : SmallIsoOfTraceEq) (hc : CuspidalAlmostEverywhere) : StrongArtinOfHypothesis := by
  intro F _ hH d n ρ _ hR hI
  obtain ⟨a0, ε0, r0, hL0⟩ := M.llc.2.2.1
  have hAM := MF.2.2 a0 ε0 r0 hL0 F n ρ hR
  obtain ⟨A, hA⟩ := hAM.1
  have hMI := ((hAM.2 A hA).2 hI)
  obtain ⟨f, X, hfX, hNr, hInf⟩ := hc a0 ε0 r0 hL0 F hH A hMI
  refine ⟨f, sph_of_ofForm hfX, fun a ε r hL => ⟨X, ?_, ofForm_transfer M.llc hL0 hL hfX⟩⟩
  have hn : X.n = A.n := n_eq_of_infEq hInf
  have hSA : Small A := (MF.1 a0 ε0 r0 hL0 F A (hAM.2 A hA).1).1
  have hSX : Small X := by
    have hsum : OfSum r0 (single f) X :=
      ((O.1 a0 ε0 r0 hL0 F F).2.2.2.2.2 f X).2 hfX
    refine M.small a0 ε0 r0 hL0 F (single f) X ⟨fun _ => rfl, fun _ => sph_of_ofForm hfX⟩ hsum
  have htr := hLoc a0 ε0 r0 hL0 F hH n ρ A X f hR hI hA hfX hNr hInf
  refine ⟨hn.trans hA.1, fun v i hv => ?_, fun w hw c j hc hj hwj => ?_, fun w hw => ?_⟩
  · obtain ⟨hN0, htrA⟩ := hA.2.1 v i hv
    refine ⟨N_zero_of hb hn _ _ (hSX.1 v) (hSA.1 v) (htr v) hN0, fun w g hg => ?_⟩
    rw [congrFun (htr v) w]
    exact htrA w g hg
  · rw [hInf.1]
    rw [hn.trans hA.1] at *
    exact hA.2.2.1 w hw c j hc hj hwj
  · rw [hInf.2, hA.2.2.2 w hw]
end ArtinGaloisProofs.WeilDeligneLocalComparison
