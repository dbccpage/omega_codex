import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.HeckeCharacterComponent
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD lf)
open Matrix

section Lemmas₂
variable {x : LocalCorrespondence.LF}
theorem inverse_lFactor_weilDeligneCast {n n' : ℕ} (h : n' = n) (V : WD x n') (Φ : x.W) (s : ℂ) :
    (weilDeligneCast h V).WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s := by subst h; rfl
theorem weilDeligneCast_inv {n n' : ℕ} (h : n' = n) (V : WD x n') : (weilDeligneCast h V).inv = ⊥ ↔ V.inv = ⊥ := by subst h; rfl
theorem dual_cast {n n' : ℕ} (h : n = n') (V : WD x n) (Vd : WD x n') (hd : (h ▸ V : WD x n').IsDual Vd) :
    V.IsDual (weilDeligneCast h.symm Vd) := by subst h; exact hd
theorem isTen_cast_l {n n' m l : ℕ} (h : n = n') (c : WD x n) (V : WD x m) (T : WD x l) (hT : c.IsTensorProductWD V T) :
    (weilDeligneCast h c).IsTensorProductWD V T := by subst h; exact hT
theorem isTen_cast_r {n m m' l : ℕ} (h : m = m') (V : WD x n) (c : WD x m) (T : WD x l) (hT : V.IsTensorProductWD c T) :
    V.IsTensorProductWD (weilDeligneCast h c) T := by subst h; exact hT
theorem inverse_lFactor_twist_weilDeligneCast {n n' : ℕ} (h : n' = n) (V : WD x n') (c : WD x 1) (Φ : x.W) (s : ℂ) :
    (weilDeligneTwistByChar (weilDeligneCast h V) c).WeilDeligneLFactorInv Φ s = (weilDeligneTwistByChar V c).WeilDeligneLFactorInv Φ s := by subst h; rfl
theorem iso_cast {n n' : ℕ} (h : n = n') {V : WD x n} {U : WD x n'} (hI : (h ▸ V : WD x n').Iso U) :
    V.Iso (weilDeligneCast h.symm U) := by subst h; exact hI

theorem nrm_char (hWDb : ArtinGalois.EL.WDb) (s : ℂ) : ∃ c : WD x 1, ∀ w, ch c w = LocalCorrespondence.LF.nrm s w := by
  have hne : ∀ w, LocalCorrespondence.LF.nrm (x := x) s w ≠ 0 := fun w => by
    unfold LocalCorrespondence.LF.nrm; exact Complex.cpow_ne_zero_iff.mpr (Or.inl q_ne_zero)
  let μ : x.W →* ℂˣ :=
    { toFun := fun w => Units.mk0 (LocalCorrespondence.LF.nrm s w) (hne w)
      map_one' := by
        ext
        have : LocalCorrespondence.LF.deg (1 : x.W) = 0 := by rw [deg_eq, map_one]; rfl
        simp [LocalCorrespondence.LF.nrm, this]
      map_mul' := by
        intro a b; ext
        simp only [Units.val_mk0, Units.val_mul, LocalCorrespondence.LF.nrm, deg_mul]
        push_cast; rw [add_mul, Complex.cpow_add _ _ q_ne_zero] }
  have hopen : IsOpen {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} := by
    have : {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} = Set.univ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hw : LocalCorrespondence.LF.deg w = 0
      · left; ext; simp [μ, LocalCorrespondence.LF.nrm, hw]
      · right; exact hw
    rw [this]; exact isOpen_univ
  obtain ⟨c, -, hc⟩ := (hWDb x).1 μ hopen
  exact ⟨c, fun w => by rw [← trace_eq_rank_one_character, hc]; rfl⟩
end Lemmas₂

section FamilyLemmas
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs

theorem near_symm {F : Type} [Field F] [NumberField F] {φ ψ : Fam F} (h : ArtinGalois.Par.Near φ ψ) : ArtinGalois.Par.Near ψ φ :=
  h.mono fun v hv => hv.symm

theorem lSeries_congr_of_local_factors {F : Type} [Field F] [NumberField F] (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (S : Finset (RamanujanSelberg.Pl F))
    (φ ψ : Fam F) (Λ : ℂ → ℂ) (h : ∀ v s, (φ.fin v).WeilDeligneLFactorInv (Φ v) s = (ψ.fin v).WeilDeligneLFactorInv (Φ v) s) (hφ : IsPartialLFunction₃ Φ S φ Λ) :
    IsPartialLFunction₃ Φ S ψ Λ := by
  obtain ⟨x₀, hx⟩ := hφ
  refine ⟨x₀, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hx s hs
  refine ⟨?_, h2⟩
  convert h1 using 2 with v
  rw [h v.1 s]

theorem invLFactorInfinite_congr {F : Type} [Field F] [NumberField F] (φ ψ : Fam F) (hre : φ.re = ψ.re) (hco : φ.co = ψ.co) :
    invLFactorInfinite φ = invLFactorInfinite ψ ∧ epsilonInfinite φ = epsilonInfinite ψ := by
  constructor
  · funext s; unfold invLFactorInfinite; simp only [hre, hco]
  · unfold epsilonInfinite; simp only [hre, hco]

theorem nice_transfer {ε : LocalCorrespondence.EpsilonFactorFunction} {F : Type} [Field F] [NumberField F] (ζ ζ' : Fam F)
    (hre : ζ.re = ζ'.re) (hco : ζ.co = ζ'.co)
    (hloc : ∀ (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (ζd ζ'd : Fam F), StdPsi D → IsGeometricFrobeniusFamily Φ →
      Dual ζ ζd → Dual ζ' ζ'd → ∀ v s, (ζ.fin v).WeilDeligneLFactorInv (Φ v) s = (ζ'.fin v).WeilDeligneLFactorInv (Φ v) s ∧
        (ζ.fin v).eps ε (Φ v) (D v).ψ s = (ζ'.fin v).eps ε (Φ v) (D v).ψ s ∧
        (ζd.fin v).WeilDeligneLFactorInv (Φ v) s = (ζ'd.fin v).WeilDeligneLFactorInv (Φ v) s)
    (hdual : ∃ ζ'd, Dual ζ' ζ'd) (hN : Nice ε ζ') : Nice ε ζ := by
  intro D Φ ζd hD hΦ hζd
  obtain ⟨ζ'd, hζ'd⟩ := hdual
  obtain ⟨Λ, Λ', hΛ, hΛ', hb, hb', hls, hls', hfe⟩ := hN D Φ ζ'd hD hΦ hζ'd
  have hl := hloc D Φ ζd ζ'd hD hΦ hζd hζ'd
  obtain ⟨h1', -, hrd', hcd'⟩ := id hζ'd
  obtain ⟨-, -, hrd, hcd⟩ := id hζd
  have hIz := invLFactorInfinite_congr ζ ζ' hre hco
  have hred : ζd.re = ζ'd.re := by funext w hw; rw [hrd, hrd', hre]
  have hcod : ζd.co = ζ'd.co := by funext w hw; rw [hcd, hcd', hco]
  have hIzd := invLFactorInfinite_congr ζd ζ'd hred hcod
  refine ⟨Λ, Λ', hΛ, hΛ', hb, hb', ?_, ?_, fun s => ?_⟩
  · rw [hIz.1]; exact lSeries_congr_of_local_factors Φ ∅ ζ' ζ _ (fun v s => (hl v s).1.symm) hls
  · rw [hIzd.1]; exact lSeries_congr_of_local_factors Φ ∅ ζ'd ζd _ (fun v s => (hl v s).2.2.symm) hls'
  · rw [hfe s, hIz.2]
    congr 2
    exact finprod_congr fun v => ((hl v s).2.1).symm
end FamilyLemmas
