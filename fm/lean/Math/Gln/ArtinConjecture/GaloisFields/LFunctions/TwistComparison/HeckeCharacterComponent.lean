import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.DimensionTransport
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD lf)
open Matrix

section glue
variable {x : LocalCorrespondence.LF}
theorem glue_in {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hWDa : ArtinGalois.EL.WDa)
    (hWDb1 : ∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} → ∃ c : WD x 1, c.N = 0 ∧ c.tr = fun w => (μ w : ℂ))
    (hsurj : Function.Surjective (a x))
    (hPsi : ∀ (D D' : LocalCorrespondence.Ms x), ∃ b : x.Kˣ, (∀ y, D'.ψ y = D.ψ (b * y)) ∧ ∀ (w : x.W) (n : ℕ) (V : WD x n) Φ s,
      a x w = b → LocalCorrespondence.LF.deg Φ = -1 →
      V.eps ε Φ D'.ψ s = (V.ρ w).det * (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (s - 1 / 2)) * V.eps ε Φ D.ψ s)
    (D0 : LocalCorrespondence.Ms x) (C M : ℕ) {l l' : ℕ}
    (hSt : ∀ (V V' U U' : WD x l) (χ : x.Kˣ →* ℂˣ) (Φ : x.W), ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D0 V C → ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D0 V' C →
      (∀ w, (V.ρ w).det = (V'.ρ w).det) → Continuous χ →
      (∃ u : x.Kˣ, ‖(u : x.K) - 1‖ ≤ (x.q : ℝ) ^ (-(M : ℤ)) ∧ χ u ≠ 1) →
      ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V χ U → ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V' χ U' → LocalCorrespondence.LF.deg Φ = -1 →
      ∀ s, U.WeilDeligneLFactorInv Φ s = 1 ∧ U'.WeilDeligneLFactorInv Φ s = 1 ∧ U.eps ε Φ D0.ψ s = U'.eps ε Φ D0.ψ s)
    (V : WD x l) (V' : WD x l') (hl : l' = l) (hCV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D0 V C) (hCV' : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D0 V' C)
    (hdet : ∀ w, (V.ρ w).det = (V'.ρ w).det)
    (cη : WD x 1) (χ : x.Kˣ →* ℂˣ) (hχc : Continuous χ) (hcη : ∀ w, ch cη w = (χ (a x w) : ℂ))
    (hdeep : ∃ u : x.Kˣ, ‖(u : x.K) - 1‖ ≤ (x.q : ℝ) ^ (-(M : ℤ)) ∧ χ u ≠ 1)
    {l1 l2 : ℕ} (Z Zd : WD x l1) (Z' Z'd : WD x l2) (hZd : Z.IsDual Zd) (hZ'd : Z'.IsDual Z'd)
    (htr : Z.tr = cη.tr * V.tr) (htr' : Z'.tr = cη.tr * V'.tr) (D' : LocalCorrespondence.Ms x) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    Z.inv = ⊥ ∧ Z'.inv = ⊥ ∧ ∀ s, Z.WeilDeligneLFactorInv Φ s = Z'.WeilDeligneLFactorInv Φ s ∧ Z.eps ε Φ D'.ψ s = Z'.eps ε Φ D'.ψ s ∧
      Zd.WeilDeligneLFactorInv Φ s = Z'd.WeilDeligneLFactorInv Φ s := by
  let V'' := weilDeligneCast hl V'
  have hCV'' : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D0 V'' C :=
    condLe_of_eps D0 V' V'' C (fun Φ _ s => weilDeligneCast_eps hl V' ε Φ D0.ψ s) hCV'
  have hdet' : ∀ w, (V.ρ w).det = (V''.ρ w).det := fun w => by rw [weilDeligneCast_det]; exact hdet w
  have hst := hSt V V'' (weilDeligneTwistByChar V cη) (weilDeligneTwistByChar V'' cη) χ Φ hCV hCV'' hdet' hχc hdeep
    (twist_TwBy a V cη χ hcη) (twist_TwBy a V'' cη χ hcη) hΦ
  refine loc_in hWDa hWDb1 hsurj hPsi D0 D' Φ hΦ (weilDeligneTwistByChar V cη) (weilDeligneTwistByChar V'' cη) (fun s => (hst s).1)
    (fun s => (hst s).2.1) (fun s => (hst s).2.2) (fun w => ?_) Z Zd Z' Z'd hZd hZ'd ?_ ?_
  · rw [weilDeligneTwistByChar_rho, weilDeligneTwistByChar_rho, Matrix.det_smul, Matrix.det_smul, hdet']
  · rw [weilDeligneTwistByChar_tr, htr]
  · rw [weilDeligneTwistByChar_tr, htr', weilDeligneCast_tr]
end glue

section fam
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs

theorem deep_bound {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main)
    {F : Type} [Field F] [NumberField F] (φ : Fam F) (S : Finset (RamanujanSelberg.Pl F)) (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (m c : ℕ) :
    ∃ C M : ℕ, (∀ v ∈ S, ∀ (k l : ℕ) (W : WD (lf v) k) (U : WD (lf v) l), k ≤ m → CondLe ε (D v) W c →
        (φ.fin v).IsTensorProductWD W U → CondLe ε (D v) U C) ∧
      (∀ v ∈ S, ∀ k ≤ m, ∀ (V V' U U' : WD (lf v) (φ.n * k)) (χ : (lf v).Kˣ →* ℂˣ) (Φ : (lf v).W),
        CondLe ε (D v) V C → CondLe ε (D v) V' C → (∀ w, (V.ρ w).det = (V'.ρ w).det) → Continuous χ →
        (∃ u : (lf v).Kˣ, ‖(u : (lf v).K) - 1‖ ≤ ((lf v).q : ℝ) ^ (-(M : ℤ)) ∧ χ u ≠ 1) →
        TwBy a V χ U → TwBy a V' χ U' → LocalCorrespondence.LF.deg Φ = -1 →
        ∀ s, U.WeilDeligneLFactorInv Φ s = 1 ∧ U'.WeilDeligneLFactorInv Φ s = 1 ∧ U.eps ε Φ (D v).ψ s = U'.eps ε Φ (D v).ψ s) := by
  have hTC := hM.tensorConductorBound₂ a ε r hL
  choose cf hcf using fun v : RamanujanSelberg.Pl F => hTC (lf v) (D v) φ.n m c (φ.fin v)
  let C := S.sup cf
  have hSt := hM.st a ε r hL
  choose Mf hMf using fun (v : RamanujanSelberg.Pl F) (k : ℕ) => hSt (lf v) (D v) (φ.n * k) C
  let M := S.sup fun v => (Finset.range (m + 1)).sup (Mf v)
  refine ⟨C, M, ?_, ?_⟩
  · intro v hv k l W U hk hW hT
    exact condLe_mono _ _ (Finset.le_sup (f := cf) hv) (hcf v k l W U hk hW hT)
  · intro v hv k hk V V' U U' χ Φ hV hV' hdet hχ hdeep hU hU' hΦ
    have hle : Mf v k ≤ M :=
      le_trans (Finset.le_sup (f := Mf v) (Finset.mem_range.mpr (by omega)))
        (Finset.le_sup (f := fun v => (Finset.range (m + 1)).sup (Mf v)) hv)
    obtain ⟨u, hu1, hu2⟩ := hdeep
    exact hMf v k V V' U U' χ Φ hV hV' hdet hχ ⟨u, deep_mono (le_of_lt q_gt_one) hle hu1, hu2⟩ hU hU' hΦ

theorem eta_char {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main)
    (hR1 : ArtinGalois.EL.R1) {F : Type} [Field F] [NumberField F] (η : RamanujanSelberg.Form F) (hη1 : η.n = 1) (cη : Fam F)
    (hηc : OfForm r η cη) (hφ1 : η.φ 1 ≠ 0) (v : RamanujanSelberg.Pl F) :
    ∃ (h : cη.n = 1) (χ : (lf v).Kˣ →* ℂˣ), Continuous χ ∧ (∀ y, ‖(χ y : ℂ)‖ = 1) ∧
      (∀ y, (χ y : ℂ) = ArtinGalois.EL.loc η v y) ∧ ∀ w, ch (weilDeligneCast h (cη.fin v)) w = (χ (a (lf v) w) : ℂ) := by
  obtain ⟨h', -⟩ := id hηc
  have h : cη.n = 1 := h'.symm.trans hη1
  obtain ⟨-, hmul, hnorm, hcont⟩ := (hR1 F F).1 η v hη1
  have hne : ∀ y, ArtinGalois.EL.loc η v y ≠ 0 := fun y h0 => by have := hnorm y; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h1 : ArtinGalois.EL.loc η v 1 = 1 := by
    have := hmul 1 1; rw [mul_one] at this
    have h2 : ArtinGalois.EL.loc η v 1 * (ArtinGalois.EL.loc η v 1 - 1) = 0 := by rw [mul_sub, ← this]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (hne 1)
    · exact sub_eq_zero.mp h3
  let χ : (lf v).Kˣ →* ℂˣ :=
    { toFun := fun y => Units.mk0 (ArtinGalois.EL.loc η v y) (hne y)
      map_one' := by ext; simp [h1]
      map_mul' := by intro y y'; ext; simp [hmul] }
  have hcomp := (hM.compOne a ε r hL F η cη hη1 hηc).1
  refine ⟨h, χ, ?_, fun y => by simpa [χ] using hnorm y, fun y => rfl, fun w => ?_⟩
  · rw [Units.continuous_iff]
    exact ⟨hcont, hcont.inv₀ hne⟩
  · rw [← det_one_dim h]
    have := hcomp v w 1
    rw [one_mul] at this
    show _ = ArtinGalois.EL.loc η v (a (lf v) w)
    unfold ArtinGalois.EL.loc
    rw [this, mul_div_assoc, div_self hφ1, mul_one]
end fam
