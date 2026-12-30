import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.NicenessTransfer
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD lf)
open Matrix

section famin
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs

def LocalGammaFactorComparison (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) {x : LocalCorrespondence.LF} {n1 n2 : ℕ} (V1 : WD x n1) (V2 : WD x n2) : Prop :=
  ∀ (D : LocalCorrespondence.Ms x) (Φ : x.W) (χ : x.Kˣ →* ℂˣ) (U U' : WD x n1) (V V' : WD x n2), Continuous χ →
    LocalCorrespondence.LF.deg Φ = -1 → TwBy a V1 χ U → U.IsDual U' → TwBy a V2 χ V → V.IsDual V' →
    ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)

theorem twBy_one (a : LocalCorrespondence.ArtinMapFamily) {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : TwBy a V (1 : x.Kˣ →* ℂˣ) V :=
  ⟨rfl, fun w => by simp⟩

theorem eps_one {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {x : LocalCorrespondence.LF} (hWDd : ∀ (D : LocalCorrespondence.Ms x) (n m : ℕ) (U U' : WD x n) (V V' : WD x m) Φ,
      SmallF U → SmallF V → U.IsDual U' → V.IsDual V' → LocalCorrespondence.LF.deg Φ = -1 →
      (∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) →
      ∀ s, U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s ∧ U'.WeilDeligneLFactorInv Φ s = V'.WeilDeligneLFactorInv Φ s ∧ U.eps ε Φ D.ψ s = V.eps ε Φ D.ψ s)
    {n1 n2 : ℕ} (V1 V1d : WD x n1) (V2 V2d : WD x n2) (hd1 : V1.IsDual V1d) (hd2 : V2.IsDual V2d)
    (hs1 : SmallF V1) (hs2 : SmallF V2) (hγ : LocalGammaFactorComparison a ε V1 V2) (D : LocalCorrespondence.Ms x) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    V1.eps ε Φ D.ψ s = V2.eps ε Φ D.ψ s :=
  (hWDd D n1 n2 V1 V1d V2 V2d Φ hs1 hs2 hd1 hd2 hΦ
    (hγ D Φ 1 V1 V1d V2 V2d (by rw [Units.continuous_iff]; exact ⟨continuous_const, continuous_const⟩) hΦ
      (twBy_one a V1) hd1 (twBy_one a V2) hd2) s).2.2

theorem fam_in {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hWDa : ArtinGalois.EL.WDa) (hWDb : ArtinGalois.EL.WDb)
    {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F)
    (hWDd : ∀ (D : LocalCorrespondence.Ms (lf v)) (n m : ℕ) (U U' : WD (lf v) n) (V V' : WD (lf v) m) Φ,
      SmallF U → SmallF V → U.IsDual U' → V.IsDual V' → LocalCorrespondence.LF.deg Φ = -1 →
      (∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) →
      ∀ s, U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s ∧ U'.WeilDeligneLFactorInv Φ s = V'.WeilDeligneLFactorInv Φ s ∧ U.eps ε Φ D.ψ s = V.eps ε Φ D.ψ s)
    (hsurj : Function.Surjective (a (lf v)))
    (hPsi : ∀ (D D' : LocalCorrespondence.Ms (lf v)), ∃ b : (lf v).Kˣ, (∀ y, D'.ψ y = D.ψ (b * y)) ∧ ∀ (w : (lf v).W) (n : ℕ)
      (V : WD (lf v) n) Φ s, a (lf v) w = b → LocalCorrespondence.LF.deg Φ = -1 →
      V.eps ε Φ D'.ψ s = (V.ρ w).det * ((lf v).q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (s - 1 / 2)) * V.eps ε Φ D.ψ s)
    (φ θ X φ' cη ψ0 ψ0' ζ ζ' θd Xd ζd ζ'd : Fam F) (D0 : LocalCorrespondence.Ms (lf v)) (C M m c : ℕ)
    (hψ0 : IsTensorFamily₃ φ θ ψ0) (hψ0' : IsTensorFamily₃ φ X ψ0') (hn : θ.n = X.n) (hφ' : IsTensorFamily₃ φ cη φ') (hζ : IsTensorFamily₃ θ φ' ζ) (hζ' : IsTensorFamily₃ X φ' ζ')
    (hζd : Dual ζ ζd) (hζ'd : Dual ζ' ζ'd) (hθd : Dual θ θd) (hXd : Dual X Xd)
    (hTC : ∀ (k l : ℕ) (W : WD (lf v) k) (U : WD (lf v) l), k ≤ m → CondLe ε D0 W c → (φ.fin v).IsTensorProductWD W U →
      CondLe ε D0 U C)
    (hSt : ∀ (V V' U U' : WD (lf v) ψ0.n) (χ : (lf v).Kˣ →* ℂˣ) (Φ : (lf v).W), CondLe ε D0 V C → CondLe ε D0 V' C →
      (∀ w, (V.ρ w).det = (V'.ρ w).det) → Continuous χ →
      (∃ u : (lf v).Kˣ, ‖(u : (lf v).K) - 1‖ ≤ ((lf v).q : ℝ) ^ (-(M : ℤ)) ∧ χ u ≠ 1) →
      TwBy a V χ U → TwBy a V' χ U' → LocalCorrespondence.LF.deg Φ = -1 →
      ∀ s, U.WeilDeligneLFactorInv Φ s = 1 ∧ U'.WeilDeligneLFactorInv Φ s = 1 ∧ U.eps ε Φ D0.ψ s = U'.eps ε Φ D0.ψ s)
    (hθm : θ.n ≤ m) (hCθ : CondLe ε D0 (θ.fin v) c) (hsθ : SmallF (θ.fin v)) (hsX : SmallF (X.fin v))
    (hdetθ : ∀ w, ((θ.fin v).ρ w).det = ((X.fin v).ρ w).det) (hγ : LocalGammaFactorComparison a ε (θ.fin v) (X.fin v))
    (hcη1 : cη.n = 1) (χ : (lf v).Kˣ →* ℂˣ) (hχc : Continuous χ)
    (hcη : ∀ w, ch (weilDeligneCast hcη1 (cη.fin v)) w = (χ (a (lf v) w) : ℂ))
    (hdeep : ∃ u : (lf v).Kˣ, ‖(u : (lf v).K) - 1‖ ≤ ((lf v).q : ℝ) ^ (-(M : ℤ)) ∧ χ u ≠ 1)
    (D' : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    (ζ.fin v).inv = ⊥ ∧ (ζ'.fin v).inv = ⊥ ∧ ∀ s, (ζ.fin v).WeilDeligneLFactorInv Φ s = (ζ'.fin v).WeilDeligneLFactorInv Φ s ∧
      (ζ.fin v).eps ε Φ D'.ψ s = (ζ'.fin v).eps ε Φ D'.ψ s ∧ (ζd.fin v).WeilDeligneLFactorInv Φ s = (ζ'd.fin v).WeilDeligneLFactorInv Φ s := by
  obtain ⟨hθn, hθdv, -⟩ := hθd
  obtain ⟨hXn, hXdv, -⟩ := hXd
  obtain ⟨hζn, hζdv, -⟩ := hζd
  obtain ⟨hζ'n, hζ'dv, -⟩ := hζ'd
  have hdθ := dual_cast hθn _ _ (hθdv v)
  have hdX := dual_cast hXn _ _ (hXdv v)
  have hCX : CondLe ε D0 (X.fin v) c := condLe_of_eps D0 (θ.fin v) (X.fin v) c
    (fun Φ hΦ s => (eps_one hWDd _ _ _ _ hdθ hdX hsθ hsX hγ D0 Φ hΦ s).symm) hCθ
  have hl0 : ψ0.n = φ.n * θ.n := ((hψ0.1 v).1)
  have hl0' : ψ0'.n = φ.n * X.n := ((hψ0'.1 v).1)
  have hl : ψ0'.n = ψ0.n := by rw [hl0, hl0', hn]
  have hdet : ∀ w, ((ψ0.fin v).ρ w).det = ((ψ0'.fin v).ρ w).det := by
    intro w; rw [det_tensor_eq_pow_mul_pow (hψ0.1 v), det_tensor_eq_pow_mul_pow (hψ0'.1 v), hdetθ, hn]
  let cv := weilDeligneCast hcη1 (cη.fin v)
  have hφ'v : (φ.fin v).IsTensorProductWD cv (φ'.fin v) := isTen_cast_r hcη1 _ _ _ (hφ'.1 v)
  have key := glue_in hWDa (hWDb (lf v)).1 hsurj hPsi D0 C M hSt (ψ0.fin v) (ψ0'.fin v) hl
    (hTC θ.n ψ0.n (θ.fin v) (ψ0.fin v) hθm hCθ (hψ0.1 v))
    (hTC X.n ψ0'.n (X.fin v) (ψ0'.fin v) (hn ▸ hθm) hCX (hψ0'.1 v)) hdet cv χ hχc hcη hdeep
    (ζ.fin v) (weilDeligneCast hζn.symm (ζd.fin v)) (ζ'.fin v) (weilDeligneCast hζ'n.symm (ζ'd.fin v))
    (dual_cast hζn _ _ (hζdv v)) (dual_cast hζ'n _ _ (hζ'dv v))
    (by rw [trace_tensor_eq_mul (hζ.1 v), trace_tensor_eq_mul hφ'v, trace_tensor_eq_mul (hψ0.1 v)]; ring)
    (by rw [trace_tensor_eq_mul (hζ'.1 v), trace_tensor_eq_mul hφ'v, trace_tensor_eq_mul (hψ0'.1 v)]; ring) D' Φ hΦ
  refine ⟨key.1, key.2.1, fun s => ⟨(key.2.2 s).1, (key.2.2 s).2.1, ?_⟩⟩
  have := (key.2.2 s).2.2
  rwa [inverse_lFactor_weilDeligneCast, inverse_lFactor_weilDeligneCast] at this
end famin

section famout
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs

theorem fam_out {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hA : LocalCorrespondence.IsArt a) (hE : LocalCorrespondence.IsEps a ε) (hWDa : ArtinGalois.EL.WDa)
    (hWDb : ArtinGalois.EL.WDb) {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F)
    (hWDd : ∀ (D : LocalCorrespondence.Ms (lf v)) (n m : ℕ) (U U' : WD (lf v) n) (V V' : WD (lf v) m) Φ,
      SmallF U → SmallF V → U.IsDual U' → V.IsDual V' → LocalCorrespondence.LF.deg Φ = -1 →
      (∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) →
      ∀ s, U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s ∧ U'.WeilDeligneLFactorInv Φ s = V'.WeilDeligneLFactorInv Φ s ∧ U.eps ε Φ D.ψ s = V.eps ε Φ D.ψ s)
    (φ θ X φ' cη ζ ζ' θd Xd φ'd ζd ζ'd : Fam F)
    (hunr : (φ.fin v).Unr) (hφ' : IsTensorFamily₃ φ cη φ') (hζ : IsTensorFamily₃ θ φ' ζ) (hζ' : IsTensorFamily₃ X φ' ζ')
    (hθd : Dual θ θd) (hXd : Dual X Xd) (hφ'd : Dual φ' φ'd)
    (hζdT : IsTensorFamily₃ θd φ'd ζd) (hζ'dT : IsTensorFamily₃ Xd φ'd ζ'd)
    (hsθ : SmallF (θ.fin v)) (hsX : SmallF (X.fin v)) (hγ : LocalGammaFactorComparison a ε (θ.fin v) (X.fin v))
    (hcη1 : cη.n = 1) (χ : (lf v).Kˣ →* ℂˣ) (hχc : Continuous χ) (hχu : ∀ y, ‖(χ y : ℂ)‖ = 1)
    (hcη : ∀ w, ch (weilDeligneCast hcη1 (cη.fin v)) w = (χ (a (lf v) w) : ℂ))
    (D' : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    (ζ.fin v).WeilDeligneLFactorInv Φ s = (ζ'.fin v).WeilDeligneLFactorInv Φ s ∧ (ζ.fin v).eps ε Φ D'.ψ s = (ζ'.fin v).eps ε Φ D'.ψ s ∧
      (ζd.fin v).WeilDeligneLFactorInv Φ s = (ζ'd.fin v).WeilDeligneLFactorInv Φ s := by
  obtain ⟨hθn, hθdv, -⟩ := hθd
  obtain ⟨hXn, hXdv, -⟩ := hXd
  obtain ⟨hφ'n, hφ'dv, -⟩ := hφ'd
  have hdθ := dual_cast hθn _ _ (hθdv v)
  have hdX := dual_cast hXn _ _ (hXdv v)
  let cv := weilDeligneCast hcη1 (cη.fin v)
  have hφ'v : (φ.fin v).IsTensorProductWD cv (φ'.fin v) := isTen_cast_r hcη1 _ _ _ (hφ'.1 v)
  obtain ⟨cs, hP, hchar⟩ := unr_decomp hA hWDa hWDb Φ hΦ (φ.fin v) hunr cv χ hχc hχu hcη (φ'.fin v) hφ'v
  have hnrm : ∀ s : ℂ, ∃ c : WD (lf v) 1, c.tr = LocalCorrespondence.LF.nrm s := by
    intro s; obtain ⟨c, hc⟩ := nrm_char hWDb s; exact ⟨c, by rw [trace_eq_rank_one_character]; funext w; exact hc w⟩
  have hcmp : ∀ i s, (weilDeligneTwistByChar (θ.fin v) (cs i)).WeilDeligneLFactorInv Φ s = (weilDeligneTwistByChar (X.fin v) (cs i)).WeilDeligneLFactorInv Φ s ∧
      (weilDeligneTwistByChar (θ.fin v) (cs i)).eps ε Φ D'.ψ s = (weilDeligneTwistByChar (X.fin v) (cs i)).eps ε Φ D'.ψ s ∧
      (weilDeligneTwistByChar (weilDeligneCast hθn.symm (θd.fin v)) (invOne (cs i))).WeilDeligneLFactorInv Φ s =
        (weilDeligneTwistByChar (weilDeligneCast hXn.symm (Xd.fin v)) (invOne (cs i))).WeilDeligneLFactorInv Φ s := by
    intro i s
    obtain ⟨χu, hχuc, hχuu, t, ht⟩ := hchar i
    obtain ⟨cnt, hcnt⟩ := nrm_char (x := lf v) hWDb (-(t : ℂ))
    exact tw_compare D' Φ hΦ (θ.fin v) _ (X.fin v) _ hdθ hdX hsθ hsX
      (fun n m U U' V V' h1 h2 h3 h4 h5 => hWDd D' n m U U' V V' Φ h1 h2 h3 h4 hΦ h5)
      (fun χ' hχ' U U' V V' h1 h2 h3 h4 => hγ D' Φ χ' U U' V V' hχ' hΦ h1 h2 h3 h4)
      (cs i) cnt χu hχuc hχuu t ht hcnt s
  have h1 := loc_out hE D' Φ hnrm (θ.fin v) (X.fin v) cs (φ'.fin v) hP (ζ.fin v) (ζ'.fin v) (hζ.1 v) (hζ'.1 v)
    (fun i s => ⟨(hcmp i s).1, (hcmp i s).2.1⟩) s
  let Pd := weilDeligneCast hφ'n.symm (φ'd.fin v)
  have hPd : (diagonalWeilDeligne fun i => invOne (cs i)).Iso Pd := iso_dual_diag cs (φ'.fin v) Pd hP (dual_cast hφ'n _ _ (hφ'dv v))
  have h2 := loc_out_L Φ (θd.fin v) (Xd.fin v) (fun i => invOne (cs i)) Pd hPd (ζd.fin v) (ζ'd.fin v)
    (isTen_cast_r hφ'n.symm _ _ _ (hζdT.1 v)) (isTen_cast_r hφ'n.symm _ _ _ (hζ'dT.1 v))
    (fun i s => by have := (hcmp i s).2.2; rwa [inverse_lFactor_twist_weilDeligneCast, inverse_lFactor_twist_weilDeligneCast] at this) s
  exact ⟨h1.1, h1.2, h2⟩
end famout
