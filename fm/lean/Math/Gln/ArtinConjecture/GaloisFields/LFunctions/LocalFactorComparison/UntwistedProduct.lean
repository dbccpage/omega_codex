import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.ShiftContinuity
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def UntwistedLocalFactorProduct (ε : LocalCorrespondence.EpsilonFactorFunction) (φ ψ ψ' : Fam F) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v))
    (S : Finset (RamanujanSelberg.Pl F)) (s : ℂ) : ℂ :=
  (∏ u ∈ S, FiniteComparisonFactor ε (φ.fin u) (ψ'.fin u) (Φ u) (D u).ψ s) * ∏ w, InfiniteComparisonFactor φ ψ (fun _ _ => false) (fun _ _ => 0) w s

lemma XF_cast_eq {x : LocalCorrespondence.LF} {n m m' : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (A : WD x n) (B : WD x m) (h : m = m') (Φ : x.W)
    (ψ : AddChar x.K Circle) (s : ℂ) : FiniteComparisonFactor ε A (h ▸ B : WD x m') Φ ψ s = FiniteComparisonFactor ε A B Φ ψ s := by
  subst h; rfl

theorem fin_core {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.DeligneLocalConstants.EpsMono)
    (hOps : ArtinGalois.E.OpsEx) (hWD : ArtinGalois.EL.WDa) (hHk : ArtinGalois.HeckeCharacterApproximation.HeckeCharApproxPrescribedComponents) (φ ψ : Fam F) (hGam : GamEq ε r φ ψ)
    (D0 : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (hD0 : StdPsi D0) (Φg : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (hΦg : IsGeometricFrobeniusFamily Φg)
    (T : Finset (RamanujanSelberg.Pl F)) (hgoodT : ∀ u ∉ T, (φ.fin u).N = 0 ∧ (ψ.fin u).N = 0 ∧ (φ.fin u).tr = (ψ.fin u).tr)
    (v : RamanujanSelberg.Pl F) (hvT : v ∈ T) (φ' ψ' : Fam F) (hφn : φ.n = φ'.n) (hφd : ∀ u, (hφn ▸ φ.fin u : WD (lf u) φ'.n).IsDual (φ'.fin u))
    (hψn : ψ.n = ψ'.n) (hψd : ∀ u, (hψn ▸ ψ.fin u : WD (lf u) ψ'.n).IsDual (ψ'.fin u))
    (U U' : WD (lf v) φ.n) (V V' : WD (lf v) ψ.n) (hU' : U.IsDual U') (hV' : V.IsDual V')
    (χ0 : (lf v).Kˣ →* ℂˣ) (hχ0 : Continuous χ0) (r0 : ℝ) (hr0 : 0 < r0)
    (hnorm : ∀ w : (lf v).W, ‖(χ0 (a (lf v) w) : ℂ)‖ = r0 ^ (-LocalCorrespondence.LF.deg w))
    (hUρ : ∀ w, U.ρ w = (χ0 (a (lf v) w) : ℂ) • (φ.fin v).ρ w) (hUN : U.N = (φ.fin v).N)
    (hVρ : ∀ w, V.ρ w = (χ0 (a (lf v) w) : ℂ) • (ψ.fin v).ρ w) (hVN : V.N = (ψ.fin v).N)
    (s0 : ℂ) (hP0 : UntwistedLocalFactorProduct ε φ ψ ψ' Φg D0 (T.erase v) s0 ≠ 0) :
    ∀ s, FiniteComparisonFactor ε U V' (Φg v) (D0 v).ψ s =
      UntwistedLocalFactorProduct ε ψ φ φ' Φg D0 (T.erase v) s0 / UntwistedLocalFactorProduct ε φ ψ ψ' Φg D0 (T.erase v) s0 * FiniteComparisonFactor ε V U' (Φg v) (D0 v).ψ s := by
  have key : ∀ (τ : ℝ) (s : ℂ), FiniteComparisonFactor ε U V' (Φg v) (D0 v).ψ (s + (Real.log r0 : ℂ) / Complex.log ((lf v).q : ℂ) + τ * I) *
      UntwistedLocalFactorProduct ε φ ψ ψ' Φg D0 (T.erase v) s = FiniteComparisonFactor ε V U' (Φg v) (D0 v).ψ
        (s + (Real.log r0 : ℂ) / Complex.log ((lf v).q : ℂ) + τ * I) * UntwistedLocalFactorProduct ε ψ φ φ' Φg D0 (T.erase v) s := by
    intro τ s
    let A : ∀ u : RamanujanSelberg.Pl F, WD (lf u) φ.n := Function.update (fun u => φ.fin u) v U
    let A' : ∀ u : RamanujanSelberg.Pl F, WD (lf u) φ'.n := Function.update (fun u => φ'.fin u) v (hφn ▸ U')
    let B : ∀ u : RamanujanSelberg.Pl F, WD (lf u) ψ.n := Function.update (fun u => ψ.fin u) v V
    let B' : ∀ u : RamanujanSelberg.Pl F, WD (lf u) ψ'.n := Function.update (fun u => ψ'.fin u) v (hψn ▸ V')
    let μ : ∀ u : RamanujanSelberg.Pl F, (lf u).W → ℂ :=
      Function.update (fun u => fun _ : (lf u).W => (1 : ℂ)) v (fun w => (χ0 (a (lf v) w) : ℂ))
    let ξ : ∀ u : RamanujanSelberg.Pl F, (lf u).Kˣ →* Circle := Function.update (fun u => (1 : (lf u).Kˣ →* Circle)) v (xiT χ0 τ)
    let Z : RamanujanSelberg.Pl F → ℂ → ℂ := Function.update (fun u => fun z : ℂ => Complex.log z / Complex.log ((lf u).q : ℂ)) v
      (fun z => (Complex.log z - Real.log r0) / Complex.log ((lf v).q : ℂ) - τ * I)
    have h := approx_identity hL hM hOps hWD hHk φ ψ hGam D0 hD0 Φg hΦg T hgoodT A A' B B' μ rfl
      (fun u _ w => by
        by_cases huv : u = v
        · subst huv; simp only [A, μ, Function.update_self]; exact hUρ w
        · simp only [A, μ, Function.update_of_ne huv]; exact (one_smul ℂ _).symm)
      (fun u _ => by
        by_cases huv : u = v
        · subst huv; simp only [A, Function.update_self]; exact hUN
        · simp only [A, Function.update_of_ne huv])
      hφn
      (fun u _ => by
        by_cases huv : u = v
        · subst huv; simp only [A, A', Function.update_self]; exact dual_cast hφn U U' hU'
        · simp only [A, A', Function.update_of_ne huv]; exact hφd u)
      rfl
      (fun u _ w => by
        by_cases huv : u = v
        · subst huv; simp only [B, μ, Function.update_self]; exact hVρ w
        · simp only [B, μ, Function.update_of_ne huv]; exact (one_smul ℂ _).symm)
      (fun u _ => by
        by_cases huv : u = v
        · subst huv; simp only [B, Function.update_self]; exact hVN
        · simp only [B, Function.update_of_ne huv])
      hψn
      (fun u _ => by
        by_cases huv : u = v
        · subst huv; simp only [B, B', Function.update_self]; exact dual_cast hψn V V' hV'
        · simp only [B, B', Function.update_of_ne huv]; exact hψd u)
      ξ
      (fun u => by
        by_cases huv : u = v
        · subst huv; simp only [ξ, Function.update_self]; exact continuous_unitaryTwist χ0 hχ0 τ
        · simp only [ξ, Function.update_of_ne huv]; exact continuous_const)
      Z
      (fun u _ z hz w => by
        by_cases huv : u = v
        · subst huv; simp only [ξ, μ, Z, Function.update_self]
          exact unitaryTwist_mul_zpow_eq_mul_normPow a (hL.1 (lf u)).2.1 χ0 r0 hr0 hnorm τ z hz w
        · simp only [ξ, μ, Z, Function.update_of_ne huv]; exact triv_twist a z hz w)
      (fun u _ => by
        by_cases huv : u = v
        · subst huv; simp only [Z, Function.update_self]; exact continuousAt_log_shift_one (lf u) r0 τ
        · simp only [Z, Function.update_of_ne huv]; exact log_div_cont (lf u))
      (fun _ _ => false) (fun _ _ => 0) (fun _ => 0) s
    rw [← Finset.mul_prod_erase T _ hvT, ← Finset.mul_prod_erase T (fun u => FiniteComparisonFactor ε (B u) (A' u) (Φg u) (D0 u).ψ _) hvT] at h
    simp only [A, A', B, B', Z, Function.update_self, XF_cast_eq, Complex.log_one, zero_sub, Complex.ofReal_zero,
      zero_mul, add_zero] at h
    have e1 : ∀ u ∈ T.erase v, FiniteComparisonFactor ε (Function.update (fun u => φ.fin u) v U u)
        (Function.update (fun u => ψ'.fin u) v (hψn ▸ V') u) (Φg u) (D0 u).ψ
        (s - Function.update (fun u => fun z : ℂ => Complex.log z / Complex.log ((lf u).q : ℂ)) v
          (fun z => (Complex.log z - Real.log r0) / Complex.log ((lf v).q : ℂ) - τ * I) u 1) =
        FiniteComparisonFactor ε (φ.fin u) (ψ'.fin u) (Φg u) (D0 u).ψ s := fun u hu => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu), Function.update_of_ne (Finset.ne_of_mem_erase hu),
        Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      simp
    have e2 : ∀ u ∈ T.erase v, FiniteComparisonFactor ε (Function.update (fun u => ψ.fin u) v V u)
        (Function.update (fun u => φ'.fin u) v (hφn ▸ U') u) (Φg u) (D0 u).ψ
        (s - Function.update (fun u => fun z : ℂ => Complex.log z / Complex.log ((lf u).q : ℂ)) v
          (fun z => (Complex.log z - Real.log r0) / Complex.log ((lf v).q : ℂ) - τ * I) u 1) =
        FiniteComparisonFactor ε (ψ.fin u) (φ'.fin u) (Φg u) (D0 u).ψ s := fun u hu => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu), Function.update_of_ne (Finset.ne_of_mem_erase hu),
        Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      simp
    rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2] at h
    simp only [UntwistedLocalFactorProduct]
    have e3 : s - (-(Real.log r0 : ℂ) / Complex.log ((lf v).q : ℂ) - τ * I) =
        s + (Real.log r0 : ℂ) / Complex.log ((lf v).q : ℂ) + τ * I := by ring
    rw [e3] at h
    linear_combination h
  exact const_of_shift _ _ _ _ (entire_XF hL hM (D0 v) U V' (Φg v) (hΦg v)).1
    (entire_XF hL hM (D0 v) V U' (Φg v) (hΦg v)).1 _ key s0 hP0

end ArtinGaloisProofs.LocalFactorComparisonTwist
