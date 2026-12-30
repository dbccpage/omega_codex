import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.UntwistedProduct
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem fin_clause {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hLoc : ArtinGalois.DeligneLocalConstants.Loc)
    (hMain : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hOps : ArtinGalois.E.OpsEx) (hWD : ArtinGalois.EL.WDa) (hHk : ArtinGalois.HeckeCharacterApproximation.HeckeCharApproxPrescribedComponents) (φ ψ : Fam F)
    (hSmallSpreadSmallDefect : ArtinGalois.Par.Near φ ψ) (hGam : GamEq ε r φ ψ) (v : RamanujanSelberg.Pl F) (D : LocalCorrespondence.Ms (lf v)) (Φv : (lf v).W)
    (hΦv : LocalCorrespondence.LF.deg Φv = -1) (hdet : ∀ w, ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (χ : (lf v).Kˣ →* ℂˣ) (U U' : WD (lf v) φ.n) (V V' : WD (lf v) ψ.n), Continuous χ →
      ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a (φ.fin v) χ U → U.IsDual U' → ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a (ψ.fin v) χ V → V.IsDual V' →
      ∀ s, U.eps ε Φv D.ψ s * U.WeilDeligneLFactorInv Φv s * V'.WeilDeligneLFactorInv Φv (1 - s) =
        c * (V.eps ε Φv D.ψ s * V.WeilDeligneLFactorInv Φv s * U'.WeilDeligneLFactorInv Φv (1 - s)) := by
  have hn := dim_eq φ ψ hSmallSpreadSmallDefect
  obtain ⟨D0, hD0⟩ := (hLoc.2.2 F).1
  let Φ0 : ∀ u : RamanujanSelberg.Pl F, (lf u).W := fun u => (frob_ex hMain (lf u)).choose
  let Φg : ∀ u : RamanujanSelberg.Pl F, (lf u).W := Function.update Φ0 v Φv
  have hΦg : IsGeometricFrobeniusFamily Φg := fun u => by
    by_cases huv : u = v
    · subst huv; simp only [Φg, Function.update_self]; exact hΦv
    · simp only [Φg, Function.update_of_ne huv]; exact (frob_ex hMain (lf u)).choose_spec
  obtain ⟨B0, hgood⟩ := bad_finite φ ψ hSmallSpreadSmallDefect
  have hgoodT : ∀ u ∉ insert v B0, (φ.fin u).N = 0 ∧ (ψ.fin u).N = 0 ∧ (φ.fin u).tr = (ψ.fin u).tr :=
    fun u hu => hgood u fun h => hu (Finset.mem_insert_of_mem h)
  obtain ⟨φ', hφn, hφd, -, -⟩ := ((hOps a ε r hL F F).1 φ φ).2.1
  obtain ⟨ψ', hψn, hψd, -, -⟩ := ((hOps a ε r hL F F).1 ψ ψ).2.1
  have hP : Ent (UntwistedLocalFactorProduct ε φ ψ ψ' Φg D0 ((insert v B0).erase v)) :=
    ent_mul (ent_prod _ _ fun u _ => entire_XF hL hLoc.2.1 (D0 u) _ _ (Φg u) (hΦg u))
      (ent_prod _ _ fun w _ => entire_infiniteComparisonFactor φ ψ _ _ w)
  have hQ : Ent (UntwistedLocalFactorProduct ε ψ φ φ' Φg D0 ((insert v B0).erase v)) :=
    ent_mul (ent_prod _ _ fun u _ => entire_XF hL hLoc.2.1 (D0 u) _ _ (Φg u) (hΦg u))
      (ent_prod _ _ fun w _ => entire_infiniteComparisonFactor ψ φ _ _ w)
  obtain ⟨s0, hs0⟩ := (ent_mul hP hQ).2
  have hP0 := left_ne_zero_of_mul hs0
  have hQ0 := right_ne_zero_of_mul hs0
  refine ⟨_, div_ne_zero hQ0 hP0, fun χ U U' V V' hχ hU hU' hV hV' s => ?_⟩
  obtain ⟨hUN, hUρ⟩ := hU
  obtain ⟨hVN, hVρ⟩ := hV
  have hΦgv : Φg v = Φv := by simp only [Φg, Function.update_self]
  have M : ∀ s, FiniteComparisonFactor ε U V' Φv (D0 v).ψ s = UntwistedLocalFactorProduct ε ψ φ φ' Φg D0 ((insert v B0).erase v) s0 /
      UntwistedLocalFactorProduct ε φ ψ ψ' Φg D0 ((insert v B0).erase v) s0 * FiniteComparisonFactor ε V U' Φv (D0 v).ψ s := by
    rw [← hΦgv]
    by_cases hn0 : φ.n = 0
    · have hψ0 : ψ.n = 0 := hn ▸ hn0
      exact fin_core hL hLoc.2.1 hOps hWD hHk φ ψ hGam D0 hD0 Φg hΦg (insert v B0) hgoodT v
        (Finset.mem_insert_self v B0) φ' ψ' hφn hφd hψn hψd U U' V V' hU' hV' 1 continuous_const 1 one_pos
        (fun w => by simp) (fun w => mat_zero_ext hn0 _ _) hUN (fun w => mat_zero_ext hψ0 _ _) hVN s0 hP0
    · have hun : ∀ w : (lf v).W, LocalCorrespondence.LF.deg w = 0 → ‖(χ (a (lf v) w) : ℂ)‖ = 1 := fun w hw => by
        have h1 := norm_det_eq_one_of_deg_eq_zero U w hw
        have h2 := norm_det_eq_one_of_deg_eq_zero (φ.fin v) w hw
        rw [hUρ w, Matrix.det_smul, Fintype.card_fin, norm_mul, h2, mul_one, norm_pow] at h1
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).1 h1
      exact fin_core hL hLoc.2.1 hOps hWD hHk φ ψ hGam D0 hD0 Φg hΦg (insert v B0) hgoodT v
        (Finset.mem_insert_self v B0) φ' ψ' hφn hφd hψn hψd U U' V V' hU' hV' χ hχ _
        (norm_pos_iff.2 (χ (a (lf v) Φv)).ne_zero) (norm_chi_deg a χ hun Φv hΦv) hUρ hUN hVρ hVN s0 hP0
  obtain ⟨b, -, hb⟩ := hLoc.1 a ε r hL (lf v) (D0 v) D
  obtain ⟨wb, hwb⟩ := (hL.1 (lf v)).1 b
  have hbU := hb wb φ.n U Φv s hwb hΦv
  have hbV := hb wb ψ.n V Φv s hwb hΦv
  have hdv : (U.ρ wb).det = (V.ρ wb).det := by
    rw [hUρ wb, hVρ wb, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Fintype.card_fin, hdet wb]
    have e : ((χ (a (lf v) wb) : ℂ)) ^ φ.n = (χ (a (lf v) wb) : ℂ) ^ ψ.n := by rw [hn]
    rw [e]
  have hcast : (φ.n : ℂ) = (ψ.n : ℂ) := by exact_mod_cast hn
  rw [hbU, hbV, ← hdv, ← hcast]
  have hm := M s
  simp only [FiniteComparisonFactor] at hm
  linear_combination (U.ρ wb).det * ((lf v).q : ℂ) ^ ((LocalCorrespondence.LF.deg wb : ℂ) * (φ.n : ℂ) * (s - 1 / 2)) * hm

end ArtinGaloisProofs.LocalFactorComparisonTwist
