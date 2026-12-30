import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.LimitIdentity
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

lemma frob_ex (hMain : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (x : LocalCorrespondence.LF) : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 := (hMain.llc.2.1.1 x).2.2

lemma log_div_cont (x : LocalCorrespondence.LF) : ContinuousAt (fun z : ℂ => Complex.log z / Complex.log (x.q : ℂ)) 1 :=
  (continuousAt_clog (by simp [Complex.slitPlane])).div_const _

lemma triv_twist {x : LocalCorrespondence.LF} (a : LocalCorrespondence.ArtinMapFamily) (z : ℂ) (hz : ‖z‖ = 1) (w : x.W) :
    (((1 : x.Kˣ →* Circle) (a x w) : Circle) : ℂ) * z ^ (-LocalCorrespondence.LF.deg w) =
      (fun _ => (1 : ℂ)) w * LocalCorrespondence.LF.nrm (-(Complex.log z / Complex.log (x.q : ℂ))) w := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  rw [zpow_nrm z hz0 w]; simp

theorem inf_isolate {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hLoc : ArtinGalois.DeligneLocalConstants.Loc)
    (hMain : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hOps : ArtinGalois.E.OpsEx) (hWD : ArtinGalois.EL.WDa) (hHk : ArtinGalois.HeckeCharacterApproximation.HeckeCharApproxPrescribedComponents) (φ ψ : Fam F)
    (hSmallSpreadSmallDefect : ArtinGalois.Par.Near φ ψ) (hGam : GamEq ε r φ ψ) (w0 : InfinitePlace F)
    (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, InfiniteComparisonFactor φ ψ e k w0 s = c * InfiniteComparisonFactor ψ φ e k w0 s := by
  obtain ⟨D, hD⟩ := (hLoc.2.2 F).1
  let Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W := fun v => (frob_ex hMain (lf v)).choose
  have hΦ : IsGeometricFrobeniusFamily Φ := fun v => (frob_ex hMain (lf v)).choose_spec
  obtain ⟨B0, hgood⟩ := bad_finite φ ψ hSmallSpreadSmallDefect
  obtain ⟨φ', hφn, hφd, -, -⟩ := ((hOps a ε r hL F F).1 φ φ).2.1
  obtain ⟨ψ', hψn, hψd, -, -⟩ := ((hOps a ε r hL F F).1 ψ ψ).2.1
  let P : ℂ → ℂ := fun s => (∏ u ∈ B0, FiniteComparisonFactor ε (φ.fin u) (ψ'.fin u) (Φ u) (D u).ψ s) *
    ∏ w ∈ Finset.univ.erase w0, InfiniteComparisonFactor φ ψ e k w s
  let Q : ℂ → ℂ := fun s => (∏ u ∈ B0, FiniteComparisonFactor ε (ψ.fin u) (φ'.fin u) (Φ u) (D u).ψ s) *
    ∏ w ∈ Finset.univ.erase w0, InfiniteComparisonFactor ψ φ e k w s
  have hP : Ent P := ent_mul (ent_prod _ _ fun u _ => entire_XF hL hLoc.2.1 (D u) _ _ (Φ u) (hΦ u))
    (ent_prod _ _ fun w _ => entire_infiniteComparisonFactor φ ψ e k w)
  have hQ : Ent Q := ent_mul (ent_prod _ _ fun u _ => entire_XF hL hLoc.2.1 (D u) _ _ (Φ u) (hΦ u))
    (ent_prod _ _ fun w _ => entire_infiniteComparisonFactor ψ φ e k w)
  obtain ⟨s0, hs0⟩ := (ent_mul hP hQ).2
  have hP0 : P s0 ≠ 0 := left_ne_zero_of_mul hs0
  have hQ0 : Q s0 ≠ 0 := right_ne_zero_of_mul hs0
  have key : ∀ (τ : ℝ) (s : ℂ), InfiniteComparisonFactor φ ψ e k w0 (s + 0 + τ * I) * P s = InfiniteComparisonFactor ψ φ e k w0 (s + 0 + τ * I) * Q s := by
    intro τ s
    have h := approx_identity hL hLoc.2.1 hOps hWD hHk φ ψ hGam D hD Φ hΦ B0 hgood (fun u => φ.fin u)
      (fun u => φ'.fin u) (fun u => ψ.fin u) (fun u => ψ'.fin u) (fun _ _ => 1) rfl
      (fun u _ w => (one_smul ℂ _).symm) (fun u _ => rfl) hφn (fun u _ => hφd u) rfl
      (fun u _ w => (one_smul ℂ _).symm) (fun u _ => rfl) hψn (fun u _ => hψd u) (fun _ => 1)
      (fun _ => continuous_const) (fun u z => Complex.log z / Complex.log ((lf u).q : ℂ))
      (fun u _ z hz w => triv_twist a z hz w) (fun u _ => log_div_cont (lf u)) e k
      (fun w => if w = w0 then τ else 0) s
    simp only [Complex.log_one, zero_div, sub_zero] at h
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w0),
      ← Finset.mul_prod_erase Finset.univ (fun w => InfiniteComparisonFactor ψ φ e k w _) (Finset.mem_univ w0)] at h
    simp only [↓reduceIte] at h
    have e1 : ∀ (f : InfinitePlace F → ℂ → ℂ), ∏ w ∈ Finset.univ.erase w0,
        f w (s + ((if w = w0 then τ else 0 : ℝ) : ℂ) * I) = ∏ w ∈ Finset.univ.erase w0, f w s := fun f =>
      Finset.prod_congr rfl fun w hw => by rw [if_neg (Finset.ne_of_mem_erase hw)]; simp
    rw [e1, e1] at h
    simp only [P, Q, add_zero]
    linear_combination h
  refine ⟨Q s0 / P s0, div_ne_zero hQ0 hP0, ?_⟩
  exact const_of_shift _ _ P Q (entire_infiniteComparisonFactor φ ψ e k w0).1 (entire_infiniteComparisonFactor ψ φ e k w0).1 0 key s0 hP0

lemma real_clause (φ ψ : Fam F) (w : InfinitePlace F) (hw : w.IsReal) (e0 : Bool) (t : ℝ)
    (hiso : ∃ c : ℂ, c ≠ 0 ∧ ∀ s, InfiniteComparisonFactor φ ψ (fun _ _ => e0) (fun _ _ => 0) w s =
      c * InfiniteComparisonFactor ψ φ (fun _ _ => e0) (fun _ _ => 0) w s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, invLFactorReal (tensorReal (φ.re w hw) {(.inl (e0, t), 0)}) s *
      invLFactorReal (dualReal (tensorReal (ψ.re w hw) {(.inl (e0, t), 0)})) (1 - s) =
      c * (invLFactorReal (tensorReal (ψ.re w hw) {(.inl (e0, t), 0)}) s * invLFactorReal (dualReal (tensorReal (φ.re w hw) {(.inl (e0, t), 0)})) (1 - s)) := by
  obtain ⟨c, hc0, hc⟩ := hiso
  have Eφ := realEpsilon_ne_zero (tensorReal (φ.re w hw) {(.inl (e0, 0), 0)})
  have Eψ := realEpsilon_ne_zero (tensorReal (ψ.re w hw) {(.inl (e0, 0), 0)})
  refine ⟨c * epsilonReal (tensorReal (ψ.re w hw) {(.inl (e0, 0), 0)}) / epsilonReal (tensorReal (φ.re w hw) {(.inl (e0, 0), 0)}),
    div_ne_zero (mul_ne_zero hc0 Eψ) Eφ, fun s => ?_⟩
  have h := hc (s + t * I)
  simp only [InfiniteComparisonFactor, dif_pos hw] at h
  rw [invLFactorReal_shift, invLFactorReal_dual_shift, invLFactorReal_shift (ψ.re w hw), invLFactorReal_dual_shift (φ.re w hw)]
  have e1 : 1 - s - t * I = 1 - (s + t * I) := by ring
  rw [e1]
  field_simp
  linear_combination h

lemma complex_clause (φ ψ : Fam F) (w : InfinitePlace F) (hw : w.IsComplex) (k0 : ℤ) (t : ℝ)
    (hiso : ∃ c : ℂ, c ≠ 0 ∧ ∀ s, InfiniteComparisonFactor φ ψ (fun _ _ => false) (fun _ _ => k0) w s =
      c * InfiniteComparisonFactor ψ φ (fun _ _ => false) (fun _ _ => k0) w s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, invLFactorComplex (tensorComplex (φ.co w hw) {(k0, t * I)}) s *
      invLFactorComplex (dualComplex (tensorComplex (ψ.co w hw) {(k0, t * I)})) (1 - s) =
      c * (invLFactorComplex (tensorComplex (ψ.co w hw) {(k0, t * I)}) s * invLFactorComplex (dualComplex (tensorComplex (φ.co w hw) {(k0, t * I)})) (1 - s)) := by
  obtain ⟨c, hc0, hc⟩ := hiso
  have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hw
  have Eφ := complexEpsilon_ne_zero (tensorComplex (φ.co w hw) {(k0, 0)})
  have Eψ := complexEpsilon_ne_zero (tensorComplex (ψ.co w hw) {(k0, 0)})
  refine ⟨c * epsilonComplex (tensorComplex (ψ.co w hw) {(k0, 0)}) / epsilonComplex (tensorComplex (φ.co w hw) {(k0, 0)}),
    div_ne_zero (mul_ne_zero hc0 Eψ) Eφ, fun s => ?_⟩
  have h := hc (s + t * I)
  simp only [InfiniteComparisonFactor, dif_neg hnr] at h
  rw [invLFactorComplex_shift, invLFactorComplex_dual_shift, invLFactorComplex_shift (ψ.co w hw), invLFactorComplex_dual_shift (φ.co w hw)]
  have e1 : 1 - s - t * I = 1 - (s + t * I) := by ring
  rw [e1]
  field_simp
  linear_combination h

end ArtinGaloisProofs.LocalFactorComparisonTwist
