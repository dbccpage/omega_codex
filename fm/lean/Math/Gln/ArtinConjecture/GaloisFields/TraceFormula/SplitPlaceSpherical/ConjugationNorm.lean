import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.SphericalUnit
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sx

section loc
variable {K : Type} [Field K] [NumberField K]

theorem det_le_one (w : RamanujanSelberg.Pl K) {r : ℕ} (M : Matrix (Fin r) (Fin r) (w.adicCompletion K)) (h : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ ≤ 1 := by
  let A : Matrix (Fin r) (Fin r) (w.adicCompletionIntegers K) := Matrix.of fun a b => ⟨M a b, (mem_O w _).2 (h a b)⟩
  have hA : A.map (w.adicCompletionIntegers K).subtype = M := rfl
  have hdet : ((A.det : w.adicCompletionIntegers K) : w.adicCompletion K) = M.det := by
    rw [← hA]
    exact RingHom.map_det (w.adicCompletionIntegers K).subtype A
  rw [← hdet]
  exact (mem_O w _).1 A.det.2

theorem residueCard_zpow_neg_eq_absNorm_rpow (w : RamanujanSelberg.Pl K) (a : ℕ) : (((LocalCorrespondence.lf w).q : ℕ) : ℝ) ^ (-(a : ℤ)) =
    ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(a : ℝ)) := by
  rw [← Real.rpow_intCast]
  push_cast
  rfl

theorem cong_of (w : RamanujanSelberg.Pl K) {N : ℕ} (M : GL (Fin N) (w.adicCompletion K)) (hM : M ∈ RamanujanSelberg.KO w N) (a : ℕ)
    (h : ∀ i j, Valued.v ((M.val - 1) i j) ≤ Valued.v (((Ideal.absNorm w.asIdeal ^ a : ℕ)) : w.adicCompletion K)) :
    IsPrincipalCongruent (x := LocalCorrespondence.lf w) M.val a := by
  refine ⟨norm_entry_le_one_of_mem_KO₂ hM, norm_det_eq_one_of_mem_KO₃ hM, fun i j => ?_⟩
  have h1 := (vle' w _ _).1 (h i j)
  have h2 := norm_absNorm_pow_le_rpow_neg w a
  show ‖(M.val - 1 : Matrix (Fin N) (Fin N) (w.adicCompletion K)) i j‖ ≤ (((LocalCorrespondence.lf w).q : ℕ) : ℝ) ^ (-(a : ℤ))
  rw [residueCard_zpow_neg_eq_absNorm_rpow]
  exact h1.trans h2

theorem v_le_one (w : RamanujanSelberg.Pl K) (x : w.adicCompletion K) (h : ‖x‖ ≤ 1) : Valued.v x ≤ 1 := by
  have := (vle' w x 1).2 (by rw [norm_one]; exact h)
  rwa [Valuation.map_one] at this

theorem valued_absNorm_pow_mul_le_one (w : RamanujanSelberg.Pl K) (a : ℕ) (x : w.adicCompletion K)
    (h : ‖x‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ a) :
    Valued.v ((((Ideal.absNorm w.asIdeal ^ a : ℕ)) : w.adicCompletion K) * x) ≤ 1 := by
  apply v_le_one
  rw [norm_mul]
  have h2 := norm_absNorm_pow_le_rpow_neg w a
  have hpos : (0 : ℝ) < ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ a := by
    have : (0 : ℝ) < ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).pos
    positivity
  calc _ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(a : ℝ)) * ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ a :=
        mul_le_mul h2 h (norm_nonneg _) (by positivity)
    _ = 1 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_cancel₀ hpos.ne']
end loc

theorem lowMinor_map {R S : Type} [Field R] [Field S] (f : R →+* S) {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (r : ℕ)
    (h : r ≤ N) : ArtinGalois.KA.lowMinor (M.map f) r h = f (ArtinGalois.KA.lowMinor M r h) := by
  unfold ArtinGalois.KA.lowMinor
  rw [RingHom.map_det]
  rfl

theorem lowMinor_smul {R : Type} [Field R] {N : ℕ} (c : R) (M : Matrix (Fin N) (Fin N) R) (r : ℕ) (h : r ≤ N) :
    ArtinGalois.KA.lowMinor (c • M) r h = c ^ r * ArtinGalois.KA.lowMinor M r h := by
  unfold ArtinGalois.KA.lowMinor
  rw [show c ^ r = c ^ Fintype.card (Fin r) by rw [Fintype.card_fin], ← Matrix.det_smul]
  rfl

theorem lowMinor_le_one {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (w.adicCompletion K)) (hM : ∀ i j, ‖M i j‖ ≤ 1) (r : ℕ) (h : r ≤ N) :
    ‖ArtinGalois.KA.lowMinor M r h‖ ≤ 1 :=
  det_le_one w _ fun i j => hM _ _

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem norm_conjEquiv_symm (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (w : RamanujanSelberg.Pl k) (x : w.adicCompletion k) :
    ‖(E c hc w).symm x‖ = ‖x‖ := by
  rw [← norm_E c hc w, RingEquiv.apply_symm_apply]

end ArtinGaloisProofs.SplitOutsideComparison
