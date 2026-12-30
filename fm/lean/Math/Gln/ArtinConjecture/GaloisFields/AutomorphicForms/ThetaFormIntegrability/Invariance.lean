import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.MultilinearTerm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma single_dot (d : X.δ) (u : X.δ → ℂ) : Pi.single d 1 ⬝ᵥ u = u d := by
  simp [dotProduct, Pi.single_apply]

def cst : ℂ := (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)

lemma omI_eq (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) {x : X.H} (hx : x ∈ X.cone) (z : X.Z) (hz : z.1 ∈ X.cone) (d : X.δ) :
    omI X φ η x a v z d = (cst X)⁻¹ * omA X hP hPol hφ a z.2.out hx hz (Pi.single d 1) (η z.1 z.2.out) (ThetaFormArgumentVectors X v) := by
  have hs : ∀ d' : X.δ, Summable fun l => ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      thetaFormPairedTerm X φ a z.2.out x z.1 (Pi.single d' 1) (η z.1 z.2.out) l (fun j => ThetaFormArgumentVectors X v (τ j)) :=
    fun d' => summable_sum fun τ _ => (summable_omd X hP hPol hφ a z.2.out hx hz _ _ _).mul_left _
  unfold omI
  rw [Pi.smul_apply, smul_eq_mul, Pi.tsum_apply ?_, cst]
  · congr 1
    rw [omA_apply]
    refine (tsum_congr (g := fun l => ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      thetaFormPairedTerm X φ a z.2.out x z.1 (Pi.single d 1) (η z.1 z.2.out) l (fun j => ThetaFormArgumentVectors X v (τ j))) fun l => ?_).trans ?_
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [thetaFormPairedTerm, ThetaFormArgumentVectors, single_dot]
      ring
    · rw [Summable.tsum_finsetSum fun τ _ => (summable_omd X hP hPol hφ a z.2.out hx hz _ _ _).mul_left _]
      simp_rw [tsum_mul_left]
  · refine Pi.summable.2 fun d' => (hs d').congr fun l => ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [thetaFormPairedTerm, ThetaFormArgumentVectors, single_dot]
    ring

theorem omI_inv (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) {x : X.H} (hx : x ∈ X.cone)
    (g : GL (Fin N) K) (z : X.Z) (hz : z.1 ∈ X.cone) :
    omI X φ η x a v z = ((LinearMap.det (actLinearMap₃ X g) : ℝ) : ℂ) • omI X φ η x a v (mv X g z) := by
  obtain ⟨u0, hu0, hq⟩ := out_smul X g z.2
  have hgz : (mv X g z).1 ∈ X.cone := act_cone X g hz
  funext d
  rw [Pi.smul_apply, smul_eq_mul, omI_eq X hP hPol hφ η a v hx z hz d, omI_eq X hP hPol hφ η a v hx _ hgz d]
  have e2 : (mv X g z).2.out = iK K N g * z.2.out * u0 := hq
  have e1 : (mv X g z).1 = X.act g z.1 := rfl
  have hgz' : X.act g z.1 ∈ X.cone := act_cone X g hz
  have key : omA X hP hPol hφ a z.2.out hx hz (Pi.single d 1) (η z.1 z.2.out) (ThetaFormArgumentVectors X v) =
      ((LinearMap.det (actLinearMap₃ X g) : ℝ) : ℂ) * omA X hP hPol hφ a (iK K N g * z.2.out * u0) hx hgz'
        (Pi.single d 1) (η (X.act g z.1) (iK K N g * z.2.out * u0)) (ThetaFormArgumentVectors X v) := by
    have hdet := alt_det (topA X (omA X hP hPol hφ a (iK K N g * z.2.out * u0) hx hgz'
      (Pi.single d 1) (η (X.act g z.1) (iK K N g * z.2.out * u0))) v) (HermitianSpaceBasis X) (actLinearMap₃ X g)
    rw [topA_apply, topA_apply] at hdet
    have hW : (Sum.elim (fun i => ((0 : X.H), (actLinearMap₃ X g) (HermitianSpaceBasis X i))) (fun i => (v i, (0 : X.H)))) =
        fun j => ((ThetaFormArgumentVectors X v j).1, X.act g (ThetaFormArgumentVectors X v j).2) := by
      funext j
      rcases j with j | j
      · simp [ThetaFormArgumentVectors, BH_apply_eq_e, actLinearMap_apply]
      · simp only [ThetaFormArgumentVectors, Sum.elim_inr]
        rw [← actLinearMap_apply, map_zero]
    have hB : (Sum.elim (fun i => ((0 : X.H), (HermitianSpaceBasis X i))) (fun i => (v i, (0 : X.H)))) = ThetaFormArgumentVectors X v := by
      funext j; rcases j with j | j <;> simp [ThetaFormArgumentVectors, BH_apply_eq_e]
    rw [hW, hB] at hdet
    rw [← hdet, omA_apply, omA_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    symm
    rw [← (Equiv.mulRight g⁻¹).tsum_eq]
    simp only [Equiv.coe_mulRight]
    exact tsum_congr fun l => omegaDensity_mv2 X φ hφ a z.2.out g hu0 hx hz (Pi.single d 1) hη l
      (fun j => ThetaFormArgumentVectors X v (τ j))
  simp only [e2, e1]
  rw [key]
  ring

end ArtinGaloisProofs.OmegaIntegrability
