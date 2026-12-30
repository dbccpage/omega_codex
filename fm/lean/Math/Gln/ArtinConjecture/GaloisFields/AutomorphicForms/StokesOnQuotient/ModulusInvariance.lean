import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.RadialAveraging
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

def AdelicDetProductFormula : Prop := ForallSetups fun K _ _ N X => ∀ (g : GL (Fin N) K) (c : FiniteAdelicGeneralLinear₂ K N ⧸ X.U),
  (∏ σ : X.Φ, Complex.normSq (σ.1 g.val.det)) * Setup.adet (iK K N g • c).out = Setup.adet c.out

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem det_hermitianMatrix_act (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    (hm (X.act g x σ)).det = (Complex.normSq (σ.1 g.val.det) : ℂ) * (hm (x σ)).det := by
  rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_act_eq₂, det_mul, det_mul, det_conjTranspose]
  have e : (g.val.map σ.1).det = σ.1 g.val.det := by
    have := RingHom.map_det σ.1 g.val
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [e, ← Complex.mul_conj]
  change _ = _ * star _ * _
  ring

theorem coneDet_act (g : GL (Fin N) K) (x : X.H) :
    X.detProduct₂ (X.act g x) = (∏ σ : X.Φ, Complex.normSq (σ.1 g.val.det)) * X.detProduct₂ x := by
  unfold Setup.detProduct₂
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [det_hermitianMatrix_act, Complex.re_ofReal_mul]

end

theorem mInv_of_adetInv (hA : AdelicDetProductFormula) : ModulusRationalInvariant := by
  intro K _ _ N X g z _
  simp only [Setup.m, coneDet_act]
  rw [mul_assoc, mul_comm (X.detProduct₂ z.1), ← mul_assoc, hA K N X g z.2, mul_comm]

theorem stokes_quotient_of_product_formula (hT : TopInv) (hA : AdelicDetProductFormula) (hC : ModulusRationalInvariant → Cpt) : StY :=
  stokes_quotient_of_split hT (rad_holds (mInv_of_adetInv hA)) (hC (mInv_of_adetInv hA))

end ArtinGaloisProofs.SlabStokes
