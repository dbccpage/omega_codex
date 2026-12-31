import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.Freeness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Polynomial TensorProduct
namespace ArtinAllFieldsProofs.RieszFreeBaseChange
open ArtinAllFields.EF.An

theorem free_of_regular {O A M : Type} [CommRing O] [CommRing A] [AddCommGroup M] [Module O[X] M]
    {a : O} (mx : (Ideal.span {a}).IsMaximal) (reg : ∀ m : M, Polynomial.C a • m = 0 → m = 0)
    (hX : ∀ m : M, (Polynomial.X : O[X]) • m = 0) (j : O →+* A) {n : ℕ} (z : j (a ^ n) = 0) :
    letI := (Polynomial.eval₂RingHom j 0).toAlgebra
    Module.Free A (A ⊗[O[X]] M) := by
  let iA : Algebra O[X] A := (Polynomial.eval₂RingHom j 0).toAlgebra
  let iO : Algebra O A := j.toAlgebra
  let iM : Module O M := Module.compHom M (Polynomial.C : O →+* O[X])
  have sm (c : O) (m : M) : c • m = Polynomial.C c • m := rfl
  have tA : IsScalarTower O O[X] A := IsScalarTower.of_algebraMap_eq fun c => (Polynomial.eval₂_C j 0).symm
  have tM : IsScalarTower O O[X] M := ⟨fun c q m => by rw [sm, Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨ι, b, b1, b2⟩ := RatioSeries.exists_lift M mx
  have bij : RatioSeries.BijMod a (Finsupp.linearCombination O b) := by
    refine ⟨fun m => ?_, fun x m e => ?_⟩
    · obtain ⟨t, c, m', e⟩ := b1 m
      exact ⟨∑ i ∈ t, .single i (c i), m', by simpa using e⟩
    · have h : ∀ i ∈ x.support, a ∣ x i := b2 x.support (fun i => x i) m (by rw [← e, Finsupp.linearCombination_apply]; rfl)
      choose! y hy using h
      refine ⟨∑ i ∈ x.support, .single i (y i), x.sum_single.symm.trans ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [Finsupp.smul_single, smul_eq_mul, hy i hi]
  have regM : IsSMulRegular M a := fun m m' e => sub_eq_zero.1 (reg _ (by rw [smul_sub]; exact sub_eq_zero.2 e))
  obtain ⟨B, -⟩ := (bij.pow regM n).basis A z
  have lin (q : O[X]) (m : M) : q • m = q.coeff 0 • m := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add q]
    rw [add_smul, mul_smul, hX, zero_add]; rfl
  have cs : TensorProduct.CompatibleSMul O O[X] A M := ⟨fun q r m => by
    have : q • r = q.coeff 0 • r := by
      rw [Algebra.smul_def, Algebra.smul_def]
      exact congrArg (· * r) ((Polynomial.eval₂_at_zero j).trans rfl)
    rw [this, lin, TensorProduct.smul_tmul]⟩
  exact Module.Free.of_basis (B.map (TensorProduct.equivOfCompatibleSMul O O[X] A A M).symm)

end ArtinAllFieldsProofs.RieszFreeBaseChange
