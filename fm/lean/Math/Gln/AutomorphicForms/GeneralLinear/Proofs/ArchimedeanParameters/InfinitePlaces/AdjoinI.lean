import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist

open NumberField Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitePlacesAdjoinI
open GeneralLinearForms.ArchimedeanParameters

theorem no_sq {L : Type} [Field L] (φ : L →+* ℂ) (hφ : ComplexEmbedding.IsReal φ) (a : L) : a ^ 2 + 1 ≠ 0 := by
  intro h
  have h1 : φ a ^ 2 + 1 = 0 := by rw [← map_pow, ← map_one φ, ← map_add, h, map_zero]
  have hc : (starRingEnd ℂ) (φ a) = φ a := by
    have := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hφ) a
    simpa [ComplexEmbedding.conjugate] using this
  have him : (φ a).im = 0 := Complex.conj_eq_iff_im.1 hc
  have hre := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, pow_two, Complex.mul_re, him, mul_zero, sub_zero] at hre
  nlinarith [mul_self_nonneg (φ a).re]

theorem main : QuadraticCMExtensionExists := by
  intro F _ _ _
  let f : F[X] := X ^ 2 + C 1
  have hm : f.Monic := monic_X_pow_add_C 1 (by norm_num)
  have hd : f.natDegree = 2 := natDegree_X_pow_add_C
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hw : ComplexEmbedding.IsReal w.embedding := InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal w)
  have hirr : Irreducible f := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; simp) fun a ha => ?_
    have : a ^ 2 + 1 = 0 := by simpa [f, IsRoot] using ha
    exact no_sq _ hw a this
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  let K := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  haveI : Module.Finite F K := pb.finite
  haveI : NumberField K := NumberField.of_module_finite F K
  have hfin : Module.finrank F K = 2 := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hd]
  have hroot : (AdjoinRoot.root f) ^ 2 + 1 = 0 := by
    have := AdjoinRoot.eval₂_root f
    simpa [f, eval₂_add, eval₂_pow] using this
  haveI : IsTotallyComplex K := ⟨fun v => by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hv
    exact no_sq _ (InfinitePlace.isReal_iff.1 hv) (AdjoinRoot.root f) hroot⟩
  haveI : Algebra.IsQuadraticExtension F K := { finrank_eq_two' := hfin }
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, NumberField.IsCMField.ofCMExtension F K, Algebra.IsQuadraticExtension.isGalois F K, hfin⟩

end GeneralLinearForms.Proofs₂.InfinitePlacesAdjoinI
