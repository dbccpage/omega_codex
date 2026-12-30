import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
set_option autoImplicit false
open scoped NumberField Pointwise
open NumberField DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation

theorem cc_res {K : Fld} [NumberField K] [IsCMField K] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (x : K) :
    c (x : Qb) = ((IsCMField.complexConj K x : K) : Qb) := by
  obtain ⟨φ0, hφ0⟩ := hc
  apply φ0.injective
  rw [hφ0]
  have := IsCMField.complexEmbedding_complexConj K (φ0.comp (algebraMap K Qb)) x
  simp only [RingHom.comp_apply] at this
  exact (this.trans (by rfl)).symm

example (c : AbsGaloisRat) (z : Zb) : ((c • z : Zb) : Qb) = c (z : Qb) := rfl
example {K : Fld} [NumberField K] (y : 𝓞 K) : ((algebraMap (𝓞 K) Zb y : Zb) : Qb) = ((y : K) : Qb) := rfl
theorem smul_nat (c : AbsGaloisRat) (n : ℕ) : c • (n : Zb) = n := by
  apply RingOfIntegers.ext
  show c ((n : Zb) : Qb) = ((n : Zb) : Qb)
  have h : ((n : Zb) : Qb) = (n : Qb) := by norm_cast
  rw [h]
  exact map_natCast c n

theorem under_eq {K : Fld} [NumberField K] (I : Ideal Zb) : I.under (𝓞 K) = I.comap (algebraMap (𝓞 K) Zb) := rfl
theorem conj_mem {K : Fld} [NumberField K] [IsCMField K] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hcc : c * c = 1)
    (P : Ideal Zb) (y : 𝓞 K) : algebraMap (𝓞 K) Zb y ∈ c • P ↔
      algebraMap (𝓞 K) Zb (RingOfIntegers.mapRingHom (IsCMField.complexConj K).toRingEquiv.toRingHom y) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_eq_of_mul_eq_one_right hcc]
  have : c • algebraMap (𝓞 K) Zb y =
      algebraMap (𝓞 K) Zb (RingOfIntegers.mapRingHom (IsCMField.complexConj K).toRingEquiv.toRingHom y) := by
    apply RingOfIntegers.ext
    exact cc_res hc (y : K)
  rw [this]

theorem conjPl_under {K : Fld} [NumberField K] [IsCMField K] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hcc : c * c = 1)
    (P : Ideal Zb) {v v' : RamanujanSelberg.Pl K} (hv : v.asIdeal = P.under (𝓞 K)) (hvv : UnitaryTraceFormula.IsConjugatePlace v v') :
    v'.asIdeal = (c • P).under (𝓞 K) := by
  ext y
  rw [under_eq, Ideal.mem_comap, conj_mem hc hcc P y]
  set x := RingOfIntegers.mapRingHom (IsCMField.complexConj K).toRingEquiv.toRingHom y
  have hxy : ((y : 𝓞 K) : K) = IsCMField.complexConj K (x : K) := by
    show (y : K) = IsCMField.complexConj K (IsCMField.complexConj K (y : K))
    rw [IsCMField.complexConj_apply_apply]
  rw [← (hvv x y hxy), hv, under_eq, Ideal.mem_comap]

end ArtinGaloisProofs.StepWeightsRepresentation
