import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.ZariskiDensityStatement
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.ZariskiDensityVanishing
open MvPolynomial

theorem vanish_all (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
    (f : MvPolynomial ((K →+* ℂ) × ι) ℂ)
    (h : ∀ x : ι → K, MvPolynomial.eval (fun z => z.1 (x z.2)) f = 0) : f = 0 := by
  classical
  let B := NumberField.canonicalEmbedding.latticeBasis K
  let w := NumberField.integralBasis K
  let κ := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)
  let g : MvPolynomial (κ × ι) ℂ :=
    bind₁ (fun z : (K →+* ℂ) × ι => ∑ t, C (z.1 (w t)) * X (t, z.2)) f
  have hg : ∀ y : κ × ι → ℂ, eval y g = eval (fun z => ∑ t, z.1 (w t) * y (t, z.2)) f := by
    intro y
    show eval₂Hom (RingHom.id ℂ) y g = eval₂Hom (RingHom.id ℂ) _ f
    rw [eval₂Hom_bind₁]
    congr 2
    funext z
    simp
    rfl
  have g0 : g = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (fun q : ℚ => (q : ℂ)))
      (fun _ => Set.infinite_range_of_injective Rat.cast_injective) ?_
    intro y hy
    choose q hq using fun z => hy z (Set.mem_univ z)
    rw [map_zero, hg, ← h (fun i => ∑ t, (q (t, i) : K) * w t)]
    congr 2
    funext z
    simp [map_sum, ← hq, mul_comm]
  apply MvPolynomial.funext
  intro z
  have hz := hg (fun p => B.repr (fun τ => z (τ, p.2)) p.1)
  rw [g0, map_zero] at hz
  rw [map_zero, hz]
  congr 2
  funext p
  have hs := congrFun (B.sum_repr (fun τ => z (τ, p.2))) p.1
  simpa [Finset.sum_apply, B, w, NumberField.canonicalEmbedding.latticeBasis_apply,
    NumberField.canonicalEmbedding.apply_at, mul_comm] using hs.symm

end ArtinAllFieldsLemmas.ZariskiDensityVanishing

theorem ArtinAllFieldsProofs.P3_11.numberFieldZariskiDensity_holds : ArtinAllFieldsProofs.P3_11.NumberFieldZariskiDensity := by
  unfold ArtinAllFieldsProofs.P3_11.NumberFieldZariskiDensity
  intro K _ _ ι _ f h
  exact ArtinAllFieldsLemmas.ZariskiDensityVanishing.vanish_all K ι f h
