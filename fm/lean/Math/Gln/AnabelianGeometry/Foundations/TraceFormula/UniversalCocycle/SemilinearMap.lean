import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section
namespace PadicSections
namespace G
namespace SemilinearBasisMap

open PadicSections.G.SemidirectIntRepresentation

variable {R Q ι : Type} [CommRing R] [Group Q] [Fintype Q] [Fintype ι]

def sLin (a : Q ≃* Q) (w : ι → Q × ι → R) : (Q × ι → R) →ₗ[R] (Q × ι → R) where
  toFun p := ∑ c : Q × ι, p c • leftTranslationProdRep R Q ι (a c.1) (w c.2)
  map_add' p p' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r p := by simp [Finset.smul_sum, smul_smul]

lemma sLin_apply (a : Q ≃* Q) (w : ι → Q × ι → R) (p : Q × ι → R) :
    sLin a w p = ∑ c : Q × ι, p c • leftTranslationProdRep R Q ι (a c.1) (w c.2) := rfl

lemma sLin_semi (a : Q ≃* Q) (w : ι → Q × ι → R) (q : Q) :
    sLin a w ∘ₗ leftTranslationProdRep R Q ι q = leftTranslationProdRep R Q ι (a q) ∘ₗ sLin a w := by
  apply LinearMap.ext; intro p
  simp only [LinearMap.comp_apply, sLin_apply, map_sum, map_smul]
  refine Fintype.sum_equiv ((Equiv.mulLeft q⁻¹).prodCongr (Equiv.refl ι)) _ _ ?_
  intro c
  simp only [Equiv.prodCongr_apply, Equiv.coe_mulLeft, Equiv.coe_refl]
  congr 1
  funext c'
  simp only [Prod.map_fst, Prod.map_snd, id, leftTranslationProdRep_apply]
  congr 2
  rw [map_mul, map_inv]; group

lemma sLin_single [DecidableEq (Q × ι)] (a : Q ≃* Q) (w : ι → Q × ι → R) (i : ι) :
    sLin a w (Pi.single ((1 : Q), i) 1) = w i := by
  rw [sLin_apply, Finset.sum_eq_single ((1 : Q), i)]
  · simp
  · intro c _ hc; simp [hc]
  · simp

omit [Fintype Q] [Fintype ι] in
lemma single_eq [DecidableEq (Q × ι)] (q : Q) (i : ι) (x : R) :
    (Pi.single (q, i) x : Q × ι → R) = x • leftTranslationProdRep R Q ι q (Pi.single ((1 : Q), i) 1) := by
  funext c
  rcases c with ⟨c1, c2⟩
  by_cases h : (c1, c2) = (q, i)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1; subst h2
    simp [leftTranslationProdRep_apply]
  · rw [Pi.single_eq_of_ne h, Pi.smul_apply, leftTranslationProdRep_apply]
    have h' : (q⁻¹ * c1, c2) ≠ ((1 : Q), i) := by
      intro h'
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      rw [inv_mul_eq_one] at h1
      exact h (by rw [h1, h2])
    rw [Pi.single_eq_of_ne h', smul_zero]

omit [Fintype ι] in
lemma eq_id [Finite ι] [DecidableEq (Q × ι)] (f : (Q × ι → R) →ₗ[R] (Q × ι → R))
    (hf : ∀ q, f ∘ₗ leftTranslationProdRep R Q ι q = leftTranslationProdRep R Q ι q ∘ₗ f)
    (h1 : ∀ i, f (Pi.single ((1 : Q), i) 1) = Pi.single ((1 : Q), i) 1) : f = LinearMap.id := by
  apply LinearMap.pi_ext
  rintro ⟨q, i⟩ x
  rw [single_eq q i x, map_smul, LinearMap.id_apply]
  congr 1
  have := LinearMap.congr_fun (hf q) (Pi.single ((1 : Q), i) 1)
  simp only [LinearMap.comp_apply] at this
  rw [this, h1]

end SemilinearBasisMap
end G
end PadicSections
