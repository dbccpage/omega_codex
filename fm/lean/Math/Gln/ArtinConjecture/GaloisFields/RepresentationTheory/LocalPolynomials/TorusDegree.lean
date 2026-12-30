import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.BoundedLaurentPolynomials
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

theorem prod_mem_grad {A : Type} [CommRing A] [Algebra ℂ A] (Sz : ℕ → Submodule ℂ A) (h1 : (1 : A) ∈ Sz 0)
    (hmul : ∀ (L L' : ℕ) (x y : A), x ∈ Sz L → y ∈ Sz L' → x * y ∈ Sz (L + L'))
    {ι : Type} (s : Finset ι) (f : ι → A) (d : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ Sz (d i)) :
    ∏ i ∈ s, f i ∈ Sz (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hmul _ _ _ _ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem pow_mem_grad {A : Type} [CommRing A] [Algebra ℂ A] (Sz : ℕ → Submodule ℂ A) (h1 : (1 : A) ∈ Sz 0)
    (hmul : ∀ (L L' : ℕ) (x y : A), x ∈ Sz L → y ∈ Sz L' → x * y ∈ Sz (L + L'))
    {x : A} {L : ℕ} (hx : x ∈ Sz L) (m : ℕ) : x ^ m ∈ Sz (L * m) := by
  have := prod_mem_grad Sz h1 hmul (Finset.range m) (fun _ => x) (fun _ => L) fun _ _ => hx
  simpa [mul_comm] using this

theorem weightedDegree_eq_sum_support {sp : Prop} (ν : PlaceSide sp × ℕ+ →₀ ℕ) : localWeightedDegree ν = ∑ sk ∈ ν.support, (sk.2 : ℕ) * ν sk := rfl

theorem loc_grad {A : Type} [CommRing A] [Algebra ℂ A] (Sz : ℕ → Submodule ℂ A) (h1 : (1 : A) ∈ Sz 0)
    (hmul : ∀ (L L' : ℕ) (x y : A), x ∈ Sz L → y ∈ Sz L' → x * y ∈ Sz (L + L'))
    (hmono : ∀ L L', L ≤ L' → Sz L ≤ Sz L')
    {n : ℕ} {sp : Prop} {ζ : ℂ} (φ : (grp n sp → ℂ) →ₐ[ℂ] A)
    (hX : ∀ (s : PlaceSide sp) (k : ℕ+), φ (LocalSideVariable n sp ζ s k) ∈ Sz k) (e : ℕ) :
    ∀ f ∈ LocPoly n sp ζ e, φ f ∈ Sz e := by
  intro f hf
  have : LocPoly n sp ζ e ≤ (Sz e).comap φ.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, hν, rfl⟩
    show φ (localMonomial n sp ζ ν) ∈ Sz e
    have el : localMonomial n sp ζ ν = ∏ sk ∈ ν.support, (LocalSideVariable n sp ζ sk.1 sk.2) ^ (ν sk) := by
      funext g; simp [localMonomial, Finsupp.prod, Finset.prod_apply]
    rw [el, map_prod]
    simp only [map_pow]
    have hp := prod_mem_grad Sz h1 hmul ν.support (fun sk => φ (LocalSideVariable n sp ζ sk.1 sk.2) ^ ν sk)
      (fun sk => (sk.2 : ℕ) * ν sk) (fun sk _ => pow_mem_grad Sz h1 hmul (hX sk.1 sk.2) _)
    exact hmono _ _ (by rw [← weightedDegree_eq_sum_support]; exact hν) hp
  exact this hf

end ArtinGaloisProofs.a12_l7n_triv7
