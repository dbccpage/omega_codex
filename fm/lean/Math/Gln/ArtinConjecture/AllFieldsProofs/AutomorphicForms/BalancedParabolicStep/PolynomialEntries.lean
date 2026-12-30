import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.LeviDataDefs
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
namespace ArtinAllFieldsLemmas.LeviStructureConstruction

section pol
variable {c : Type} [Fintype c] {N : ℕ}

def DeterminantProduct₂ (x : c → GL (Fin N) ℂ) : ℂ := ∏ τ, (x τ).val.det

def Pol (f : (c → GL (Fin N) ℂ) → ℂ) (e : ℕ) : Prop :=
  ∃ P : MvPolynomial (c × Fin N × Fin N) ℂ, ∀ x, f x * DeterminantProduct₂ x ^ e = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) P

theorem pol_mul {f g : (c → GL (Fin N) ℂ) → ℂ} {e e' : ℕ} (h : Pol f e) (h' : Pol g e') :
    Pol (fun x => f x * g x) (e + e') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  exact ⟨P * Q, fun x => by rw [map_mul, ← hP, ← hQ, pow_add]; ring⟩

theorem pol_prod {ι : Type} (s : Finset ι) (f : ι → (c → GL (Fin N) ℂ) → ℂ) (e : ι → ℕ) (h : ∀ i, Pol (f i) (e i)) :
    Pol (fun x => ∏ i ∈ s, f i x) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun x => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact pol_mul (h i) ih

def dX (τ : c) : MvPolynomial (c × Fin N × Fin N) ℂ :=
  (Matrix.of fun i j => (MvPolynomial.X (τ, i, j) : MvPolynomial (c × Fin N × Fin N) ℂ)).det

theorem eval_detPoly_at (τ : c) (x : c → GL (Fin N) ℂ) :
    MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (dX τ) = (x τ).val.det := by
  rw [dX, RingHom.map_det]
  congr 1
  ext i j
  simp

theorem pol_factor {d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (M : ℕ)
    (P : Fin d → Fin d → MvPolynomial (Fin N × Fin N) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ M = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)) (τ : c) (i j : Fin d) :
    Pol (fun x => ξ (x τ) i j) M := by
  refine ⟨MvPolynomial.rename (fun p => (τ, p.1, p.2)) (P i j) * (∏ σ ∈ Finset.univ.erase τ, dX σ) ^ M, fun x => ?_⟩
  have h1 : DeterminantProduct₂ x = (x τ).val.det * ∏ σ ∈ Finset.univ.erase τ, (x σ).val.det :=
    (Finset.mul_prod_erase Finset.univ (fun σ => (x σ).val.det) (Finset.mem_univ τ)).symm
  rw [map_mul, map_pow, map_prod, MvPolynomial.eval_rename]
  simp only [eval_detPoly_at]
  rw [h1, mul_pow, ← mul_assoc, hP]
  rfl

end pol

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem lR_pol (l : ArtinGalois.RCt.WeightWithModels E N) : ∃ (e₀ : ℕ) (P : l.δ → l.δ → MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ),
    ∀ x p q, ArtinAllFieldsProofs.P3_11.lR l x p q * (∏ τ, (x τ).val.det) ^ e₀ =
      MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q) := by
  choose M Q hQ using fun i => (l.hw i).1
  choose M' Q' hQ' using fun i => (l.hw' i).1
  have h : ∀ p q : l.δ, Pol (fun x => ArtinAllFieldsProofs.P3_11.lR l x p q) (∑ i, (M i + M' i)) := fun p q =>
    pol_prod Finset.univ
      (fun i x => l.ξ i (x (AutomorphicRepresentationsGL.coE i)) (p i).1 (q i).1 *
        l.ξ' i (x (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (p i).2 (q i).2)
      (fun i => M i + M' i)
      (fun i => pol_mul (pol_factor (l.ξ i) (M i) (Q i) (hQ i) _ _ _) (pol_factor (l.ξ' i) (M' i) (Q' i) (hQ' i) _ _ _))
  choose P hP using h
  exact ⟨_, P, fun x p q => hP p q x⟩

theorem lR_ent (l : ArtinGalois.RCt.WeightWithModels E N) (γ : ArithmeticGroupCohomology.GLq E N) :
    Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) =
      ArtinAllFieldsProofs.P3_11.lR l fun τ => Matrix.GeneralLinearGroup.map τ γ := rfl

end ArtinAllFieldsLemmas.LeviStructureConstruction
