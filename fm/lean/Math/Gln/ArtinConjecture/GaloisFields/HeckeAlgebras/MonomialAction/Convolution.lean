import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.PolynomialAction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ} {R : Type} [CommRing R]

def fx (x e : P → Fin (2 * b + 1) → ℤ) (τ : P → Equiv.Perm (Fin (2 * b + 1))) : P → Fin (2 * b + 1) → ℤ :=
  fun w a => x w (τ w a) - e w (τ w a)

theorem conv_box' [Fintype P] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) {φ : MWt P b → R} (ψ : MWt P b → R)
    {D : ℤ} (hD : Sup φ D) (x : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    affineWeylConvolution T φ ψ (affineWeylElementOf x σ) = ∑ e ∈ exponentBoxFinset D, ∑ τ ∈ T, φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fx x e τ) (τ⁻¹ * σ)) :=
  conv_box T ψ hD x σ

theorem exponentQuotient_add_permuteExponent (e e' : P → Fin (2 * b + 1) → ℤ) (τ : P → Equiv.Perm (Fin (2 * b + 1))) :
    fx (e + pe e' τ) e τ = e' := by
  funext w a; simp [fx, pe]

theorem add_permuteExponent_exponentQuotient (x e : P → Fin (2 * b + 1) → ℤ) (τ : P → Equiv.Perm (Fin (2 * b + 1))) :
    e + pe (fx x e τ) τ = x := by
  funext w a; simp [fx, pe]

theorem box_reindex [Fintype P] {M : Type} [AddCommMonoid M] (D : ℤ) (F : (P → Fin (2 * b + 1) → ℤ) → M)
    (v : P → Equiv.Perm (Fin (2 * b + 1))) : ∑ e ∈ exponentBoxFinset D, F (pe e v) = ∑ e ∈ exponentBoxFinset D, F e := by
  refine Finset.sum_nbij' (fun e => pe e v) (fun e => pe e v⁻¹) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he; rw [mem_exponentBoxFinset] at he ⊢; exact box_permuteExponent he _
  · intro e he; rw [mem_exponentBoxFinset] at he ⊢; exact box_permuteExponent he _
  · intro e _; rw [pe_pe_eq_pe_mul, inv_mul_cancel, permuteExponent_one]
  · intro e _; rw [pe_pe_eq_pe_mul, mul_inv_cancel, permuteExponent_one]

theorem conv_sup [Fintype P] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) {φ ψ : MWt P b → R} {D1 D2 : ℤ}
    (h1 : Sup φ D1) (h2 : Sup ψ D2) : Sup (affineWeylConvolution T φ ψ) (D1 + D2) := by
  intro x σ hx
  rw [conv_box' T ψ h1] at hx
  obtain ⟨e, he, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨τ, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have ha := h1 e τ (left_ne_zero_of_mul hx)
  have hb := h2 _ _ (right_ne_zero_of_mul hx)
  rw [← add_permuteExponent_exponentQuotient x e τ]
  intro w a
  have := ha w a
  have := hb w ((τ w)⁻¹ a)
  simp only [Pi.add_apply, pe]
  constructor <;> linarith

theorem shift_sum [Fintype P] {ψ : MWt P b → R} {D1 D2 : ℤ} (h2 : Sup ψ D2) {e : P → Fin (2 * b + 1) → ℤ}
    (he : Box D1 e) (c : R) (τ π σ : P → Equiv.Perm (Fin (2 * b + 1))) (y : MvPolynomial (P × Fin (2 * b + 1)) R) :
    ∑ x ∈ exponentBoxFinset (D1 + D2), (c * ψ (affineWeylElementOf (fx x e τ) π)) • opL x σ y =
      ∑ e' ∈ exponentBoxFinset D2, (c * ψ (affineWeylElementOf e' π)) • opL (e + pe e' τ) σ y := by
  symm
  have inj : Set.InjOn (fun e' => e + pe e' τ) (((exponentBoxFinset (P := P) (b := b) D2 : Finset (P → Fin (2 * b + 1) → ℤ))) : Set (P → Fin (2 * b + 1) → ℤ)) := by
    intro e1 _ e2 _ h
    have := congrArg (fun x => fx x e τ) h
    simp only [exponentQuotient_add_permuteExponent] at this
    exact this
  rw [show ∑ e' ∈ exponentBoxFinset D2, (c * ψ (affineWeylElementOf e' π)) • opL (e + pe e' τ) σ y =
      ∑ e' ∈ exponentBoxFinset D2, (c * ψ (affineWeylElementOf (fx (e + pe e' τ) e τ) π)) • opL (e + pe e' τ) σ y from
    Finset.sum_congr rfl fun e' _ => by rw [exponentQuotient_add_permuteExponent]]
  rw [← Finset.sum_image (g := fun e' => e + pe e' τ)
    (f := fun x => (c * ψ (affineWeylElementOf (fx x e τ) π)) • opL x σ y) inj]
  · apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨e', he', rfl⟩ := hx
      rw [mem_exponentBoxFinset] at he' ⊢
      intro w a
      have := he w a
      have := he' w ((τ w)⁻¹ a)
      simp only [Pi.add_apply, pe]
      constructor <;> linarith
    · intro x _ hx
      by_cases h : ψ (affineWeylElementOf (fx x e τ) π) = 0
      · simp [h]
      · exfalso
        apply hx
        rw [Finset.mem_image]
        exact ⟨fx x e τ, (mem_exponentBoxFinset _ _).2 (h2 _ _ h), add_permuteExponent_exponentQuotient x e τ⟩

end ArtinGaloisProofs.MonomialActionDictionary
