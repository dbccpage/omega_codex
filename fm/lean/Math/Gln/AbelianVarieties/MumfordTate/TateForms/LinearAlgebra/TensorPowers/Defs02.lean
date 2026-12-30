import Mathlib

open Matrix

namespace MumfordTateTateForms

abbrev Idx (n : ℕ) {J : Type} (j : J → ℕ) := (i : J) × (Fin (j i) → Fin n)
def tensorPowerAction {n : ℕ} {S J : Type} [CommRing S] (j : J → ℕ) (M : Matrix (Fin n) (Fin n) S) (v : Idx n j → S) :
    Idx n j → S := fun x => ∑ b : Fin (j x.1) → Fin n, (∏ s, M (x.2 s) (b s)) * v ⟨x.1, b⟩

noncomputable def cspan {F I : Type} [Field F] [Algebra F ℂ] (U : Submodule F (I → F)) : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ ((fun w x => algebraMap F ℂ (w x)) '' (U : Set (I → F)))

structure Carrier (n : ℕ) {J : Type} [Fintype J] (j : J → ℕ) : Type 1 where
  R : Type
  [fin : Fintype R]
  [dec : DecidableEq R]
  sp : Fin 3 ↪ R
  top : Idx n j ↪ R
  lv : R → ℕ
  co : R → ℕ
  top_co : ∀ x, co (top x) = 0 ∧ top x ∉ Set.range sp
  ι : Type
  [finι : Fintype ι]
  A : ι → Fin n → Matrix R R ℤ
  sq : ∀ i a b, A i a * A i b = 0
  supp : ∀ i, ∃ k, ∀ a r r', |A i a r r'| ≤ 1 ∧ (A i a r r' ≠ 0 → r ∉ Set.range sp ∧ r' ∉ Set.range sp ∧
    lv r = k + 1 ∧ lv r' = k ∧ co r' = co r + 1)
  inj : ∀ i, ∃ r' , ∃ r : Fin n ↪ R, ∀ a, A i a *ᵥ Pi.single r' 1 = Pi.single (r a) 1
  gen : ∀ r, lv r = 0 ∨ ∃ i a r', A i a *ᵥ Pi.single r' 1 = Pi.single r 1
  θ : ∀ (S : Type) [CommRing S], Matrix (Fin n) (Fin n) S →* Matrix R R S
  θ_A : ∀ S [CommRing S] M i a, θ S M * (A i a).map (Int.cast : ℤ → S) = (∑ b, M b a • (A i b).map (Int.cast : ℤ → S)) * θ S M
  θ_zero : ∀ S [CommRing S] M r r', lv r = 0 ∨ lv r' = 0 → θ S M r r' = (1 : Matrix R R S) r r'
  level_sp_eq_zero : ∀ k, lv (sp k) = 0
  θ_top : ∀ S [CommRing S] M (w : Idx n j → S), Function.extend top w 0 ᵥ* θ S M = Function.extend top (tensorPowerAction j Mᵀ w) 0
attribute [instance] Carrier.fin Carrier.dec Carrier.finι
def TensorPowerAuxProperty : Prop := ∀ (n : ℕ) {J : Type} [Fintype J] (j : J → ℕ), Nonempty (Carrier n j)

end MumfordTateTateForms
