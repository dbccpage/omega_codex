import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.GenericPrincipalSeriesReduction
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n : ℕ}
def HasNoOrderedLinkedPair (C : Fin n → (x.Kˣ →* ℂˣ)) : Prop :=
  ∀ k l : Fin n, k < l → ¬ ∀ z : x.Kˣ, (C k z : ℂ) = (C l z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ)
def IsUnlinkedCharacters (C : Fin n → (x.Kˣ →* ℂˣ)) : Prop :=
  ∀ k l : Fin n, k ≠ l → ¬ ∀ z : x.Kˣ, (C k z : ℂ) = (C l z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ)
def triangularMatrixWeight (C : Fin n → (x.Kˣ →* ℂˣ)) (b : GL (Fin n) x.K) : ℂ :=
  ∏ k : Fin n, cK (C k) (b.val k k) * (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)
def BorelFun (σ : LocalCorrespondence.Irr x n) (C : Fin n → (x.Kˣ →* ℂˣ)) (Λ : σ.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (b : GL (Fin n) x.K) (a : σ.V), b.val.BlockTriangular id → Λ (σ.π b a) = triangularMatrixWeight C b * Λ a
def SphEmb : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n), i ≤ n → 1 ≤ c →
  ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi c ϖ χ →
  ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B → Apart ϖ i A B →
  JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ →
  ∃ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B ∧ HasNoOrderedLinkedPair C ∧ ∃ Λ : σ.V →ₗ[ℂ] ℂ, Λ ≠ 0 ∧ BorelFun σ C Λ
def GenericEmbeddingUnlinked : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (C : Fin n → (x.Kˣ →* ℂˣ)) (Λ : σ.V →ₗ[ℂ] ℂ),
  σ.Generic → Λ ≠ 0 → BorelFun σ C Λ → HasNoOrderedLinkedPair C → IsUnlinkedCharacters C
def UnlinkedPrincipalSeriesIrreducible : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)), IsUnlinkedCharacters C →
  ∀ W : Submodule ℂ (GL (Fin n) x.K → ℂ), W ≤ PS C → Stab W → W = ⊥ ∨ W = PS C

theorem agree_inj {A : x.K →*₀ ℂ} {c d : x.Kˣ →* ℂˣ} (hc : Agree A c) (hd : Agree A d) : c = d :=
  MonoidHom.ext fun z => Units.ext ((hc z).symm.trans (hd z))

theorem isUnlinkedCharacters_of_isAB {i : ℕ} {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ}
    {C C' : Fin n → (x.Kˣ →* ℂˣ)} (h : IsOrderingOfConcatenation C A B) (h' : IsOrderingOfConcatenation C' A B) (u : IsUnlinkedCharacters C') : IsUnlinkedCharacters C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have key : ∀ k, C k = C' ((e.symm.trans e') k) := fun k => by
    obtain ⟨s, rfl⟩ := e.surjective k
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases s with
    | inl a => exact agree_inj (he.1 a) (he'.1 a)
    | inr a => exact agree_inj (he.2 a) (he'.2 a)
  intro k l hkl
  rw [key k, key l]
  exact u _ _ fun hh => hkl ((e.symm.trans e').injective hh)

theorem comp_of_irr {C : Fin n → (x.Kˣ →* ℂˣ)} {σ : LocalCorrespondence.Irr x n}
    (hirr : ∀ W : Submodule ℂ (GL (Fin n) x.K → ℂ), W ≤ PS C → Stab W → W = ⊥ ∨ W = PS C)
    (hc : Con C σ) : Comp C 1 fun _ => σ := by
  obtain ⟨W1, W2, h2, hf⟩ := hc
  obtain ⟨h12, s1, s2, T, T1, T2, T3⟩ := hf
  have : Nontrivial σ.V := (LocalCorrespondence.GenericIrreducibleCharacters.good σ).2.1
  obtain ⟨a, ha⟩ := exists_ne (0 : σ.V)
  obtain ⟨f, hf2, rfl⟩ : a ∈ T '' (W2 : Set (GL (Fin n) x.K → ℂ)) := T1 ▸ Set.mem_univ a
  have hf1 : f ∉ W1 := fun h => ha ((T2 f hf2).2 h)
  have e2 : W2 = PS C := (hirr W2 h2 s2).resolve_left fun h => hf1 (by
    have h0 : f = 0 := by simpa [h] using hf2
    exact h0 ▸ W1.zero_mem)
  have e1 : W1 = ⊥ := (hirr W1 (h12.trans h2) s1).resolve_right fun h => hf1 (by
    rw [h, ← e2]; exact hf2)
  subst e2 e1
  refine ⟨![⊥, PS C], rfl, rfl, fun k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact ⟨h12, s1, s2, T, T1, T2, T3⟩

theorem genSphFull_of (h1 : SphEmb) (h2 : GenericEmbeddingUnlinked) (h3 : UnlinkedPrincipalSeriesIrreducible) : ArtinGalois.PrincipalSeriesJacquet.GenSphFull := by
  unfold ArtinGalois.PrincipalSeriesJacquet.GenSphFull
  intro x n i c σ hσ hi hc ϖ χ hχ A B hAB hap C hC hcon hne
  obtain ⟨C', hC', ho, Λ, hΛ, hb⟩ := h1 x n i c σ hi hc ϖ χ hχ A B hAB hap hne
  exact comp_of_irr (h3 x n C (isUnlinkedCharacters_of_isAB hC hC' (h2 x n σ C' Λ hσ hΛ hb ho))) hcon

end ArtinGaloisProofs.GenericPrincipalSeriesReduction
