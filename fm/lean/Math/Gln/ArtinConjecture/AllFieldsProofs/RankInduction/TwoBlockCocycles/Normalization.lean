import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.OffBlockCoordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

theorem sep_of_distinct (g : Γ) (hd : ∀ i l, i ≠ l → (X g).y i i ≠ (X g).y l l) :
    (toMat 0 (X g).y).charpoly.Separable := by
  have htri : (Up (X g)).IsUpperTriangular := fun i l hil => by rw [Up_apply, if_neg (not_le.2 (show l < i from hil))]
  show (Up (X g)).charpoly.Separable
  rw [charpoly_of_isUpperTriangular _ htri, Polynomial.separable_prod_X_sub_C_iff']
  intro i _ l _ heq; by_contra hne; rw [Up_diag, Up_diag] at heq; exact hd i l hne heq

theorem diag_hγ (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0) (h : Γ) (m : ℕ) (i : Fin (n + 1)) :
    (X (h * γ ^ m)).y i i = (X h).y i i * (X γ).y i i ^ m := by
  rw [← Up_diag, Up_hγ X γ hγ, mul_diagonal, Up_diag]

theorem eventually_diag_entries_distinct (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
    (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i) (h : Γ) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ i l, i ≠ l → (X (h * γ ^ m)).y i i ≠ (X (h * γ ^ m)).y l l := by
  classical
  have hM : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ M : ℕ, ∀ m, M ≤ m → p.1 ≠ p.2 →
      (X h).y p.1 p.1 * (X γ).y p.1 p.1 ^ m ≠ (X h).y p.2 p.2 * (X γ).y p.2 p.2 ^ m := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun _ _ h' => absurd hp h'⟩
    · obtain ⟨M, hM⟩ := eventually_ne ((X h).y p.1 p.1) ((X h).y p.2 p.2) ((X γ).y p.1 p.1) ((X γ).y p.2 p.2)
        (diag_ne_zero X h _) (d_ne_zero X γ hind _) (fun r hr => d_pow_ne X γ hind hp r hr)
      exact ⟨M, fun m hm _ => hM m hm⟩
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm i l hne heq => ?_⟩
  rw [diag_hγ X γ hγ, diag_hγ X γ hγ] at heq
  exact hM (i, l) m (le_trans (Finset.le_sup (Finset.mem_univ _)) hm) hne heq

section cocycle
variable (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)

include hy hinv in
theorem cocycle_edgeCentral_eq_zero (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
    (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
    (hyγ : ∀ a ∈ hMod' C k, y γ a = 0) (h : Γ) : y h (edgeElement C k) = 0 := by
  obtain ⟨m0, hm0⟩ := eventually_diag_entries_distinct X γ hγ hind h
  have := hinv (h * γ ^ m0) (sep_of_distinct X _ (hm0 m0 le_rfl)) (edgeElement C k) edgeCentral_mem_hMod (act_edgeCentral X _)
  rwa [y_pow X y hy γ hyγ h m0 edgeCentral_mem_hMod] at this

include hinv in
theorem normalize (γ : Γ) (hγsep : (toMat 0 (X γ).y).charpoly.Separable) :
    ∃ φ0 : MatrixVectorAlgebra n k × k →ₗ[k] E, ∀ a ∈ hMod' C k, y γ a = φ0 (act X γ a) - φ0 a := by
  let H := hMod' C k
  let T : H →ₗ[k] (MatrixVectorAlgebra n k × k) := (act X γ - LinearMap.id) ∘ₗ H.subtype
  let f : H →ₗ[k] E := y γ ∘ₗ H.subtype
  have hker : LinearMap.ker T ≤ LinearMap.ker f := fun a ha => by
    simp only [LinearMap.mem_ker, T, f, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.subtype_apply, sub_eq_zero] at ha ⊢
    exact hinv γ hγsep a a.2 ha
  let g : LinearMap.range T →ₗ[k] E := ((LinearMap.ker T).liftQ f hker) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend g
  refine ⟨ψ, fun a ha => ?_⟩
  have h1 : ψ (act X γ a - a) = g ⟨T ⟨a, ha⟩, LinearMap.mem_range_self T _⟩ := by
    rw [← hψ]; rfl
  have h2 : g ⟨T ⟨a, ha⟩, LinearMap.mem_range_self T _⟩ = f ⟨a, ha⟩ := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show (⟨T ⟨a, ha⟩, LinearMap.mem_range_self T _⟩ : LinearMap.range T) = T.quotKerEquivRange (Submodule.Quotient.mk ⟨a, ha⟩)
      from rfl, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  rw [← map_sub, h1, h2]; rfl

end cocycle

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
