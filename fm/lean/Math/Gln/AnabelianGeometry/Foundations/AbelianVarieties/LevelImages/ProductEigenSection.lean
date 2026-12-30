import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ProductOfTranslates
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.EigenspaceMonotone

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem const_mem (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A)
    {g₁ g₂ : T.M → Ω} (h1 : g₁ ∈ T.Sec L n A) (h2 : g₂ ∈ T.Sec L n A) {c : Ω}
    (hc : g₁ = c • g₂) (hg : g₂ ≠ 0) : c ∈ L := by
  by_cases hc0 : c = 0
  · rw [hc0]; exact L.zero_mem
  obtain ⟨X, hX⟩ := Function.ne_iff.1 hg
  have hRg := (hS0b p K k Ω hp hU h T hT L hL n A g₁ hn hA h1).2.2.2 g₂ h2
  have key := (hRg.1 X hX).2.2
  refine ((c0_of p K k Ω hp hU).2.1 L hL).2 c fun σ hσ => ?_
  have e := key σ hσ
  have hv : ∀ Z, g₂ Z ≠ 0 → (g₁ / g₂) Z = c := fun Z hZ => by
    rw [Pi.div_apply, hc, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [hv X hX] at e
  by_cases hσX : g₂ (σ • X) = 0
  · have : (g₁ / g₂) (σ • X) = 0 := by rw [Pi.div_apply, hσX, div_zero]
    rw [this] at e
    exact absurd ((map_eq_zero_iff σ σ.injective).1 e.symm) hc0
  · rw [hv _ hσX] at e
    exact e.symm

theorem eigenSections_base_subset (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hβ : T.IsFixedOverSubfield (k0 K k Ω) β) (hν : 2 ≤ ν)
    (hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω)) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hkL : k0 K k Ω ≤ L) {e : ℕ}
    (he : 1 ≤ e) : EigenSectionsOfSquareLevel T ν W β f (k0 K k Ω) e ⊆ EigenSectionsOfSquareLevel T ν W β f L e := by
  intro F ⟨hF, hE⟩
  have h2 : 2 ≤ e ^ 2 * ν := le_trans hν (Nat.le_mul_of_pos_left ν (pow_pos he 2))
  exact ⟨(hS0b p K k Ω hp hU h T hT _ hk0 _ _ F h2 (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hβ _) hF).2.1 L hL hkL, hE⟩

theorem prod_translates_mem_eigenSections (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l ν W β f)
    (hMi : IsStableMaximalIsotropic T ν W) (hν : 2 ≤ ν) (hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω))
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hkL : k0 K k Ω ≤ L) {e : ℕ} (he : 1 ≤ e)
    (B : Fin (e ^ 2) → T.M) (hB : ∀ i, T.IsFixedOverSubfield L (B i)) (hB0 : ∑ i, B i = 0) :
    (fun Y => ∏ i, f (Y + B i)) ∈ EigenSectionsOfSquareLevel T ν W β f L e := by
  obtain ⟨hβ, -, hfS, hf0, hW, -⟩ := hSy
  have hfL : f ∈ T.Sec L ν (ν • β) :=
    ((hS0b p K k Ω hp hU h T hT _ hk0 ν (ν • β) f hν (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hβ ν) hfS).2.1) L hL hkL
  have hβL : T.IsFixedOverSubfield L (ν • β) := fun σ hσ =>
    PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hβ ν σ fun c hc => hσ c (hkL hc)
  have hne : (Finset.univ : Finset (Fin (e ^ 2))).Nonempty := by
    refine ⟨⟨0, ?_⟩, Finset.mem_univ _⟩
    exact pow_pos he 2
  refine ⟨?_, fun w hw a ha => ?_⟩
  · have := PadicSections.G.SectionProductEigenvector.prod_sec hS0a hS0c hp hU hT hL hν hβL hfL B hB Finset.univ hne
    rw [Finset.card_univ, Fintype.card_fin, hB0, smul_zero, add_zero, ← mul_smul] at this
    exact this
  · have hwT : w ∈ T.TorsionPreimageSubgroup ν := ((hMi.1 w).1 hw).1
    have := PadicSections.G.SectionProductEigenvector.prod_eig hwT ha B Finset.univ hB0
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this

end PadicSections.G.EigenspaceMonotone
