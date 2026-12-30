import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.VanishingForward

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.FiniteTranscendenceDegreeField

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LocusZeroForward

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h : ℕ} {T : ThetaVarietyData K Ω}

theorem trdeg_fin (hU : IsUniversalDomain p K k Ω) {N : ℕ} (r : Fin N → Ω) :
    Algebra.trdeg K ((IntermediateField.adjoin (k0 K k Ω) (Set.range r)).restrictScalars K) <
      Cardinal.aleph0 := by
  have hfg : (IntermediateField.adjoin (k0 K k Ω) (Set.range r)).FG := ⟨Finset.univ.image r, by simp⟩
  have : Algebra.EssFiniteType (k0 K k Ω) (IntermediateField.adjoin (k0 K k Ω) (Set.range r)) :=
    IntermediateField.essFiniteType_iff.mpr hfg
  have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have : Algebra.IsAlgebraic K (k0 K k Ω) :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).isAlgebraic
  have : FinTrdeg K (IntermediateField.adjoin (k0 K k Ω) (Set.range r)) :=
    FinTrdeg.trans K (k0 K k Ω) (IntermediateField.adjoin (k0 K k Ω) (Set.range r))
  exact trdeg_lt_aleph0 K (IntermediateField.adjoin (k0 K k Ω) (Set.range r))

theorem isAlgebraic_adjoin_ratios (hS0b : S0b) (hC0 : C0) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {m : ℕ} (hm2 : 2 ≤ m) {N : ℕ} {ψ : Fin N → T.M → Ω} (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) (m ^ 2) 0)
    (hsep : ∀ X Y (a : Ω), (∀ j, ψ j Y = a * ψ j X) → Y - X ∈ T.Λ) (j : Fin N) {y : T.M}
    (hjy : ψ j y ≠ 0) : ∀ a ∈ T.fl y,
      IsAlgebraic (IntermediateField.adjoin (k0 K k Ω) (Set.range fun i => ψ i y / ψ j y)) a := by
  have hL := closed_constants₂ hU
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  set Φ := IntermediateField.adjoin (k0 K k Ω) (Set.range fun i => ψ i y / ψ j y)
  have htr := trdeg_fin hU (fun i => ψ i y / ψ j y)
  obtain ⟨L'', hCl, hle, halg⟩ := (hC0 p K k Ω hp hU).2.2.1 (Φ.restrictScalars K) (Φ.restrictScalars K) htr htr
  have hb := fun i => hS0b p K k Ω hp hU h T hT _ hL (m ^ 2) 0 (ψ i) (by nlinarith) h0 (hψ i)
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L'', σ c = c) → σ • y - y ∈ T.Λ := by
    intro σ hσ
    have hσΦ : ∀ c ∈ Φ, σ c = c := fun c hc => hσ c (hle (le_sup_left (a := Φ.restrictScalars K) hc))
    have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσΦ c (IntermediateField.algebraMap_mem Φ ⟨c, hc⟩)
    have hg : ∀ i, ψ i (σ • y) / ψ j (σ • y) = ψ i y / ψ j y := by
      intro i
      have e := (((hb i).2.2.2 (ψ j) (hψ j)).1 y hjy).2.2 σ hσk
      simp only [Pi.div_apply] at e
      rw [e]
      exact hσΦ _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    have hjs : ψ j (σ • y) ≠ 0 := by
      intro h'
      have e := hg j
      rw [h', div_zero, div_self hjy] at e
      exact zero_ne_one e
    exact hsep y (σ • y) (ψ j (σ • y) / ψ j y) fun i => by
      have e := hg i
      rw [div_eq_div_iff hjs hjy] at e
      rw [div_mul_eq_mul_div, eq_div_iff hjy]
      linear_combination e
  intro a ha
  have haL : a ∈ L'' := ((hC0 p K k Ω hp hU).2.1 L'' hCl).2 a fun σ hσ => hT.o5f y σ (hfix σ hσ) a ha
  have := halg a haL
  rw [sup_idem] at this
  exact this

end PadicSections.G.FiniteTranscendenceDegreeField
