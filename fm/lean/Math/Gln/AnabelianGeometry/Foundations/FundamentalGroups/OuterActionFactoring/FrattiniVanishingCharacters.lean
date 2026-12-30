import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniFromCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.StabilizerStable

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA]
  [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

theorem exists_extension_through_towerEmbedding (hExt : TowerAutomorphismExtension) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA)
    (hAlg : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hlk : (l : k) ≠ 0) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (s : towerGaloisGroup₂ k L A l S) :
    ∃ h₀ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), ∀ y, h₀ (io y) = io (s y) := by
  obtain ⟨⟨τ, hτio, hτA⟩, -⟩ := hExt k L A F AA l hB hAA hAlg hl hlk S hS io hio
    (RingEquiv.refl A) s.toRingEquiv
    (fun a => ⟨a, rfl, s.commutes a⟩) (fun a => ⟨a, rfl, s.symm.commutes a⟩)
    (fun c => ⟨c, rfl⟩) (fun c => ⟨c, rfl⟩)
    (fun V hV V' hVV' => by
      have e : V' = V := Subtype.ext (by ext a; exact (hVV' a a rfl).symm)
      rw [e]; exact hV)
  have hfix : ∀ f : F, τ (algebraMap F _ f) = algebraMap F _ f := by
    intro f
    let Q : Subfield F := RingHom.eqLocusField (τ.toRingHom.comp (algebraMap F _))
      (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    exact mem_subfield_of_adjoin_eq_top (L := L) (A := A) hB.2.2.2.2.2.2 Q (fun a => by
        change τ _ = _; rw [hτA]; rfl)
      (fun a => by
        change τ _ = _
        rw [← hio, hτio]
        congr 1
        exact s.commutes a) f
  exact ⟨AlgEquiv.ofRingEquiv (f := τ) hfix, fun y => hτio y⟩

theorem conj_lift_fixes_characters_trivial_on_kernel (hExt : TowerAutomorphismExtension) : LiftConjPreservesCharVanishingOnJ := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hlk hCI S hS io hio si τ hτ χ _ hχJ
    g g' hgg
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  let s : towerGaloisGroup₂ k L A l S := si.restrictNormal (twT k L A l S)
  have hs : ∀ y : twT k L A l S, ((s y : twT k L A l S) : A) = si (y : A) := fun y =>
    AlgEquiv.restrictNormal_commutes si _ y
  have hτs : ∀ y, τ (io y) = io (s y) := fun y => hτ.1 y (s y) (hs y)
  have hτs' : ∀ y, τ.symm (io y) = io (s.symm y) := fun y => by
    rw [RingEquiv.symm_apply_eq, hτs, AlgEquiv.apply_symm_apply]
  obtain ⟨h₀, hh₀⟩ := exists_extension_through_towerEmbedding hExt hB hAA hAlg hl hlk hS.1 io hio s
  have hh₀' : ∀ y, h₀.symm (io y) = io (s.symm y) := fun y => by
    rw [AlgEquiv.symm_apply_eq, hh₀, AlgEquiv.apply_symm_apply]
  set g₁ := h₀ * g * h₀⁻¹ with hg₁
  have hagree : ∀ y, g' (io y) = g₁ (io y) := by
    intro y
    obtain ⟨y'', hy''⟩ := CRdFacRed_ioStable io hio g (s.symm y)
    rw [hgg (io y), hτs', hy'', hτs]
    change _ = h₀ (g (h₀.symm (io y)))
    rw [hh₀', hy'', hh₀]
  have hJ : g₁⁻¹ * g' ∈ EmbeddingFixingSubgroup io := by
    intro y
    change g₁.symm (g' (io y)) = io y
    rw [hagree, AlgEquiv.symm_apply_apply]
  have e : g' = g₁ * (g₁⁻¹ * g') := by group
  rw [e, map_mul, hχJ _ hJ, mul_one, hg₁, map_mul, map_mul, map_inv,
    mul_comm (χ h₀) (χ g), mul_assoc, mul_inv_cancel, mul_one]

end G
end PadicSections
