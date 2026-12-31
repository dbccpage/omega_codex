import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.LocalisationFormula
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {K J A : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq J] [CommRing A] {p d : ℕ} [Fact p.Prime]
  {P : Set (Pl K)} {χ : Kˣ →* A} (κ : Kron p d P χ) (odd : p ≠ 2) (side : IsSide p d P) {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ p) (one : ∀ a, (p : A) ∣ χ a - 1)
include odd side hζ one

theorem EulerLocalisation.hyp : EulerLocalisation.Hyp p d P χ ζ (Ideal.Quotient.mk (.span {(p : A)})) (κ.c J) ∧
    ∀ a, Ideal.Quotient.mk (.span {(p : A)}) a = 1 ↔ (p : A) ∣ a - 1 := by
  have ker : ∀ a, Ideal.Quotient.mk (.span {(p : A)}) a = 1 ↔ (p : A) ∣ a - 1 := fun a =>
    (Ideal.Quotient.mk_eq_one_iff_sub_mem a).trans Ideal.mem_span_singleton
  refine ⟨⟨κ.cocycle J, odd, side, hζ, fun a => (ker _).2 (one a), fun b => ?_⟩, ker⟩
  rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.mk_singleton_self, zero_mul]

theorem monic_all (F : Submodule K (J → K)) : IsMonic P p (Fintype.card J * d) (κ.c J) F :=
  let ⟨h, ker⟩ := EulerLocalisation.hyp (J := J) κ odd side hζ one
  h.monic ker (κ.monic J) F

theorem euler (F : Submodule K (J → K)) : ∃ z : List (ZMod p) →₀ ℤ,
    (∀ h : List (ZMod p) → ZMod p, h [] = 0 → (∀ s, h (s.map (· + 1)) = h s) → z.sum (fun s n => n * cob h s) = 0) ∧
    ∀ U, IsTest .univ U → 0 ∈ U → act P (GeneralLinearGroup.scalar J ζ) '' U = U →
      (p : A) ∣ z.sum (fun s n => n * κ.c J (s.map fun i => ((GeneralLinearGroup.scalar J (ζ ^ i.val), F), 0)) U) - 1 := by
  obtain ⟨h, ker⟩ := EulerLocalisation.hyp (J := J) κ odd side hζ one
  obtain ⟨m, hm⟩ := h.exists_eul ker (κ.monic J)
  obtain ⟨z, hz⟩ : ∃ z : List (ZMod p) →₀ ℤ, ∀ (R : Type) [CommRing R] (g : List (ZMod p) → R),
      z.sum (fun s n => n * g s) = m • EulerLocalisation.E p (Fintype.card J * d / 2) g := by
    refine ⟨m • EulerLocalisation.E p (Fintype.card J * d / 2) (Finsupp.single · (1 : ℤ)), fun R _ g => ?_⟩
    have := EulerLocalisation.map_E (Finsupp.linearCombination ℤ g).toAddMonoidHom (Fintype.card J * d / 2) (Finsupp.single · (1 : ℤ))
    simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul] at this
    rw [← this, ← map_smul (Finsupp.linearCombination ℤ g), Finsupp.linearCombination_apply]
    simp only [zsmul_eq_mul]
  refine ⟨z, fun g g0 inv => ?_, fun U u z0 st => ?_⟩
  · rw [hz]
    exact smul_eq_zero_of_right _ (EulerLocalisation.E_D (β := g) (by simp) g0 (funext inv) _)
  · rw [hz, ← ker, map_zsmul, ← hm F U u z0 (Set.ext_iff.1 ((EulerLocalisation.image_sc ζ U).symm.trans st))]
    unfold EulerLocalisation.eul EulerLocalisation.sc
    exact congrArg _ (EulerLocalisation.map_E (p := p) (Ideal.Quotient.mk (.span {(p : A)})).toAddMonoidHom (Fintype.card J * d / 2) _)

end ArtinAllFields.Kron
