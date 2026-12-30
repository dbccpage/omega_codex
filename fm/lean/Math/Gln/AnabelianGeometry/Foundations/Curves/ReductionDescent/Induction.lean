import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.PlacesInTower
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem primePowerDegreeGoodReduction_zero (hB : DegreeOneGoodReduction) (l : ℕ) : PrimePowerDegreeGoodReduction l 0 := by
  intro E _ O F _ _ Fb _ _ S hset _ _ R F' _ _ _ _ _ _ hdeg _
  rw [pow_zero] at hdeg ⊢
  exact hB E O F Fb S hset R F' hdeg

theorem natCast_ne_zero_of_residueField {E : Type} [Field E] {O : ValuationSubring E} {l : ℕ}
    (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) : (l : E) ≠ 0 := by
  intro h
  apply hl0
  have h1 : (l : O) = 0 := Subtype.ext (by simpa using h)
  rw [← map_natCast (IsLocalRing.residue O) l, h1, map_zero]

theorem primePowerDegreeGoodReduction_succ (hK : PrimePowerExtensionHasKummerSubfield) (hS : TowerReductionInductionStep) (l a : ℕ)
    (ih : PrimePowerDegreeGoodReduction l a) : PrimePowerDegreeGoodReduction l (a + 1) := by
  intro E _ O F _ _ Fb _ _ S hset hl hl0 R F' _ _ _ _ _ _ hdeg hunr
  have hE : IsAlgClosed E := hset.1
  obtain ⟨K, hKG, hKdeg, y, f, hy, hadj⟩ :=
    hK E F F' l a hE hl (natCast_ne_zero_of_residueField hl0) hdeg
  obtain ⟨Fb1, _, _, _, _, R1, h1a, h1b, h1c, h1d, h1e, h1f, h1g⟩ :=
    hS E O F Fb S l hset hl hl0 R F' hunr K hKG hKdeg y f hy hadj
  have hdeg2 : Module.finrank K F' = l ^ a := by
    have hm := Module.finrank_mul_finrank F K F'
    rw [hKdeg, hdeg, pow_succ'] at hm
    exact Nat.eq_of_mul_eq_mul_left hl.pos hm
  have hu : ∀ P : HPlace E F, ∃ t, IsUnif P t := (PadicSections.V.CBaseT_base E F R.Gr.fun_F).2.1
  have hunr2 := isUnramifiedOffPlaces_of_intermediateField S hu K hunr
  obtain ⟨Fb2, _, _, _, _, R2, h2a, h2b, h2c, h2d, h2e, h2f, h2g⟩ :=
    ih E O K Fb1 (PlacesOverSet S) hset hl hl0 R1 F' hdeg2 hunr2
  letI iA : Algebra Fb Fb2 := ((algebraMap Fb1 Fb2).comp (algebraMap Fb Fb1)).toAlgebra
  haveI : IsScalarTower Fb Fb1 Fb2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI iT : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb2 :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply (IsLocalRing.ResidueField O) Fb1 Fb2,
        IsScalarTower.algebraMap_apply (IsLocalRing.ResidueField O) Fb Fb1]; rfl)
  haveI := h1e
  haveI := h2e
  have hint2 : ∀ x : Fb2, IsIntegral Fb1 x := fun x => Algebra.IsIntegral.isIntegral x
  refine ⟨Fb2, inferInstance, iA, inferInstance, iT,
    ReductionDatumCongrSet R2 (placesOverSet_intermediateField S K), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show R2.Gr.A.comap (algebraMap F F') = R.Gr.A
    rw [IsScalarTower.algebraMap_eq F K F', ← ValuationSubring.comap_comap, h2a, h1a]
  · intro P' W' P W hP hW hR
    let V : HPlace E K := PadicSections.H.YFixQuotA.res (isIntegral_over_intermediateField K) P'
    let W1 : HPlace (IsLocalRing.ResidueField O) Fb1 := PadicSections.H.YFixQuotA.res hint2 W'
    have hV := h2b P' W' V W1 rfl rfl hR
    refine h1b V W1 P W ?_ ?_ hV
    · rw [hP, IsScalarTower.algebraMap_eq F K F', ← ValuationSubring.comap_comap]; rfl
    · rw [hW, IsScalarTower.algebraMap_eq Fb Fb1 Fb2, ← ValuationSubring.comap_comap]; rfl
  · intro B hB
    have h1 : B.comap (algebraMap K F') = R1.Gr.A := by
      apply h1c
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
      exact hB
    exact h2c B h1
  · intro x hx
    have hx1 : algebraMap F K x ∈ R1.Gr.A := by
      rw [← h1a] at hx; exact hx
    show R2.Gr.red (algebraMap F F' x) = algebraMap Fb Fb2 (R.Gr.red x)
    rw [IsScalarTower.algebraMap_apply F K F', h2d _ hx1, h1d x hx,
      IsScalarTower.algebraMap_apply Fb Fb1 Fb2]
  · exact Module.Finite.trans Fb1 Fb2
  · have hm := Module.finrank_mul_finrank Fb Fb1 Fb2
    rw [h1f, h2f] at hm
    rw [← hm, pow_succ']
  · intro W' V hV hVW t ht
    let W1 : HPlace (IsLocalRing.ResidueField O) Fb1 := PadicSections.H.YFixQuotA.res hint2 W'
    have hVW1 : V.1 = W1.1.comap (algebraMap Fb Fb1) := by
      rw [hVW, IsScalarTower.algebraMap_eq Fb Fb1 Fb2, ← ValuationSubring.comap_comap]; rfl
    have hW1 : W1 ∉ R1.redSet := by
      rintro ⟨Q, ⟨P, hP, hQP⟩, hQ⟩
      exact hV ⟨P, hP, h1b Q W1 P V hQP.symm hVW1 hQ⟩
    have h1 := h1g W1 V hV hVW1 t ht
    have h2 := h2g W' W1 hW1 rfl _ h1
    rw [← IsScalarTower.algebraMap_apply] at h2
    exact h2

theorem prime_power_degree_good_reduction_of_parts (hB : DegreeOneGoodReduction) (hK : PrimePowerExtensionHasKummerSubfield)
    (hS : TowerReductionInductionStep) (l : ℕ) : ∀ a, PrimePowerDegreeGoodReduction l a
  | 0 => primePowerDegreeGoodReduction_zero hB l
  | a + 1 => primePowerDegreeGoodReduction_succ hK hS l a (prime_power_degree_good_reduction_of_parts hB hK hS l a)

end G
end PadicSections
