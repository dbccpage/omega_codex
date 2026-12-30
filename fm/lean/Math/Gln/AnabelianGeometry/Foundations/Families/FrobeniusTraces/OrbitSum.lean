import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.PowerSumsOfRoots
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.TraceDifference
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.CharacterSumOverRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueDifference.TraceReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open MulAction

open Classical in
def NthRootsSumElement (d : ℕ) (γ : Qbˣ) : UnitsGroupRing₂ :=
  ((Polynomial.nthRoots d (γ : Qb)).map fun ρ =>
    if h : ρ = 0 then (0 : UnitsGroupRing₂) else MonoidAlgebra.single (Units.mk0 ρ h) (1 : ℤ)).sum

theorem sum_groupRingPowerMap_nthRootsSumElement (d j : ℕ) (hd : 0 < d) (γ : Qbˣ) :
    groupRingSumHom (groupRingPowerMap j (NthRootsSumElement d γ)) = if d ∣ j then (d : Qb) * (γ : Qb) ^ (j / d) else 0 := by
  rw [← sum_pow_nthRoots_eq d j hd (γ : Qb)]
  unfold NthRootsSumElement
  rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro ρ hρ
  have h0 : ρ ≠ 0 := by
    intro h
    rw [Polynomial.mem_nthRoots hd, h, zero_pow hd.ne'] at hρ
    exact γ.ne_zero hρ.symm
  simp only [Function.comp, dif_neg h0, groupRingPowerMap, groupRingSumHom, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]
  simp [MonoidAlgebra.lift_single]


open Classical in
theorem orbitSum_powerSum_eq {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) (γ : Z → Qbˣ) (hγ : ∀ x, γ (σ x) = γ x)
    (j : ℕ) :
    groupRingSumHom (groupRingPowerMap j (∑ q : orbitRel.Quotient (Subgroup.zpowers σ) Z,
        NthRootsSumElement (Function.minimalPeriod σ q.out) (γ q.out))) =
      ∑ x, if Function.minimalPeriod σ x ∣ j then
        ((γ x : Qbˣ) : Qb) ^ (j / Function.minimalPeriod σ x) else 0 := by
  classical
  have hd : ∀ x, Fintype.card (orbit (Subgroup.zpowers σ) x) = Function.minimalPeriod σ x :=
    fun x => card_orbit_zpowers_eq_minimalPeriod σ x
  have hpos : ∀ x, 0 < Function.minimalPeriod σ x := by
    intro x; rw [← hd x]; haveI : Nonempty (orbit (Subgroup.zpowers σ) x) := ⟨⟨x, mem_orbit_self x⟩⟩
    exact Fintype.card_pos
  have hdσ : ∀ x, Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := by
    intro x
    rw [← hd, ← hd]
    have : orbit (Subgroup.zpowers σ) (σ x) = orbit (Subgroup.zpowers σ) x := by
      apply orbit_eq_iff.2
      exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
    exact Fintype.card_congr (CompatibilityTheory.Equiv.setCongr this)
  rw [map_sum, map_sum]
  rw [sum_orbits_eq_sum_inv_card_orbit_smul σ (fun x => groupRingSumHom (groupRingPowerMap j (NthRootsSumElement (Function.minimalPeriod σ x) (γ x))))
    (fun x => by simp only [hdσ, hγ])]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [sum_groupRingPowerMap_nthRootsSumElement _ _ (hpos x)]
  have hc : (Fintype.card (orbit (Subgroup.zpowers σ) x) : ℚ) = (Function.minimalPeriod σ x : ℚ) := by
    exact_mod_cast (by convert hd x)
  rw [hc]
  split_ifs
  · rw [Rat.smul_def, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (hpos x).ne' : (Function.minimalPeriod σ x : Qb) ≠ 0), one_mul]
  · rw [smul_zero]

theorem coe_residueUnit_eq_residue₂ (PP : ValuationSubring Qb) (x : Qbˣ) (h : PP.valuation (x : Qb) = 1) (hx : (x : Qb) ∈ PP) :
    ((unitResidue₂ PP x h : (IsLocalRing.ResidueField PP)ˣ) : IsLocalRing.ResidueField PP) =
      IsLocalRing.residue PP ⟨x, hx⟩ := by
  rfl

theorem valuation_eq_one_of_pow_eq_one₁₂ (PP : ValuationSubring Qb) (ρ : Qb) (N : ℕ) (hN : 1 ≤ N) (h : ρ ^ N = 1) :
    PP.valuation ρ = 1 := by
  have : PP.valuation ρ ^ N = 1 := by rw [← map_pow, h, map_one]
  rcases pow_eq_one_iff.1 this with h' | h'
  · exact h'
  · omega

open Polynomial in
theorem roots_X_pow_sub_residue_eq_pmap_nthRoots (PP : ValuationSubring Qb) (d : ℕ) (hd : 0 < d) (γ : Qb) (hγ : γ ∈ PP)
    (hS : ∀ ρ ∈ nthRoots d γ, ρ ∈ PP) (hcard : Multiset.card (nthRoots d γ) = d) :
    (X ^ d - C (IsLocalRing.residue PP ⟨γ, hγ⟩)).roots =
      (nthRoots d γ).pmap (fun ρ h => IsLocalRing.residue PP ⟨ρ, h⟩) hS := by
  set S := nthRoots d γ with hSdef
  have hmon : (X ^ d - C γ : Qb[X]).Monic := monic_X_pow_sub_C γ hd.ne'
  have hsplit : (S.map fun a => X - C a).prod = X ^ d - C γ := by
    apply prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    rw [natDegree_X_pow_sub_C]; exact hcard
  set S' : Multiset PP := S.pmap (fun ρ h => (⟨ρ, h⟩ : PP)) hS with hS'
  have hmapS : S'.map (fun a : PP => (a : Qb)) = S := by
    rw [hS', Multiset.map_pmap]
    exact (Multiset.pmap_eq_map _ _ _ _).trans (Multiset.map_id' S)
  have hPP : (S'.map fun a => X - C a).prod = X ^ d - C (⟨γ, hγ⟩ : PP) := by
    apply Polynomial.map_injective PP.subtype Subtype.val_injective
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    have : ((Polynomial.map PP.subtype) ∘ fun a : PP => X - C a) = (fun a : Qb => X - C a) ∘ (fun a : PP => (a : Qb)) := by
      funext a; simp
    rw [this, ← Multiset.map_map, hmapS, hsplit]
    simp
  have hk : (S'.map fun a => X - C (IsLocalRing.residue PP a)).prod =
      X ^ d - C (IsLocalRing.residue PP ⟨γ, hγ⟩) := by
    have := congrArg (Polynomial.map (IsLocalRing.residue PP)) hPP
    rw [Polynomial.map_multiset_prod, Multiset.map_map] at this
    simpa using this
  rw [← hk]
  have : (S'.map fun a => X - C (IsLocalRing.residue PP a)) =
      (S'.map (IsLocalRing.residue PP)).map (fun a => X - C a) := by rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C, hS', Multiset.map_pmap]

theorem card_nthRoots_eq_of_ne_zero (d : ℕ) (hd : 0 < d) (γ : Qb) (hγ : γ ≠ 0) :
    Multiset.card (Polynomial.nthRoots d γ) = d := by
  haveI : NeZero (d : ℚ) := ⟨by exact_mod_cast hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) d
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq γ hd
  rw [hζ.nthRoots_eq hα, Multiset.card_map, Multiset.card_range]

open Polynomial in
theorem character_orbitElement_eq_sum_roots (PP : ValuationSubring Qb) (d : ℕ) (hd : 0 < d) (γ : Qbˣ) (N : ℕ) (hN : 1 ≤ N)
    (hγN : γ ^ N = 1) (hγ : PP.valuation (γ : Qb) = 1) (te : (IsLocalRing.ResidueField PP)ˣ →* ℂˣ) :
    CharacterGroupRingMap te (uMap PP (NthRootsSumElement d γ)) =
      ((X ^ d - C ((unitResidue₂ PP γ hγ : (IsLocalRing.ResidueField PP)ˣ) : IsLocalRing.ResidueField PP)).roots.map
        (UnitCharExtendZero te)).sum := by
  classical
  have hγ1 : (γ : Qb) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, hγN, Units.val_one]
  have hroot : ∀ ρ ∈ nthRoots d (γ : Qb), ρ ^ (d * N) = 1 := by
    intro ρ hρ; rw [mem_nthRoots hd] at hρ; rw [pow_mul, hρ, hγ1]
  have hv : ∀ ρ ∈ nthRoots d (γ : Qb), PP.valuation ρ = 1 := fun ρ hρ =>
    valuation_eq_one_of_pow_eq_one₁₂ PP ρ (d * N) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd.ne' (by omega))) (hroot ρ hρ)
  have hS : ∀ ρ ∈ nthRoots d (γ : Qb), ρ ∈ PP := fun ρ hρ => (PP.valuation_le_one_iff ρ).1 (le_of_eq (hv ρ hρ))
  have hne : ∀ ρ ∈ nthRoots d (γ : Qb), ρ ≠ 0 := by
    intro ρ hρ h; have := hv ρ hρ; rw [h, map_zero] at this; exact zero_ne_one this
  have hγPP : (γ : Qb) ∈ PP := (PP.valuation_le_one_iff _).1 (le_of_eq hγ)
  rw [coe_residueUnit_eq_residue₂ PP γ hγ hγPP, roots_X_pow_sub_residue_eq_pmap_nthRoots PP d hd (γ : Qb) hγPP hS
    (card_nthRoots_eq_of_ne_zero d hd _ γ.ne_zero)]
  unfold NthRootsSumElement
  let uH : UnitsGroupRing₂ →+ MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ :=
    AddMonoidHom.mk' (uMap PP) (CharpolyTraceReduction.uMap_add PP)
  change CharacterGroupRingMap te (uH _) = _
  rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map, Multiset.map_pmap]
  rw [← Multiset.pmap_eq_map (fun ρ => ρ ∈ PP) _ _ hS]
  congr 1
  apply Multiset.pmap_congr
  intro ρ hρ h1 h2
  simp only [Function.comp, dif_neg (hne ρ hρ)]
  have hv' : PP.valuation ((Units.mk0 ρ (hne ρ hρ) : Qbˣ) : Qb) = 1 := by simpa using hv ρ hρ
  change CharacterGroupRingMap te (uMap PP (MonoidAlgebra.single (Units.mk0 ρ (hne ρ hρ)) 1)) = _
  rw [CharpolyTraceReduction.uMap_single, if_pos hv', characterGroupRingMap_single]
  have hfr : CharpolyTraceReduction.fR PP (Units.mk0 ρ (hne ρ hρ)) = unitResidue₂ PP _ hv' := by
    unfold CharpolyTraceReduction.fR; rw [dif_pos hv']
  have hres : IsLocalRing.residue PP ⟨ρ, h2⟩ =
      ((unitResidue₂ PP (Units.mk0 ρ (hne ρ hρ)) hv' : (IsLocalRing.ResidueField PP)ˣ) : IsLocalRing.ResidueField PP) :=
    (coe_residueUnit_eq_residue₂ PP _ hv' h2).symm
  rw [hres, hfr]
  unfold UnitCharExtendZero
  rw [dif_neg (Units.ne_zero _)]
  simp

theorem perm_minimalPeriod_pos {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) (x : Z) : 0 < Function.minimalPeriod σ x := by
  classical
  rw [← card_orbit_zpowers_eq_minimalPeriod σ x]
  haveI : Nonempty (orbit (Subgroup.zpowers σ) x) := ⟨⟨x, mem_orbit_self x⟩⟩
  exact Fintype.card_pos

theorem minimalPeriod_perm_apply {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) (x : Z) :
    Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := by
  classical
  rw [← card_orbit_zpowers_eq_minimalPeriod, ← card_orbit_zpowers_eq_minimalPeriod]
  have : orbit (Subgroup.zpowers σ) (σ x) = orbit (Subgroup.zpowers σ) x :=
    orbit_eq_iff.2 ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
  exact Fintype.card_congr (CompatibilityTheory.Equiv.setCongr this)

open Classical Polynomial in
theorem orbitSum_eq_weighted_sum_points (PP : ValuationSubring Qb) {Z : Type} [Fintype Z] (σ : Equiv.Perm Z)
    (γ : Z → Qbˣ) (hγ : ∀ x, γ (σ x) = γ x) (hroot : ∀ x, ∃ N, 1 ≤ N ∧ γ x ^ N = 1)
    (hv : ∀ x, PP.valuation ((γ x : Qbˣ) : Qb) = 1) (te : (IsLocalRing.ResidueField PP)ˣ →* ℂˣ) :
    CharacterGroupRingMap te (uMap PP (∑ q : orbitRel.Quotient (Subgroup.zpowers σ) Z,
        NthRootsSumElement (Function.minimalPeriod σ q.out) (γ q.out))) =
      ∑ x, ((Function.minimalPeriod σ x : ℂ))⁻¹ *
        ((X ^ Function.minimalPeriod σ x - C ((unitResidue₂ PP (γ x) (hv x) : (IsLocalRing.ResidueField PP)ˣ) :
          IsLocalRing.ResidueField PP)).roots.map (UnitCharExtendZero te)).sum := by
  let uH : UnitsGroupRing₂ →+ MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ :=
    AddMonoidHom.mk' (uMap PP) (CharpolyTraceReduction.uMap_add PP)
  change CharacterGroupRingMap te (uH _) = _
  rw [map_sum, map_sum]
  set f : Z → ℂ := fun x => CharacterGroupRingMap te (uMap PP (NthRootsSumElement (Function.minimalPeriod σ x) (γ x)))
    with hfdef
  have hf : ∀ x, f (σ x) = f x := fun x => by simp only [hfdef, minimalPeriod_perm_apply, hγ]
  change ∑ q : orbitRel.Quotient (Subgroup.zpowers σ) Z, f q.out = _
  refine Eq.trans (b := ∑ x, ((Fintype.card (orbit (Subgroup.zpowers σ) x) : ℚ)⁻¹) • f x) ?_ ?_
  · convert sum_orbits_eq_sum_inv_card_orbit_smul σ f hf
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [hfdef]
  obtain ⟨N, hN, hγN⟩ := hroot x
  rw [character_orbitElement_eq_sum_roots PP _ (perm_minimalPeriod_pos σ x) (γ x) N hN hγN (hv x) te]
  have hc : (Fintype.card (orbit (Subgroup.zpowers σ) x) : ℚ) = (Function.minimalPeriod σ x : ℚ) := by
    exact_mod_cast (by convert card_orbit_zpowers_eq_minimalPeriod σ x)
  rw [hc, Rat.smul_def]
  push_cast
  rfl

end HR
end G
end PadicSections
