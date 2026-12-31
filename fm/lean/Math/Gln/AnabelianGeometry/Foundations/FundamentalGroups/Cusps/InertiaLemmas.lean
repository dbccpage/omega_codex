import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaAtCusp
import Gln.AnabelianGeometry.Foundations.Parts.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.WildInertiaQuotient
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.InertiaGroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace WildInertiaFrobenius

open scoped Topology

variable {K : Type} [Field K]

theorem wildPro (p : ℕ) [Fact p.Prime] {ka : Type} [Field ka] [Finite ka] [Algebra ka K] [CharP K p]
    (hK : B.IsFunField ka K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) (g : HE.GK K)
    (hg : IsWildInertia g w) (U : Set (HE.GK K)) (hU : U ∈ 𝓝 (1 : HE.GK K)) :
    ∃ n : ℕ, g ^ (p ^ n) ∈ U := by
  have hka : CharP ka p := (algebraMap ka K).charP (algebraMap ka K).injective p
  have hS : IsFiniteFunctionFieldSetting p ka K (HE.Cl K) :=
    ⟨Fact.out, inferInstance, hka, hK, inferInstance⟩
  have hW : IsWildInertiaElement w (g : GaloisClosureAutGroup K (HE.Cl K)) := by
    refine ⟨⟨?_, hg.1.2⟩, hg.2⟩
    ext a
    change g.symm a ∈ w ↔ a ∈ w
    have := hg.1.1 (g.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hpro := wildInertiaIsProP_holds p ka K (HE.Cl K) hS w hw g hW
  obtain ⟨S, hfin, hSU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  choose n hn using fun i => hpro ((Module.finBasis K S i : S) : HE.Cl K)
  refine ⟨∑ i, n i, hSU ?_⟩
  change _ ∈ S.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  apply fixes_intermediateField_of_fixes_finBasis S
  intro i
  have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' hle, pow_add, pow_mul]
  exact algEquiv_pow_apply_eq_of_apply_eq _ _ (hn i) _

theorem actEq {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : ∀ a, g a ∈ w ↔ a ∈ w) :
    HE.act g w = w := by
  ext a
  change g.symm a ∈ w ↔ a ∈ w
  have := h (g.symm a)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem tame (p : ℕ) {w : ValuationSubring (HE.Cl K)} {φ i : HE.GK K} {n : ℕ} (hφ : HE.Fr p φ w n)
    (hi : HE.InertAt i w) : IsWildInertia ((i ^ (p ^ n))⁻¹ * (φ * i * φ⁻¹)) w := by
  have hc : HE.InertAt (φ * i * φ⁻¹) w := by
    have := InertiaConjugationOpen.inert_conj φ i w hi
    rwa [actEq hφ.2.1] at this
  have hIq : HE.InertAt (i ^ (p ^ n))⁻¹ w := (inertiaSubgroupAt w).inv_mem ((inertiaSubgroupAt w).pow_mem hi _)
  refine ⟨(inertiaSubgroupAt w).mul_mem hIq hc, fun a ha => ?_⟩
  have key := PuncturedLineFrobeniusOrbits.valuation_inertia_pow_sub_conj_lt w (p ^ n) hφ.2.1 hφ.2.2 hi ha
  have hinv : (i ^ (p ^ n))⁻¹ ((i ^ (p ^ n)) a) = a := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have e : ((i ^ (p ^ n))⁻¹ * (φ * i * φ⁻¹)) a * a⁻¹ - 1 =
      (i ^ (p ^ n))⁻¹ ((φ * i * φ⁻¹) a - (i ^ (p ^ n)) a) * a⁻¹ := by
    rw [map_sub, hinv, AlgEquiv.mul_apply]
    field_simp
  rw [e, map_mul, map_inv₀, PuncturedLineFrobeniusOrbits.valuation_apply_of_inertAt w hIq, Valuation.map_sub_swap]
  have hpos : 0 < w.valuation a := (Valuation.pos_iff _).2 ha
  rw [← div_eq_mul_inv]
  exact (div_lt_one₀ hpos).2 key

theorem frobIn (p : ℕ) [Fact p.Prime] {ka : Type} [Field ka] [Finite ka] [Algebra ka K] [CharP K p]
    (hK : B.IsFunField ka K) (H : Subgroup (HE.GK K)) (hH : IsOpen (H : Set (HE.GK K)))
    (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) : ∃ φ ∈ H, ∃ n, HE.Fr p φ w n := by
  obtain ⟨d, -, g, hg⟩ := PlaceFrobeniusOrbits.frEx p hK w hw
  haveI : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  haveI : Finite (HE.GK K ⧸ H) := Subgroup.quotient_finite_of_isOpen _ hH
  obtain ⟨k, hk, -, hgk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := H)) g
  exact ⟨g ^ k, hgk, d * k, ProSigmaTower.FrobeniusPowerAtPlace.fr_pow p g w d k hg hk⟩

theorem inertConst (p : ℕ) [Fact p.Prime] [CharP K p] {w : ValuationSubring (HE.Cl K)} {i : HE.GK K}
    (hi : HE.InertAt i w) : ∀ c ∈ HE.kSet (K := K) p, i c = c :=
  fun _ hc => inertAt_fixes_constants Fact.out hi hc

end WildInertiaFrobenius
end AffineCurveCorrespondences
end G
end PadicSections
