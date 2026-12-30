import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.ResidueFieldAlgebraic
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.FrobeniusExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.ResidueNormPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.ResidueFieldAlgClosed

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace OpenSubgroupGaloisBaseChange

theorem nf {K : Type} [Field K] [NumberField K] (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) :
    NumberField (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) := by
  have := OpenSubgroupFixedField₄.finiteDimensional_fixedField_of_isOpen₃ H hO
  exact NumberField.of_module_finite K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)

theorem ci_of {k : Type} [Field k] (p : ℕ) (hp : p.Prime) (hfin : ∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) :
    PadicSections.V.IsAlgebraicOverFiniteField k := by
  intro x
  obtain ⟨m, hm1, hm⟩ := hfin x
  have h1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨Polynomial.X ^ (p ^ m) - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]; exact_mod_cast h1
  · simp [hm]

theorem alg_of {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (h : PadicSections.V.IsAlgebraicOverFiniteField k) :
    Algebra.IsAlgebraic (ZMod p) k := by
  constructor
  intro x
  have hx : IsIntegral ℤ x := h x
  have : IsIntegral (ZMod p) x := hx.tower_top
  exact this.isAlgebraic

theorem nonempty_ringEquiv_algClosurePrimeField (p : ℕ) (hp : p.Prime) (k k' : Type) [Field k] [Field k'] (hk : Fin1.IsAlgClosureOfPrimeField p k) (hk' : Fin1.IsAlgClosureOfPrimeField p k') :
    Nonempty (k ≃+* k') := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, h2, h3⟩ := hk
  obtain ⟨h1', h2', h3'⟩ := hk'
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) k' := ZMod.algebra k' p
  have := alg_of p h3
  have := alg_of p h3'
  have : IsAlgClosure (ZMod p) k := ⟨h1, inferInstance⟩
  have : IsAlgClosure (ZMod p) k' := ⟨h1', inferInstance⟩
  exact ⟨(IsAlgClosure.equiv (ZMod p) k k').toRingEquiv⟩

theorem cast_zero_iff {L : Type} [Field L] (u : ValuationSubring L) (m : ℕ) :
    ((m : ℕ) : IsLocalRing.ResidueField u) = 0 ↔ u.valuation (m : L) < 1 := by
  rw [← map_natCast (IsLocalRing.residue u) m, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  simp

theorem fr_of {K : Type} [Field K] {p N : ℕ} {g : HE.GK K} {u : ValuationSubring (HE.Cl K)}
    (hF : HE.FrobAt g u) (hN : 1 ≤ N) (hq : GenusZeroNumberField.nrm u = p ^ N) : HE.Fr p g u N := by
  refine ⟨hN, hF.1, fun a ha => ?_⟩
  have := hF.2 a ha
  unfold GenusZeroNumberField.nrm at hq
  rwa [hq] at this

end OpenSubgroupGaloisBaseChange
end G
end PadicSections

namespace PadicSections
namespace G
namespace OpenSubgroupGaloisBaseChange

section J
variable {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K)))
  (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K)

include hO in
theorem fixedFieldGaloisMap_mem (g : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g ∈ H := by
  rw [← SetLike.mem_coe, ← (galoisGroupFixedFieldEmbedding_holds K H hO j).2.2]; exact ⟨g, rfl⟩

def openSubgroupGaloisEquiv : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃* H :=
  MulEquiv.ofBijective (MonoidHom.mk' (fun g => (⟨OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g, fixedFieldGaloisMap_mem H hO j g⟩ : H))
    (fun a b => Subtype.ext ((galoisGroupFixedFieldEmbedding_holds K H hO j).1 a b)))
    ⟨fun a b h => (galoisGroupFixedFieldEmbedding_holds K H hO j).2.1.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨g, hg⟩ := (show (y : HE.GK K) ∈ Set.range (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j) by
        rw [(galoisGroupFixedFieldEmbedding_holds K H hO j).2.2]; exact y.2)
      exact ⟨g, Subtype.ext hg⟩⟩

theorem coe_openSubgroupGaloisEquiv (g : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) : ((openSubgroupGaloisEquiv H hO j g : H) : HE.GK K) = OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g := rfl

variable {E : Type} [Group E] (π : E →* HE.GK K)

def rho : H.comap π →* HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) :=
  (openSubgroupGaloisEquiv H hO j).symm.toMonoidHom.comp (π.subgroupComap H)

theorem fixedFieldGaloisMap_rho (x : H.comap π) : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (rho H hO j π x) = π x := by
  rw [← coe_openSubgroupGaloisEquiv H hO j]
  show (((openSubgroupGaloisEquiv H hO j) ((openSubgroupGaloisEquiv H hO j).symm (π.subgroupComap H x)) : H) : HE.GK K) = π x
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem rho_eq_iff (x y : H.comap π) : rho H hO j π x = rho H hO j π y ↔ π x = π y := by
  constructor
  · intro h; rw [← fixedFieldGaloisMap_rho H hO j π x, ← fixedFieldGaloisMap_rho H hO j π y, h]
  · intro h
    apply (galoisGroupFixedFieldEmbedding_holds K H hO j).2.1.injective
    rw [fixedFieldGaloisMap_rho, fixedFieldGaloisMap_rho, h]

theorem rho_one_iff (x : H.comap π) : rho H hO j π x = 1 ↔ π x = 1 := by
  have := rho_eq_iff H hO j π x 1
  rwa [map_one, OneMemClass.coe_one, map_one] at this

theorem ker_le : π.ker ≤ H.comap π := fun x hx => by
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hx]; exact H.one_mem

theorem rho_cont [TopologicalSpace E] (hc : Continuous π) : Continuous (rho H hO j π) := by
  rw [(galoisGroupFixedFieldEmbedding_holds K H hO j).2.1.continuous_iff]
  have : (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j ∘ rho H hO j π) = fun x : H.comap π => π x := funext (fixedFieldGaloisMap_rho H hO j π)
  rw [this]; exact hc.comp continuous_subtype_val

theorem rho_surj (hr : H ≤ π.range) : Function.Surjective (rho H hO j π) := by
  intro g
  obtain ⟨e, he⟩ := hr (fixedFieldGaloisMap_mem H hO j g)
  have hm : e ∈ H.comap π := by rw [Subgroup.mem_comap, he]; exact fixedFieldGaloisMap_mem H hO j g
  refine ⟨⟨e, hm⟩, (galoisGroupFixedFieldEmbedding_holds K H hO j).2.1.injective ?_⟩
  rw [fixedFieldGaloisMap_rho]; exact he

end J

end OpenSubgroupGaloisBaseChange
end G
end PadicSections
