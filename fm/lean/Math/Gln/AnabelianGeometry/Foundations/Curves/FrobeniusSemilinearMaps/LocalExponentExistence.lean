import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.DecompositionRestriction
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ExistenceStatements
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.UnitCoefficientStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.PlaceCount.ResidueDegrees
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace KappaExistenceDiscretePlaces

open InverseFrobeniusLinearOrders B

theorem disc {k L : Type} [Field k] [Field L] [Algebra k L] (hL : IsFunField k L) (P : HPlace k L)
    {t : L} (ht : IsUnif P t) : ∀ c : L, c ≠ 0 → ∃ m : ℤ, P.1.valuation c = (P.1.valuation t) ^ m := by
  have hin : ∀ c : L, c ∈ P.1 → c ≠ 0 → ∃ m : ℤ, P.1.valuation c = (P.1.valuation t) ^ m := by
    intro c hc hc0
    obtain ⟨m, u, hu, hu', rfl⟩ := exists_unit_mul_unif_pow hL P ht c hc hc0
    refine ⟨m, ?_⟩
    have hu1 : P.1.valuation u = 1 := by
      have a1 := (P.1.valuation_le_one_iff u).2 hu
      have a2 := (P.1.valuation_le_one_iff u⁻¹).2 hu'
      rw [map_inv₀] at a2
      have hu0 : P.1.valuation u ≠ 0 := by
        intro h; rw [h, inv_zero] at a2
        have : u ≠ 0 := by
          intro hz; rw [hz, zero_mul] at hc0; exact hc0 rfl
        exact this ((map_eq_zero _).1 h)
      exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hu0)).1 a2)
    rw [map_mul, hu1, one_mul, map_pow, zpow_natCast]
  intro c hc0
  by_cases hc : c ∈ P.1
  · exact hin c hc hc0
  · have hci : c⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem c).resolve_left hc
    obtain ⟨m, hm⟩ := hin c⁻¹ hci (inv_ne_zero hc0)
    refine ⟨-m, ?_⟩
    rw [map_inv₀] at hm
    rw [zpow_neg, ← hm, inv_inv]

theorem psi_one {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) : PsiSemilinearData.psi D 1 = 1 := by
  have h : (Equiv.ofBijective _ D.dec).symm 1 = Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ 1 := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩]
    · simp
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, map_zero, zero_mul]
    · simp
  unfold PsiSemilinearData.psi
  rw [h, Pi.single_eq_same]

end KappaExistenceDiscretePlaces

namespace InverseFrobeniusLinearOrders

theorem existsKappaAtEachPlace_of (hFF : IntermediateIsFunctionField) : ExistsKappaAtEachPlace := by
  intro p _ _ k0 Kt _ _ _ _ _ y C K1 n w w' Si Fs ga om D Dp hs
  have : IsGalois (RationalBaseField₂ k0 y) Kt := hs.1.galois
  have : FiniteDimensional (RationalBaseField₂ k0 y) Kt := KummerReductionSourceData.finiteDimensional_adjoin_of_isSeparable₂ hs.1.fun_field y inferInstance
  obtain ⟨DC, hDC, hrel⟩ := FrobeniusDecompositionRestriction.exists_restricted_frobenius_decomposition C Dp hs.2.2
  have hmem : ∀ c ∈ C, PsiSemilinearData.psi Dp c ∈ C := fun c hc => by
    rw [← hrel ⟨c, hc⟩]; exact (PsiSemilinearData.psi DC ⟨c, hc⟩).2
  refine ⟨fun P => ?_, hmem⟩
  obtain ⟨yF, hyF, ⟨th, hMD⟩, -, -⟩ := hs.1.onC
  have hyF' : (yF : Kt) = y := hyF
  let ι : C →ₐ[k0] Kt := { C.val.toRingHom with commutes' := fun a => rfl }
  have hι : Function.Injective ι := ι.toRingHom.injective
  have htr : Transcendental k0 y := by
    have h := hMD.1
    rw [Transcendental, ← isAlgebraic_algHom_iff ι hι] at h
    simpa [Transcendental, ι, hyF'] using h
  have hFC : B.IsFunField k0 C := hFF k0 Kt y C hs.1.fun_field htr
  have : CharP C p := charP_of_injective_algebraMap (algebraMap k0 C).injective p
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hFC P
  have hres : Finite (IsLocalRing.ResidueField P.1) := by
    have h := PlaceDegreeResidueField.resCard (K := C) (Fact.out : p.Prime) k0 hFC P
    apply Nat.finite_of_card_ne_zero
    rw [h]
    exact pow_ne_zero _ Nat.card_pos.ne'
  let ps' : C →+ C := AddMonoidHom.mk' (PsiSemilinearData.psi DC) (fun a b => (SemilinearSection.semi_holds C p DC a b 0).1)
  have hps : ∀ a b : C, ps' (a ^ p * b) = a * ps' b := by
    intro a b
    show PsiSemilinearData.psi DC (a ^ p * b) = a * PsiSemilinearData.psi DC b
    rw [← hDC.1 a]
    exact (SemilinearSection.semi_holds C p DC b b a).2
  have hne : ps' ≠ 0 := by
    intro h
    have h1 : ps' 1 = 0 := by rw [h]; rfl
    have h2 : ps' 1 = 1 := KappaExistenceDiscretePlaces.psi_one DC
    rw [h2] at h1
    exact one_ne_zero h1
  obtain ⟨ka, hka⟩ := loc_holds p C DC hDC.1 P.1 t ht (KappaExistenceDiscretePlaces.disc hFC P ht) hres ps' hps hne
  refine ⟨ka, fun j => ?_⟩
  ext x
  constructor
  · rintro ⟨x0, ⟨c, rfl, hc⟩, rfl⟩
    have h3 : ps' c ∈ ps' '' {x | OrderAtLeast₃ P.1 x j} := ⟨c, hc, rfl⟩
    rw [hka j] at h3
    exact ⟨PsiSemilinearData.psi DC c, hrel c, h3⟩
  · rintro ⟨c, rfl, hc⟩
    have h3 : c ∈ ps' '' {x | OrderAtLeast₃ P.1 x j} := by rw [hka j]; exact hc
    obtain ⟨c0, hc0, hc0e⟩ := h3
    refine ⟨c0, ⟨c0, rfl, hc0⟩, ?_⟩
    rw [← hrel c0]
    exact congrArg Subtype.val hc0e

end InverseFrobeniusLinearOrders
end G
end PadicSections
