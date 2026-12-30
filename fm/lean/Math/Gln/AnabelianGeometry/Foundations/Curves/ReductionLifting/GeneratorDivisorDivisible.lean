import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.ReducedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V IntermediateField

theorem ne_pow_of_lt_one_of_two_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Γ} {l : ℕ}
    (hl : 2 ≤ l) (h0 : v ≠ 0) (h1 : v < 1) : v ≠ v ^ l := by
  intro h
  have : v ^ (l - 1) = 1 := by
    have e : v ^ l = v ^ (l - 1) * v := by rw [← pow_succ]; congr 1; omega
    rw [e] at h
    exact (mul_eq_right₀ h0).1 h.symm
  exact (pow_lt_one₀ zero_le h1 (by omega)).ne this

set_option linter.unusedVariables false in
theorem dvd_divisor_kummer_generator_off_placesOverSet {k Fb K Fb' : Type} [Field k] [IsAlgClosed k] [Field Fb] [Field K]
    [Field Fb'] [Algebra k Fb] [Algebra k K] [Algebra k Fb'] [Algebra Fb K] [Algebra K Fb']
    [Algebra Fb Fb'] [IsScalarTower k Fb K] [IsScalarTower Fb K Fb'] [IsScalarTower k K Fb']
    [FiniteDimensional Fb K] [FiniteDimensional K Fb'] (hFb : IsFunField k Fb) (hK : IsFunField k K) (l : ℕ) (hl : l.Prime)
    (hl0 : (l : k) ≠ 0) (Tb : Set (HPlace k Fb)) (hunr : IsUnramifiedOffPlaces Tb Fb')
    (gb : K) (yb : Fb') (hyb : yb ^ l = algebraMap K Fb' gb)
    (hgen : IntermediateField.adjoin K ({yb} : Set Fb') = ⊤) (Db : HDiv k K)
    (hDb : IsDivOf k K gb Db) :
    ∀ W : HPlace k K, W ∉ PlacesOverSet (F := Fb) (F' := K) Tb → (l : ℤ) ∣ Db W := by
  intro W hW
  by_contra hnd
  have hlz : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hcop : IsCoprime (Db W) (l : ℤ) := ((hlz.coprime_iff_not_dvd).2 hnd).symm
  let C : KummerCover k K l gb := ⟨Fb', yb, hyb, hgen, isFunField_of_finiteDimensional₅ hK⟩
  obtain ⟨W', ⟨hW'1, hW'2⟩, -⟩ :=
    kummerTotallyRamified_of kummerCoverDegree_holds k K hK l gb Db W hl0 hl.one_lt.le hDb hcop C
  let V : HPlace k Fb := PlaceBelowAlgebraic (F := Fb) W
  have hV : V ∉ Tb := fun h => hW ⟨V, h, rfl⟩
  obtain ⟨-, hu, -⟩ := CBaseT_base k Fb hFb
  obtain ⟨t, ht⟩ := hu V
  have hVW' : V.1 = W'.1.comap (algebraMap Fb Fb') := by
    change W.1.comap (algebraMap Fb K) = _
    rw [← hW'1]
    change (W'.1.comap (algebraMap K Fb')).comap (algebraMap Fb K) = _
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have ht' : IsUnif W' (algebraMap Fb Fb' t) := hunr W' V hV hVW' t ht
  have htK : IsUnif W (algebraMap Fb K t) := by
    refine unif_down W' W hW'1.symm _ ?_
    rw [← IsScalarTower.algebraMap_apply]; exact ht'
  have := hW'2 (algebraMap Fb K t) (algebraMap Fb Fb' t) htK ht'
  rw [← IsScalarTower.algebraMap_apply] at this
  exact ne_pow_of_lt_one_of_two_le hl.two_le (Voc_unif_ne_zero W' ht') ht'.1 this

end G
end PadicSections
