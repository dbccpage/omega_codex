import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.LevelCompatibility
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.RootOfUnityCorrection

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem kummerClassesOfSUnits_of (hM : TameCoverOfLine.RootsMemTameExtension) (hK : KummerCocycleUnramifiedOff) (hP : PicardSClassGroupExponent) (hB : SUnitBasisModConstants) : KummerClassesOfSUnits := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK' th j hI
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP ka p := RingHom.charP (algebraMap ka K') (algebraMap ka K').injective p
  obtain ⟨hth, hj, -, hj3, -, S0, hS0, hram0⟩ := hI
  have hc1' := hc 1 le_rfl hp.one_lt
  rw [pow_one] at hc1'
  have hc0 : c ≠ 0 := by rintro rfl; exact hc1' (zero_pow hp.ne_zero)
  have hc1 : c ≠ 1 := by rintro rfl; exact hc1' (one_pow _)
  obtain ⟨S', hS1', hS'f, hS'P, m, hm, hPic⟩ := hP ka K' hK' (S0 ∩ PlacesOverSubfield (K := K') ka)
    (hS0.subset Set.inter_subset_left) Set.inter_subset_right
  obtain ⟨r, u, hu, hdec, hind⟩ := hB ka K' hK' S' hS'f hS'P
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hu i).1
  have hramS : ∀ w : ValuationSubring (Cl K'), w ≠ ⊤ → below w ∉ S' → ∀ g, InertAt g w →
      th g = 1 := by
    intro w hw hb g hg
    apply hram0 w hw _ g hg
    intro h0
    exact hb (hS1' ⟨h0, below_mem_Pl_of_ne_top w hw⟩)
  have X : KummerClassSetting p c ka K' th j S' := ⟨hp, hj, hj3, hth, hK', hS'f, hramS⟩
  obtain ⟨d, hd, hq⟩ := exists_natCard_eq_prime_pow₂ p ka
  have hq2 : 2 ≤ Nat.card ka := by
    rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hroot : ∀ w : Fin 3, ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N →
      ∃ y : MaximalSolvablePrimeToPExtension₂ p c, y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) (threePointLinearFactor c w) := by
    intro w N hN hpN
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (fF c w) (by omega : 0 < N)
    obtain ⟨ym, -, hym⟩ := exists_root_threePointLinearFactor hM hp hc0 hc1 hN hpN w hy
    exact ⟨ym, hym⟩
  have hPl : ∀ (n : ℕ) (w : Fin 3), ∃ (z : ka) (a : Fin r → ℤ), 1 ≤ n → (z ≠ 0 ∧
      ∀ y : MaximalSolvablePrimeToPExtension₂ p c, y ^ (Nat.card ka ^ n - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) (threePointLinearFactor c w) →
        ∃ β : Cl K', β ^ (Nat.card ka ^ n - 1) =
          algebraMap K' (Cl K') (algebraMap ka K' z * ∏ i, u i ^ a i) ∧
          ∀ g, actionRatioCocycle th j y g = g β / β) := by
    intro n w
    by_cases hn : 1 ≤ n
    · obtain ⟨z, a, h⟩ := exists_sUnit_class_for_all_roots hK X hm hPic hu hdec hd hq (threePointLinearFactor_ne w) (hroot w) hn
      exact ⟨z, a, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hn⟩
  choose zf af hzaf using hPl
  have hcomp : ∀ (w : Fin 3) (m n : ℕ), 1 ≤ m → 1 ≤ n → m ∣ n → zf m w = zf n w ∧
      ∃ bb : Fin r → ℤ, ∀ i, af m w i - af n w i = ((Nat.card ka ^ m - 1 : ℕ) : ℤ) * bb i :=
    fun w m n hm1 hn1 hmn => sUnit_classes_compatible_of_dvd X hu hdec hind hd hq (threePointLinearFactor_ne w) (hroot w) hm1 hn1
      hmn (hzaf m w hm1).1 (hzaf n w hn1).1 (hzaf m w hm1).2 (hzaf n w hn1).2
  refine ⟨⟨S', r, u, fun w => algebraMap ka K' (zf 1 w),
    fun i w n => ((af n w i : ℤ) : ZMod (Nat.card ka ^ n - 1))⟩, hS'f, hS'P, hramS,
    fun i => hu i, ?_, ?_, ?_⟩
  · intro w
    have := Fintype.ofFinite ka
    refine ⟨Nat.card ka - 1, by omega, ?_⟩
    rw [← map_pow, Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one _ (hzaf 1 w le_rfl).1, map_one]
  · intro i w m n hn hmn
    have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmn hn
    obtain ⟨-, bb, hbb⟩ := hcomp w m n hm1 hn hmn
    show ZMod.cast ((af n w i : ℤ) : ZMod (Nat.card ka ^ n - 1)) =
      ((af m w i : ℤ) : ZMod (Nat.card ka ^ m - 1))
    rw [ZMod.cast_intCast (pow_sub_one_dvd_pow_sub_one_of_dvd₂ _ hmn)]
    have h1 : af n w i = af m w i - ((Nat.card ka ^ m - 1 : ℕ) : ℤ) * bb i := by linarith [hbb i]
    rw [h1]
    push_cast
    simp
  · intro n hn w y hy y' hy'
    have hN1 : 1 ≤ Nat.card ka ^ n - 1 := one_le_pow_sub_one hq2 hn
    have hyM : y ^ (Nat.card ka ^ n - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) (threePointLinearFactor c w) := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      exact hy.trans (fF_eq_algebraMap_threePointLinearFactor w)
    obtain ⟨β, hβ, hcβ⟩ := (hzaf n w hn).2 y hyM
    rw [← (hcomp w 1 n le_rfl hn (one_dvd n)).1] at hβ
    obtain ⟨ze, hze, hzeg⟩ := exists_rootOfUnity_actionRatioCocycle_eq (th := th) (j := j) hu0 hN1 (hzaf 1 w le_rfl).1 hβ hcβ hy'
    refine ⟨ze, hze, fun g => ?_⟩
    rw [← hzeg g]
    simp [actionRatioCocycle, actionRatio]

end KummerReductionSourceData
end G
end PadicSections
