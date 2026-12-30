import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NebentypusCharacters
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ResidueClass
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.BlockDeterminantMul
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusDeterminant
open ArtinGalois.Fam

variable {B : Base} {D : Datum B}

theorem finite_places_over₂ (v : RamanujanSelberg.Pl D.F) : {w : RamanujanSelberg.Pl D.K | PlaceLiesAbove w v}.Finite := by
  have hinj : Function.Injective (algebraMap (𝓞 D.F) (𝓞 D.K)) := by
    intro a b hab
    have h2 := congrArg (fun z : 𝓞 D.K => ((z : D.K) : DworkFamily.St.Qb)) hab
    exact RingOfIntegers.ext (Subtype.ext h2)
  have hne : Ideal.map (algebraMap (𝓞 D.F) (𝓞 D.K)) v.asIdeal ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.map_eq_bot_iff_of_injective hinj]
    exact v.ne_bot
  refine (Ideal.finite_factors hne).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  intro z hz
  exact (mem_w_iff hw z).mpr hz

theorem in_finite (n : ℕ) : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}.Finite := by
  refine (Set.finite_iUnion fun i : Fin D.r => finite_places_over₂ (D := D) (D.q i n)).subset ?_
  intro w ⟨v, hv, hov⟩
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split_ifs at hv with h0
  · exact absurd hv (Set.notMem_empty _)
  · obtain ⟨i, rfl⟩ := hv
    exact Set.mem_iUnion.mpr ⟨i, hov⟩

def fac (n : ℕ) (w : RamanujanSelberg.Pl D.K) (u : FiniteAdelicGL₁₁ D) : DiamondGroupModPow D n :=
  if h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) then
    (Multiplicative.ofAdd (Pi.single h.choose (Multiplicative.toAdd (D.lg h.choose n (Classical.epsilon
      fun r : (𝓞 D.F ⧸ (D.q h.choose n).asIdeal)ˣ => ∃ y : 𝓞 D.F, Ideal.Quotient.mk _ y = (r : 𝓞 D.F ⧸ (D.q h.choose n).asIdeal) ∧
        Valued.v (lowerBlockDet D (B.b + 1) (atW D w u) - baseToCompletion (D := D) w (y : D.F)) < 1)))) : DiamondGroupModPow D n) ^
      (if Str D w then (1 : ℤ) else -1) else 1

theorem logDet_eq_finprod_local_factors (n : ℕ) (u : FiniteAdelicGL₁₁ D) : logLowerBlockDet D n u = ∏ᶠ w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, fac n w u := rfl

theorem fac_eq (n : ℕ) (w : RamanujanSelberg.Pl D.K) (u : FiniteAdelicGL₁₁ D) (h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n)) :
    fac n w u = (Multiplicative.ofAdd (Pi.single h.choose (Multiplicative.toAdd (D.lg h.choose n
      (Classical.epsilon (IsResidueClassOf w (D.q h.choose n) (lowerBlockDet D (B.b + 1) (atW D w u))))))) : DiamondGroupModPow D n) ^
      (if Str D w then (1 : ℤ) else -1) := by
  unfold fac
  rw [dif_pos h]
  rfl

theorem eps_mul {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (hw : PlaceLiesAbove w (D.q i n)) {x x' x'' : w.adicCompletion D.K}
    (hx : Valued.v x = 1) (hx' : Valued.v x' = 1) (h'' : Valued.v (x'' - x * x') < 1) :
    Classical.epsilon (IsResidueClassOf w (D.q i n) x'') =
      Classical.epsilon (IsResidueClassOf w (D.q i n) x) * Classical.epsilon (IsResidueClassOf w (D.q i n) x') := by
  have e1 := Classical.epsilon_spec (exists_isResidueClassOf i n hw hx)
  have e2 := Classical.epsilon_spec (exists_isResidueClassOf i n hw hx')
  have hxx : Valued.v (x * x') = 1 := by rw [map_mul, hx, hx', one_mul]
  have h3 : Valued.v x'' = 1 := by
    rw [← hxx]
    apply Valuation.map_eq_of_sub_lt
    rw [hxx]
    exact h''
  have e3 := Classical.epsilon_spec (exists_isResidueClassOf i n hw h3)
  exact isResidueClassOf_unique hw e3 (isResidueClassOf_congr (isResidueClassOf_mul e1 e2 hx'.le) h'')

theorem fac_mul (n : ℕ) (w : RamanujanSelberg.Pl D.K) {u v : FiniteAdelicGL₁₁ D} (hu : atW D w u ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (hv : atW D w v ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (hu1 : Valued.v (lowerBlockDet D (B.b + 1) (atW D w u)) = 1)
    (hv1 : Valued.v (lowerBlockDet D (B.b + 1) (atW D w v)) = 1) : fac n w (u * v) = fac n w u * fac n w v := by
  by_cases h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n)
  · rw [fac_eq n w _ h, fac_eq n w _ h, fac_eq n w _ h, map_mul (atW D w),
      eps_mul h.choose_spec hu1 hv1 (lowerBlockDet_mul_congr hu hv), map_mul, toAdd_mul, Pi.single_add, ofAdd_add, mul_zpow]
  · unfold fac
    rw [dif_neg h, dif_neg h, dif_neg h, one_mul]

theorem valuation_lowerBlockDet_eq_one {w : RamanujanSelberg.Pl D.K} {k : ℕ} {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ BlockCongruenceSubgroup D w k 1)
    (hg' : g⁻¹ ∈ BlockCongruenceSubgroup D w k 1) : Valued.v (lowerBlockDet D k g) = 1 := by
  have h := lowerBlockDet_mul_congr hg hg'
  rw [mul_inv_cancel, lowerBlockDet_one] at h
  have h2 : Valued.v (lowerBlockDet D k g * lowerBlockDet D k g⁻¹) = 1 := by
    rw [← map_one (Valued.v : Valuation (w.adicCompletion D.K) _)]
    apply Valuation.map_eq_of_sub_lt
    rw [map_one, Valuation.map_sub_swap]
    exact h
  rw [map_mul] at h2
  have ha := valuation_lowerBlockDet_le_one (k := k) hg.1
  have hb := valuation_lowerBlockDet_le_one (k := k) hg'.1
  exact le_antisymm ha (calc (1 : WithZero (Multiplicative ℤ)) = _ := h2.symm
    _ ≤ Valued.v (lowerBlockDet D k g) * 1 := mul_le_mul' le_rfl hb
    _ = _ := mul_one _)

end ArtinGaloisProofs.NebentypusDeterminant

open ArtinGaloisProofs.NebentypusDeterminant in
theorem ArtinGalois.Fam.logDetIsHomomorphism_holds : ArtinGalois.Fam.LogDetIsHomomorphism := by
  intro B D n cc hcc
  have hU := (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc).1
  have hmem : ∀ u ∈ LevelSubgroup D n cc, ∀ w, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
      atW D w u ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 ∧ Valued.v (lowerBlockDet D (B.b + 1) (atW D w u)) = 1 := by
    intro u hu w hw
    have h1 : u ∈ LevelSubgroupConditions D n cc := by
      rw [← hU]
      exact hu
    have h2 : u⁻¹ ∈ LevelSubgroupConditions D n cc := by
      rw [← hU]
      exact (LevelSubgroup D n cc).inv_mem hu
    have a1 := (h1 w).2.2.1 hw
    have a2 := (h2 w).2.2.1 hw
    rw [map_inv] at a2
    exact ⟨a1, valuation_lowerBlockDet_eq_one a1 a2⟩
  have hmul : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, logLowerBlockDet D n (u * v) = logLowerBlockDet D n u * logLowerBlockDet D n v := by
    intro u hu v hv
    rw [logDet_eq_finprod_local_factors, logDet_eq_finprod_local_factors, logDet_eq_finprod_local_factors, ← finprod_mem_mul_distrib (in_finite n)]
    apply finprod_mem_congr rfl
    intro w hw
    exact fac_mul n w (hmem u hu w hw).1 (hmem v hv w hw).1 (hmem u hu w hw).2 (hmem v hv w hw).2
  refine ⟨?_, hmul⟩
  have h1 := hmul 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h1
  exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
