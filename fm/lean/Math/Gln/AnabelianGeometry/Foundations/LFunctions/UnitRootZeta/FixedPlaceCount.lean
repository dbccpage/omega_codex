import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.ResidueFactorization

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HR PadicSections.B

theorem fixedPlaces_off_count_eq_pow_sub_sum_roots {p : ℕ} {k N : Type} [Field k] [Field N] [Algebra k N] {g d : ℕ} {s : ConstantPreservingAut₃ k N}
    {P : Polynomial ℤ} {x0 : HPlace k N} (hD : FrobeniusDataWithDegreeOnePlace p k N g d s P x0) (j : ℕ) (hj : 1 ≤ j) :
    (∑ᶠ x ∈ Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j), groupRingSumHom (if x = x0 then (0 : UnitsGroupRing₂) else 1)) =
      ((p : Qb) ^ d) ^ j - ((P.map (Int.castRingHom Qb)).roots.map (· ^ j)).sum := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmon, -, hW, hx0, -⟩ := hD
  have hset : Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j) =
      {V : HPlace k N | (HPlace.push s)^[j] V = V} := by
    ext V; simp [Function.mem_fixedPoints, Function.IsFixedPt, placeFrobeniusPerm_pow_apply]
  obtain ⟨hfin, hcnt, -⟩ := hW j hj
  have hx0m : x0 ∈ {V : HPlace k N | (HPlace.push s)^[j] V = V} := Function.iterate_fixed hx0 j
  rw [hset, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have e1 : ∀ x : HPlace k N, groupRingSumHom (if x = x0 then (0 : UnitsGroupRing₂) else 1) = if x = x0 then (0 : Qb) else 1 :=
    fun x => by split_ifs <;> simp
  simp only [e1]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (hfin.toFinset.filter fun x => ¬x = x0).card = hfin.toFinset.card - 1 := by
    have : (hfin.toFinset.filter fun x => ¬x = x0) = hfin.toFinset.erase x0 := by
      ext x; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simpa using hx0m)]
  rw [hcard]
  have h1 : 1 ≤ hfin.toFinset.card := Finset.card_pos.mpr ⟨x0, by simpa using hx0m⟩
  push_cast [h1]
  obtain ⟨ι, hι, hroots⟩ := FixedPlacesOfIterates.exists_embedding_map_roots_eq_complex_roots P hmon
  have key : ((hfin.toFinset.card : ℕ) : Qb) =
      ((p : Qb) ^ d) ^ j + 1 - ((P.map (Int.castRingHom Qb)).roots.map (· ^ j)).sum := by
    apply hι
    rw [map_natCast, ← Set.ncard_eq_toFinset_card _ hfin, hcnt, map_sub, map_add, map_one, map_pow,
      map_pow, map_natCast, map_multiset_sum, Multiset.map_map, ← hroots, Multiset.map_map]
    push_cast
    congr 2
    apply Multiset.map_congr rfl
    intro x _
    simp
  rw [key]; ring

theorem zeta_off_place_residueField_eq_prod {p : ℕ} {k N : Type} [Field k] [Field N] [Algebra k N] {g d : ℕ} {s : ConstantPreservingAut₃ k N}
    {P : Polynomial ℤ} {x0 : HPlace k N} (hD : FrobeniusDataWithDegreeOnePlace p k N g d s P x0) (PP : ValuationSubring Qb)
    (hPP : PP.valuation (p : Qb) < 1) :
    ∃ M : Multiset (IsLocalRing.ResidueField PP)ˣ,
      Multiset.card M = Multiset.card ((P.map (Int.castRingHom Qb)).roots.filter
        fun a => PP.valuation a = 1) ∧
      weightedOrbitZeta (placeFrobeniusPerm s) (fun P => if P = x0 then (0 : IsLocalRing.ResidueField PP) else 1) =
        (M.map fun r : (IsLocalRing.ResidueField PP)ˣ => (1 - PowerSeries.C (r : IsLocalRing.ResidueField PP) * PowerSeries.X :
          PowerSeries (IsLocalRing.ResidueField PP))).prod := by
  have hD' := hD
  obtain ⟨hp, -, -, -, -, -, hd, -, -, hmon, -, hW, hx0, -⟩ := hD'
  obtain ⟨M, hM, hc⟩ := exists_unitRoot_residue_multiset PP (P.map (Int.castRingHom Qb)).roots
  refine ⟨M, hc, ?_⟩
  have hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j)).Finite := by
    intro j hj
    have hset : Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j) =
        {V : HPlace k N | (HPlace.push s)^[j] V = V} := by
      ext V; simp [Function.mem_fixedPoints, Function.IsFixedPt, placeFrobeniusPerm_pow_apply]
    rw [hset]; exact (hW j hj).1
  set n : UnitsGroupRing₂ := MonoidAlgebra.single (CcGEightE.primePowerUnit p d hp.ne_zero) (1 : ℤ) -
    VirtualEigenvalueFunctions₂.ofMultisetUnits (P.map (Int.castRingHom Qb)).roots with harderNarasimhan_def
  have hv : PP.valuation ((CcGEightE.primePowerUnit p d hp.ne_zero : Qbˣ) : Qb) ≠ 1 := by
    simp only [CcGEightE.primePowerUnit, Units.val_mk0, map_pow]
    exact ne_of_lt (pow_lt_one₀ zero_le hPP (by omega))
  have hn : ∀ y ∈ n.coeff.support, (y : Qb) ∈ PP := by
    intro y hy
    rw [harderNarasimhan_def, MonoidAlgebra.coeff_sub] at hy
    rcases Finset.mem_union.mp (Finsupp.support_sub hy) with h | h
    · rw [MonoidAlgebra.coeff_single] at h
      have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      rw [this]
      simp only [CcGEightE.primePowerUnit, Units.val_mk0]
      exact PP.pow_mem (natCast_mem PP p) d
    · exact ValuationOverRationalPrime.root_mem PP P hmon _ (mem_of_mem_support_ofMultisetUnits _ y h)
  have hsum : ∀ j : ℕ, 1 ≤ j → groupRingSumHom (groupRingPowerMap j n) =
      ∑ᶠ x ∈ Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j), groupRingSumHom (if x = x0 then (0 : UnitsGroupRing₂) else 1) := by
    intro j hj
    rw [fixedPlaces_off_count_eq_pow_sub_sum_roots hD j hj, harderNarasimhan_def, map_sub, map_sub, sumZ_groupRingPowerMap_ofMultisetUnits _ j hj]
    congr 1
    simp [groupRingPowerMap, groupRingSumHom, MonoidAlgebra.mapDomain_single, CcGEightE.primePowerUnit]
  have hE := weighted_orbit_euler_product PP (HPlace k N) (placeFrobeniusPerm s) hfin Unit
    (fun _ P => if P = x0 then (0 : IsLocalRing.ResidueField PP) else 1)
    (fun _ x => if x = x0 then (0 : UnitsGroupRing₂) else 1)
    (fun j hj x _ => zeta_off_place_residue_eq_prod_unitRoots PP s x0 hx0 j hj x) n hn hsum
  rw [Fintype.prod_unique] at hE
  have hu : uMap PP n = -(M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum := by
    rw [harderNarasimhan_def, CcGEightB.u_sub, CcGEightB.u_single_nonunit PP _ hv, hM, zero_sub]
  rw [hu, MultisetEulerProduct.eulerM] at hE
  exact hE.symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
