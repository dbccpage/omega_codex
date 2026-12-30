import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTransfers
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.InertEulerFactor
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.UnitarityOfLifts
theorem expand_root {d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (c : ℂ) :
    expand ℂ d (1 - C (c ^ d) * X) = ∏ j ∈ Finset.range d, (1 - C (ζ ^ j * c) * X) := by
  have hv : (nthRootsFinset d (1 : ℂ)).val = (Multiset.range d).map (fun j => ζ ^ j * 1) := by
    rw [nthRootsFinset, Multiset.toFinset_val, Multiset.dedup_eq_self.2 (hζ.nthRoots_one_nodup), hζ.nthRoots_eq (one_pow d)]
  apply Polynomial.funext
  intro x
  have h := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (c * x) hd
  rw [Finset.prod, hv, Multiset.map_map] at h
  simp only [expand_eval, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_prod]
  rw [one_pow, mul_pow] at h
  rw [h]
  simp only [Finset.prod, Finset.range_val, Function.comp_def, mul_one, mul_assoc]
theorem tens_pow (A B : Multiset ℂ) (d : ℕ) : tens (A.map (· ^ d)) (B.map (· ^ d)) = (tens A B).map (· ^ d) := by
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  exact Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => by simp [mul_pow]
theorem tens_smul (A B : Multiset ℂ) (z : ℂ) : (tens A B).map (z * ·) = tens (A.map (z * ·)) B := by
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  exact Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => by simp [mul_assoc]
theorem stable_pow {ζ : ℂ} {A : Multiset ℂ} (h : A.map (ζ * ·) = A) (j : ℕ) : A.map (ζ ^ j * ·) = A := by
  induction j with
  | zero => simp
  | succ j ih =>
    conv_rhs => rw [← ih, ← h]
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by simp [pow_succ]; ring
theorem eul_inert {d : ℕ} (hd : 0 < d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (A B : Multiset ℂ) (hA : A.map (ζ * ·) = A) :
    expand ℂ d (eulerPolynomial₂ (tens (A.map (· ^ d)) (B.map (· ^ d)))) = eulerPolynomial₂ (tens A B) ^ d := by
  rw [tens_pow, eulerPolynomial₂, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  have e : ∀ c : ℂ, (((expand ℂ d) ∘ fun a : ℂ => 1 - C a * X) ∘ fun x : ℂ => x ^ d) c =
      ∏ j ∈ Finset.range d, (1 - C (ζ ^ j * c) * X) := fun c => expand_root hζ hd c
  rw [Multiset.map_congr rfl fun c _ => e c]
  simp only [Finset.prod, Finset.range_val]
  rw [Multiset.prod_map_prod_map]
  have : ∀ j : ℕ, ((tens A B).map fun c => 1 - C (ζ ^ j * c) * X).prod = eulerPolynomial₂ (tens A B) := fun j => by
    conv_rhs => rw [← stable_pow hA j, ← tens_smul, eulerPolynomial₂, Multiset.map_map]
    rfl
  rw [Multiset.map_congr rfl fun j _ => this j]
  simp
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem no_pole (C : CycExt k k' d s σ η) (hd : d.Prime) (π : UC k) (π' : UC k')
    (hb : AutomorphicTensorProduct.WBC C.le {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π'})
    (hst : ∀ᶠ v in cofinite, ∀ w ∈ ov C.le v, fd C.le w ≠ 1 → ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧
      (satI {TotallyRealFunctoriality.ofUnitaryCusp π} v).map (ζ * ·) = satI {TotallyRealFunctoriality.ofUnitaryCusp π} v) : False := by
  have hG := BaseChangeAndInduction.Main.glob
  have hE := BaseChangeAndInduction.Main.exponentBounds_holds
  have uA := SolubleTowers.E1.unit_one π
  have uA' := SolubleTowers.E1.unit_one π'
  set A : Isob k := {TotallyRealFunctoriality.ofUnitaryCusp π} with hA
  set A' : Isob k' := {TotallyRealFunctoriality.ofUnitaryCusp π'} with hA'
  have uN : AutomorphicTensorProduct.Unit (d • A) := fun a ha => uA a (Multiset.mem_of_mem_nsmul ha)
  have key : ipI A' A' = ipI A (d • A) := by
    rw [← card_pole_dual_eq_isobaricInner C.le A' A' uA' uA', ← card_pole_dual_eq_isobaricInner (le_refl k) A (d • A) uA uN]
    refine BaseChangeAndInduction.Main.poleX k _ _ _ _ ?_
    filter_upwards [hst, eventually_forall_placesOver₂ C.le hb, eventually_forall_placesOver₂ C.le (all_sph hG A'), all_sph hG A, LocalCoefficients.BaseChangeRankOne.unr_ae η] with v h0 h1 h2 h3 h4
    rw [prod_eulerFactor_isobaricPairFamily_refl, prod_eulerFactor_isobaricPairFamily, isobaricSatake_map_dual hG hE (d • A) uN v (fun a ha => h3 a (Multiset.mem_of_mem_nsmul ha))]
    have eN : satI (d • A) v = d • satI A v := by
      unfold satI
      generalize d = m
      induction m with
      | zero => simp
      | succ m ih => rw [succ_nsmul, succ_nsmul, Multiset.add_bind, ih]
    rw [eN, Multiset.map_nsmul, tens_nsmul]
    have eL : ∀ w ∈ ov C.le v, satI (A'.map D) w = ((satI A v).map (starRingEnd ℂ)).map (· ^ fd C.le w) := fun w hw => by
      rw [isobaricSatake_map_dual hG hE A' uA' w (h2 w hw), h1 w hw, BaseChangeAndInduction.mem_placesOver₆.1 hw, BaseChangeAndInduction.UnitarityOfLifts.conj_pow]
    have eR : ∀ w ∈ ov C.le v, satI A' w = (satI A v).map (· ^ fd C.le w) := fun w hw => by
      rw [h1 w hw, BaseChangeAndInduction.mem_placesOver₆.1 hw]
    rw [Finset.prod_congr rfl fun w hw => by rw [eL w hw, eR w hw]]
    rcases place_cases AutomorphicTensorProduct.places C hd v h4 with ⟨-, -, hc, hf⟩ | ⟨w, hw, hf, -⟩
    · have e1 : ∀ w ∈ ov C.le v, expand ℂ (fd C.le w) (eulerPolynomial₂ (tens ((satI A v).map (· ^ fd C.le w))
          (((satI A v).map (starRingEnd ℂ)).map (· ^ fd C.le w)))) = eulerPolynomial₂ (tens (satI A v) ((satI A v).map (starRingEnd ℂ))) :=
        fun w hw => by rw [hf w hw, expand_one]; simp
      rw [Finset.prod_congr rfl e1, Finset.prod_const, hc]
    · have hm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
      obtain ⟨ζ, hζ, hs⟩ := h0 w hm (by rw [hf]; exact hd.one_lt.ne')
      rw [hw, Finset.prod_singleton, hf]
      exact eul_inert hd.pos hζ _ _ hs
  have i1 : ipI A' A' = 1 := by simp [ipI, hA']
  have i2 : ipI A (d • A) = d := by simp [ipI, hA]
  rw [i1, i2] at key
  exact hd.one_lt.ne key
end CyclicBaseChange.InertEulerFactor
