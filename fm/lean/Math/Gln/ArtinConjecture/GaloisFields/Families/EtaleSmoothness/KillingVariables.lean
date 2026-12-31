import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.Smooth
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrobeniusFiniteLocalization
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.rk_l2

section kill
variable {σ R : Type} [CommRing R] (J : Set σ)
open MvPowerSeries

def MonomialAvoidsVariables (d : σ →₀ ℕ) : Prop := ∀ i ∈ J, d i = 0

open Classical in
def dropMonomialsWithVariables (f : MvPowerSeries σ R) : MvPowerSeries σ R := fun d => if MonomialAvoidsVariables J d then coeff d f else 0

open Classical in
theorem coeff_dropMonomialsWithVariables (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (dropMonomialsWithVariables J f) = if MonomialAvoidsVariables J d then coeff d f else 0 := rfl

def substZeroVariables : MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun f := dropMonomialsWithVariables J f
  map_one' := by
    ext d
    classical
    change coeff d (dropMonomialsWithVariables J 1) = coeff d 1
    rw [coeff_dropMonomialsWithVariables]
    split_ifs with h
    · rfl
    · rw [coeff_one, if_neg]
      rintro rfl
      exact h fun _ _ => rfl
  map_mul' f g := by
    ext d
    classical
    change coeff d (dropMonomialsWithVariables J (f * g)) = coeff d (dropMonomialsWithVariables J f * dropMonomialsWithVariables J g)
    rw [coeff_dropMonomialsWithVariables, coeff_mul, coeff_mul]
    split_ifs with h
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have h1 : MonomialAvoidsVariables J x.1 := fun i hi => by
        have := h i hi; rw [← hx', Finsupp.add_apply] at this; omega
      have h2 : MonomialAvoidsVariables J x.2 := fun i hi => by
        have := h i hi; rw [← hx', Finsupp.add_apply] at this; omega
      rw [coeff_dropMonomialsWithVariables, coeff_dropMonomialsWithVariables, if_pos h1, if_pos h2]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [coeff_dropMonomialsWithVariables, coeff_dropMonomialsWithVariables]
      split_ifs with h1 h2
      · exact absurd (fun i hi => by rw [← hx', Finsupp.add_apply, h1 i hi, h2 i hi]) h
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  map_zero' := by
    ext d
    classical
    change coeff d (dropMonomialsWithVariables J 0) = coeff d 0
    rw [coeff_dropMonomialsWithVariables]
    split_ifs <;> simp
  map_add' f g := by
    ext d
    classical
    change coeff d (dropMonomialsWithVariables J (f + g)) = coeff d (dropMonomialsWithVariables J f + dropMonomialsWithVariables J g)
    rw [map_add, coeff_dropMonomialsWithVariables, coeff_dropMonomialsWithVariables, coeff_dropMonomialsWithVariables]
    split_ifs <;> simp

open Classical in
theorem coeff_substZeroVariables (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (substZeroVariables J f) = if MonomialAvoidsVariables J d then coeff d f else 0 := rfl

theorem substZeroVariables_C (a : R) : substZeroVariables J (C a) = C a := by
  classical
  ext d
  rw [coeff_substZeroVariables, coeff_C]
  by_cases h1 : MonomialAvoidsVariables J d
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : d = 0
    · exact absurd (fun i _ => by rw [h2]; rfl) h1
    · rw [if_neg h2]

theorem substZeroVariables_X_of_mem {j : σ} (hj : j ∈ J) : substZeroVariables J (X j : MvPowerSeries σ R) = 0 := by
  classical
  ext d
  rw [coeff_substZeroVariables, coeff_X, map_zero]
  split_ifs with h1 h2 <;> try rfl
  have := h1 j hj
  rw [h2, Finsupp.single_eq_same] at this
  exact absurd this one_ne_zero

theorem substZeroVariables_X_of_notMem {j : σ} (hj : j ∉ J) : substZeroVariables J (X j : MvPowerSeries σ R) = X j := by
  classical
  ext d
  rw [coeff_substZeroVariables, coeff_X]
  by_cases h1 : MonomialAvoidsVariables J d
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : d = Finsupp.single j 1
    · exact absurd (fun i hi => by rw [h2, Finsupp.single_eq_of_ne]; rintro rfl; exact hj hi) h1
    · rw [if_neg h2]

theorem map_substZeroVariables {S : Type} [CommRing S] (f : R →+* S) (s : MvPowerSeries σ R) :
    MvPowerSeries.map f (substZeroVariables J s) = substZeroVariables J (MvPowerSeries.map f s) := by
  classical
  ext d
  rw [coeff_map, coeff_substZeroVariables, coeff_substZeroVariables, coeff_map]
  split_ifs <;> simp

theorem sub_substZeroVariables_mem_span [Finite σ] (s : MvPowerSeries σ R) :
    s - substZeroVariables J s ∈ Ideal.span (X '' J) := by
  classical
  have := Fintype.ofFinite σ
  have h := (ArtinSoluble.CA.mem_span_X_pow 1 J.toFinset (s - substZeroVariables J s)).2 fun d hd => by
    have hf : MonomialAvoidsVariables J d := fun i hi => by
      have := hd i (Set.mem_toFinset.2 hi); omega
    rw [map_sub, coeff_substZeroVariables, if_pos hf, sub_self]
  simpa [pow_one] using h

end kill

section res
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] {m : ℕ}

theorem mem_map_C_maximalIdeal_of_map_residue_eq_zero (s : MvPowerSeries (Fin m) O) (hs : MvPowerSeries.map (residue O) s = 0) :
    s ∈ (maximalIdeal O).map MvPowerSeries.C := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hc : ∀ e, ∃ c, c * ϖ = MvPowerSeries.coeff e s := fun e => by
    have : MvPowerSeries.coeff e s ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, ← MvPowerSeries.coeff_map, hs, map_zero]
    rw [hmax] at this
    exact Ideal.mem_span_singleton'.1 this
  choose c hc using hc
  let c' : MvPowerSeries (Fin m) O := c
  have : s = MvPowerSeries.C ϖ * c' := by
    ext e
    rw [MvPowerSeries.coeff_C_mul, ← hc e, mul_comm]
    rfl
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hmax ▸ Ideal.mem_span_singleton_self ϖ))

theorem map_C_maximalIdeal_le : (maximalIdeal O).map (MvPowerSeries.C (σ := Fin m)) ≤
    RingHom.ker (MvPowerSeries.map (σ := Fin m) (residue O)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro o ho
  rw [Ideal.mem_comap, RingHom.mem_ker, MvPowerSeries.map_C, (residue_eq_zero_iff o).2 ho, map_zero]

instance charP_res : CharP (ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (residue O), residue_eq_zero_iff]; exact ArtinGaloisProofs.FrobeniusFiniteRings.p_mem_max p O)

end res
end ArtinGaloisProofs.rk_l2
