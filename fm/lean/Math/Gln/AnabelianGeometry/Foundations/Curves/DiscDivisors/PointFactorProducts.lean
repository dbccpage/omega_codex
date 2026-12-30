import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.PointFactorCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem laurent_coeff_prod_congr {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) {ι : Type}
    (s : Finset ι) (f g : ι → K) (h : ∀ i ∈ s, L.co (f i) j = L.co (g i) j) : L.co (∏ i ∈ s, f i) j = L.co (∏ i ∈ s, g i) j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact laurent_coeff_mul_congr L j (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem coeff_expansion_discParameter₂ (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) : C.co (X.ex (X.ta j)) j = fun i => if i = 1 then 1 else 0 := by
  rw [(X.pl.2.2.2.2 j).2.2.2]; funext i; rw [Pi.single_apply]

theorem discParameter_ne_zero₂ (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) : X.ta j ≠ 0 := by
  have h := (X.pt j 0 (by simp)).2.1
  rw [map_zero, sub_zero] at h
  exact isUnif_ne_zero₄ _ h

theorem coeff_expansion_discParameter_inv (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) : C.co (X.ex (X.ta j)⁻¹) j = fun i => if i = -1 then 1 else 0 := by
  funext n
  refine laurent_coeff_parameter_inv C.toLr j (coeff_expansion_discParameter₂ X j) ?_ n
  rw [← map_mul, mul_inv_cancel₀ (discParameter_ne_zero₂ X j), map_one]

theorem coeff_expansion_discParameter_zpow (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (m : ℤ) : C.co (X.ex (X.ta j ^ m)) j = fun i => if i = m then 1 else 0 := by
  have hne := discParameter_ne_zero₂ X j
  induction m using Int.induction_on with
  | zero => funext i; rw [zpow_zero, map_one]; exact laurent_coeff_one₂ C.toLr j i
  | succ i ih =>
    rw [zpow_add_one₀ hne, map_mul, mul_comm]; funext n
    rw [laurent_coeff_parameter_mul C.toLr j (coeff_expansion_discParameter₂ X j), ih]
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  | pred i ih =>
    rw [zpow_sub_one₀ hne, map_mul, mul_comm]; funext n
    have hi := coeff_expansion_discParameter_inv X j
    rw [laurent_coeff_parameter_inv_mul C.toLr j hi, ih]
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

theorem coeff_expansion_algebraMap (X : ModelInDiscsAtInfinity M τ C) (z : Ω) (j : Fin (r + 1)) (n : ℤ) :
    C.co (X.ex (algebraMap Ω F z)) j n = if n = 0 then b.j z else 0 := by
  rw [X.xp.1 z]; exact C.cs _ j n

theorem coeff_expansion_factor_eq_pointFactor (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (z : Ω) :
    C.co (X.ex ((X.ta j - algebraMap Ω F z) * (X.ta j)⁻¹)) j = C.co (C.pt j (b.j z)) j := by
  funext n
  have e : (X.ta j - algebraMap Ω F z) * (X.ta j)⁻¹ = 1 - algebraMap Ω F z * (X.ta j)⁻¹ := by
    field_simp [discParameter_ne_zero₂ X j]
  rw [e, map_sub, map_one, map_mul, X.xp.1 z, map_sub, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_pointFactor C.toLr, coeff_expansion_discParameter_inv X j,
    coeff_pointFactor C j j, if_pos rfl]
  simp [laurent_coeff_one₂]

theorem coeff_pointFactor_of_ne (C : PolarGapLaurentChart D ℂ_[l] K) {j j' : Fin (r + 1)} (h : j' ≠ j) (y : ℂ_[l]) : C.co (C.pt j' y) j = C.co 1 j := by
  funext n; rw [coeff_pointFactor C j' j, if_neg h, laurent_coeff_one₂]; simp

theorem coeff_prod_pointFactor_eq_expansion (X : ModelInDiscsAtInfinity M τ C) {N : ℕ} (z : Fin (r + 1) → Fin N → Ω) (j : Fin (r + 1)) :
    C.co (∏ j', ∏ i, C.pt j' (b.j (z j' i))) j = C.co (X.ex (∏ i, (X.ta j - algebraMap Ω F (z j i)) * (X.ta j)⁻¹)) j := by
  have h1 : C.co (∏ j', ∏ i, C.pt j' (b.j (z j' i))) j =
      C.co (∏ j', if j' = j then ∏ i, X.ex ((X.ta j - algebraMap Ω F (z j i)) * (X.ta j)⁻¹) else 1) j := by
    refine laurent_coeff_prod_congr C.toLr j _ _ _ fun j' _ => ?_
    split_ifs with h
    · subst h
      exact laurent_coeff_prod_congr C.toLr j' _ _ _ fun i _ => (coeff_expansion_factor_eq_pointFactor X j' (z j' i)).symm
    · have h2 : C.co (∏ i, C.pt j' (b.j (z j' i))) j = C.co (∏ _i : Fin N, (1 : K)) j :=
        laurent_coeff_prod_congr C.toLr j _ _ _ fun i _ => coeff_pointFactor_of_ne C h _
      rw [h2, Finset.prod_const_one]
  rw [h1, Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), map_prod X.ex]

end PadicSections.G.LocalCurveModels.Q.DeL
