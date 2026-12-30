import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.FibreUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.SimplePole
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.ConstantDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.DivisorsTorsionFree
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂

theorem torsionDifferenceLocalRigidity_of (hCr : PlaceDivisorNinthStatement) (hJ8 : J8) : TorsionDifferenceLocalRigidity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC L s u rd rp m P Q hL hsL hs2 hRj hPi hPt hPl hQ hpm hmP
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hk : k0 K k Ω ≤ L := baseFixedField_le_of_closed hUm L hL
  have hs0 : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have h8 := hJ8 p K k Ω hp hUm C hC s u rd rp hs0 hRj
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hUm).1
  have hP0 : ∀ j, rp (P j) = P j := fun j => h8.2.1 _ (P j) hs0 hk0 (hPt j)
  have hm : (m : Ω) ≠ 0 := by
    haveI : CharP K p := hUm.1
    haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
    rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hpm
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
  by_contra hne
  obtain ⟨f, hf0, hDf⟩ := hmP
  set Df := m • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) with hDfdef
  obtain ⟨l0, hl0⟩ := hRj.2.2.2.2.1 f
  have hl00 : l0 ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hl0
    exact hf0 hl0
  set f₁ := f * algebraMap Ω C.F l0⁻¹ with hf₁
  have hv1 : u.valuation f₁ = 1 := by
    rw [hf₁, map_mul, hl0, ← map_mul, ← map_mul, mul_inv_cancel₀ hl00, map_one, map_one]
  have hf₁u : f₁ ∈ u := (u.valuation_le_one_iff _).1 hv1.le
  have hD₁ : B.IsDivOf Ω C.F f₁ Df := by
    have := isDivOf_mul_add₁₅ hDf (isDivOf_algebraMap_zero₈ (F := C.F) l0⁻¹ (inv_ne_zero hl00))
    rwa [add_zero] at this
  have hrd0 : rd ⟨f₁, hf₁u⟩ ≠ 0 := by
    have hu1 : IsUnit (⟨f₁, hf₁u⟩ : u) := (ValuationSubring.valuation_eq_one_iff u _).2 hv1
    exact (hu1.map rd).ne_zero
  have hnc : f₁ ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc; rw [← hc, map_zero] at hv1; exact zero_ne_one hv1
    rw [← hc] at hD₁
    have := divisor_eq_zero_of_isDivOf_algebraMap hF hc0 hD₁
    exact hne (sub_eq_zero.1 (torsion_finsupp_eq_zero_of_nsmul_eq_zero hm0 this))
  have hκ : ∃ κ : Ω, κ ≠ 0 ∧ rd ⟨f₁, hf₁u⟩ = algebraMap Ω C.F κ := by
    obtain ⟨Drf, hDrf⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 _ hrd0
    have e := hRj.2.2.2.2.2.2.1 ⟨f₁, hf₁u⟩ Df Drf hrd0 hD₁ hDrf
    have hmd : Finsupp.mapDomain rp Df = 0 := by
      rw [hDfdef, Finsupp.mapDomain_smul, Finsupp.mapDomain_sub, mapDomain_EP_eq_of_apply_eq C rp P Q hQ,
        mapDomain_EP_eq_of_apply_eq C rp P P hP0, sub_self, smul_zero]
    rw [hmd] at e
    rw [e] at hDrf
    have hmem : rd ⟨f₁, hf₁u⟩ ∈ B.LSp (C.PlaceSumDivisor₂ P) :=
      mem_of_eff hDrf (by rw [zero_add]; exact EP_nonneg₂ C P)
    obtain ⟨κ, hκ⟩ := mem_range_algebraMap_of_ell_eq_one C hF (EP_nonneg₂ C P) hPl hmem
    refine ⟨κ, ?_, hκ.symm⟩
    rintro rfl; rw [map_zero] at hκ; exact hrd0 hκ.symm
  obtain ⟨κ, hκ0, hrdκ⟩ := hκ
  obtain ⟨c, a, hcw, hρc, ha, h, hfh, hrdh⟩ := exists_eq_const_add_mul_reduction_nonconstant hRj f₁ hf₁u κ hκ0 hrdκ hnc
  apply hrdh
  refine mem_range_algebraMap_of_ell_eq_one C hF (EP_nonneg₂ C P) hPl (mem_riemannRochSpace_iff_inL₅.2 ?_)
  intro V t ht
  by_cases hV : ∃ j, P j = V
  · obtain ⟨j, rfl⟩ := hV
    rw [EP_apply_eq_ite C P (P j) j (fun i hi => hPi hi), if_pos rfl]
    obtain ⟨τ, hτFL, ε, hτU, hσU, hε, exists_place_above₆⟩ :=
      exists_fibre_uniformizer hCr hJ8 hp hUm C hC s u rd rp hs0 hRj (P j) (Q j) (hP0 j) (hPt j) (hQ j)
    have hD : ∀ x, rp x = P j →
        Df x = (if x = Q j then (m : ℤ) else 0) - (if x = P j then (m : ℤ) else 0) := by
      intro x hx
      have huQ : ∀ i, Q i = x → i = j := by
        intro i hi; apply hPi; rw [← hQ i, hi, hx]
      have huP : ∀ i, P i = x → i = j := by
        intro i hi; apply hPi; rw [← hP0 i, hi, hx]
      rw [hDfdef, Finsupp.smul_apply, Finsupp.sub_apply, EP_apply_eq_ite C Q x j huQ,
        EP_apply_eq_ite C P x j huP]
      split_ifs <;> simp
    have hcore := reduction_at_most_simple_pole_on_fibre C hF hRj (P j) (Q j) τ hτFL ε hε hτU hσU
      (fun x hx => ⟨(exists_place_above₆ x hx).2.1, (exists_place_above₆ x hx).2.2⟩) f₁ Df m hD₁ hD hm c a hcw hρc ha h hfh
    rw [place_valuation_eq_of_isUnif ht hτU]
    exact hcore
  · push Not at hV
    rw [tupleDivisor_apply_eq_zero_of_forall_ne C P V hV, neg_zero, zpow_zero]
    have hmemV : rd h ∈ V.1 := by
      refine (hRj.2.2.2.2.2.2.2.1 h V ?_).1
      intro x hx
      have hxP : ∀ i, P i ≠ x := by
        intro i hi; exact hV i (by rw [← hx, ← hi, hP0 i])
      have hxQ : ∀ i, Q i ≠ x := by
        intro i hi; exact hV i (by rw [← hx, ← hi, hQ i])
      have hDx : Df x = 0 := by
        rw [hDfdef, Finsupp.smul_apply, Finsupp.sub_apply, tupleDivisor_apply_eq_zero_of_forall_ne C Q x hxQ,
          tupleDivisor_apply_eq_zero_of_forall_ne C P x hxP]
        simp
      obtain ⟨tx, htx⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 x
      have hfx : x.1.valuation f₁ = 1 := by rw [hD₁ x tx htx, hDx, zpow_zero]
      have he : (h : C.F) = (f₁ - algebraMap Ω C.F c) * algebraMap Ω C.F a⁻¹ := by
        rw [hfh, add_sub_cancel_left, mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
          map_one, one_mul]
      rw [he, ← ValuationSubring.valuation_le_one_iff, map_mul]
      exact mul_le_one' ((Valuation.map_sub _ _ _).trans
        (max_le hfx.le (place_valuation_algebraMap_le_one₇ x c))) (place_valuation_algebraMap_le_one₇ x _)
    exact (V.1.valuation_le_one_iff _).2 hmemV

end PadicSections.G.ThetaVarieties
