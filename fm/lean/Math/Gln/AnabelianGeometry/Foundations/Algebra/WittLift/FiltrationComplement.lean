import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.FiltrationStability

noncomputable section

namespace PadicSections
namespace G
namespace FiltrationComplement

open Polynomial PadicSections.G.StableImageTrace PadicSections.G.PsiOnFractions

variable {R : Type} [CommRing R] (Y : Finset R)

theorem exists_phi (z : A0 R Y) : ∃ (n : ℕ) (V : R[X]), z = Phi Y n V := by
  obtain ⟨⟨V, ⟨_, ⟨n, rfl⟩⟩⟩, hV⟩ := IsLocalization.surj (Submonoid.powers (VanishingPolyWithZero Y)) z
  refine ⟨n, V, ?_⟩
  rw [phi_apply]
  simp only at hV
  calc z = z * (algebraMap R[X] (A0 R Y) (VanishingPolyWithZero Y ^ n) * wA Y ^ n) := by
        rw [map_pow, ← mul_pow, e_mul_w, one_pow, mul_one]
    _ = _ := by rw [← mul_assoc, hV]

theorem exh (z : A0 R Y) : ∃ k, z ∈ PoleOrderFiltrationStep R Y k := by
  obtain ⟨n, V, rfl⟩ := exists_phi Y z
  refine ⟨n + V.natDegree, ?_⟩
  rw [phi_shift n V.natDegree]
  apply mem_fn_of
  refine (natDegree_mul_le).trans ?_
  have h1 : (VanishingPolyWithZero Y ^ V.natDegree).natDegree ≤ V.natDegree * (Y.card + 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_Ep_le_card_add_one Y))
  simp only [PoleFiltrationDimension]
  nlinarith

section NT

variable [Nontrivial R]

theorem deg_mul_lt {G F T : R[X]} (hG : G.Monic) (hF : F.Monic)
    (hT : T.degree < F.degree) : (G * T).degree < (G * F).degree := by
  by_cases h0 : T = 0
  · subst h0
    rw [mul_zero, degree_zero]
    exact bot_lt_iff_ne_bot.2 (fun h => (hG.mul hF).ne_zero (degree_eq_bot.1 h))
  · apply degree_lt_degree
    rw [natDegree_mul' (by rw [hG.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.2 h0),
      hG.natDegree_mul hF]
    have := natDegree_lt_natDegree h0 hT
    omega

def FiltrationComplementSubmodule (k : ℕ) : Submodule R (A0 R Y) where
  carrier := {z | ∃ (M : ℕ) (Q T : R[X]), z = Phi Y (k + M) (VanishingPolyWithZero Y ^ M * Q + T) ∧
    T.degree < (VanishingPolyWithZero Y ^ M).degree ∧ ∀ j ≤ PoleFiltrationDimension Y k, Q.coeff j = 0}
  zero_mem' := ⟨0, 0, 0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨M1, Q1, T1, rfl, h1, c1⟩ ⟨M2, Q2, T2, rfl, h2, c2⟩
    refine ⟨M1 + M2, Q1 + Q2, VanishingPolyWithZero Y ^ M2 * T1 + VanishingPolyWithZero Y ^ M1 * T2, ?_, ?_, ?_⟩
    · rw [phi_shift (k + M1) M2, phi_shift (k + M2) M1,
        show k + M2 + M1 = k + (M1 + M2) by omega, show k + M1 + M2 = k + (M1 + M2) by omega, ← map_add]
      congr 1
      ring
    · have m := (monic_Ep Y)
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [show VanishingPolyWithZero Y ^ (M1 + M2) = VanishingPolyWithZero Y ^ M2 * VanishingPolyWithZero Y ^ M1 by rw [← pow_add, add_comm]]
        exact deg_mul_lt (m.pow _) (m.pow _) h1
      · rw [pow_add]
        exact deg_mul_lt (m.pow _) (m.pow _) h2
    · intro j hj
      rw [coeff_add, c1 j hj, c2 j hj, add_zero]
  smul_mem' := by
    rintro c z ⟨M, Q, T, rfl, h, hc⟩
    refine ⟨M, c • Q, c • T, ?_, (degree_smul_le c T).trans_lt h, ?_⟩
    · rw [← map_smul, smul_add, mul_smul_comm]
    · intro j hj
      rw [coeff_smul, hc j hj, smul_zero]

theorem isCompl (k : ℕ) : IsCompl (PoleOrderFiltrationStep R Y k) (FiltrationComplementSubmodule Y k) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨P, hP, rfl⟩ := exists_of_mem_fn k z hz
    obtain ⟨M, Q, T, hzT, hT, hQ⟩ := hz'
    rw [phi_shift k M] at hzT
    have hV := phi_inj Y _ hzT
    have m := (monic_Ep Y).pow M
    have u1 := mul_divByMonic_cancel_left P m
    have u2 := (div_modByMonic_unique (f := VanishingPolyWithZero Y ^ M * P) Q T m ⟨by rw [hV]; ring, hT⟩).1
    have hPQ : P = Q := u1.symm.trans u2
    have hP0 : P = 0 := by
      ext j
      rw [coeff_zero]
      by_cases hj : j ≤ PoleFiltrationDimension Y k
      · rw [hPQ]; exact hQ j hj
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    obtain ⟨n, V, rfl⟩ := exists_phi Y z
    rw [phi_shift n k, add_comm n k]
    have m := (monic_Ep Y).pow n
    set V' := VanishingPolyWithZero Y ^ k * V
    set Q := V' /ₘ VanishingPolyWithZero Y ^ n
    set T := V' %ₘ VanishingPolyWithZero Y ^ n
    set Qlo : R[X] := ∑ j ∈ Finset.range (PoleFiltrationDimension Y k + 1), C (Q.coeff j) * X ^ j with hQlo
    have hlo : ∀ j, Qlo.coeff j = if j < PoleFiltrationDimension Y k + 1 then Q.coeff j else 0 := by
      intro j
      rw [hQlo, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    have hdeg : Qlo.natDegree ≤ PoleFiltrationDimension Y k := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have : PoleFiltrationDimension Y k < j := by exact_mod_cast hj
      rw [hlo, if_neg (by omega)]
    rw [Submodule.mem_sup]
    refine ⟨Phi Y k Qlo, mem_fn_of k Qlo hdeg, Phi Y (k + n) (VanishingPolyWithZero Y ^ n * (Q - Qlo) + T),
      ⟨n, Q - Qlo, T, rfl, degree_modByMonic_lt _ m, ?_⟩, ?_⟩
    · intro j hj
      rw [coeff_sub, hlo, if_pos (by omega), sub_self]
    · rw [phi_shift k n, ← map_add]
      congr 1
      have := modByMonic_add_div V' (VanishingPolyWithZero Y ^ n)
      rw [← this]
      ring

end NT

end FiltrationComplement
end G
end PadicSections
