import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.TorsionStep
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Basis
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ClassOfPointDifference

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.ArtinSchreierPicard

theorem Xt_base_of_Xt {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (hX : IsConstantFieldExtension₄ l κ F K L) : IsConstantFieldExtension₄ l κ F κ F := by
  obtain ⟨h1, h2, h3, h4, -, h6, -, -, -⟩ := hX
  refine ⟨h1, h2, h3, h4, h3, h6, h6, ⟨?_, fun s hs => ?_⟩, fun c => rfl⟩
  · rw [eq_top_iff]
    intro x _
    exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  · simpa using hs

theorem mem_p0_of_torsion {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : IsFunField κ F)
    (x : Pic κ F) (M : ℕ) (hM : 1 ≤ M) (hx : M • x = 0) : x ∈ P0 κ F := by
  have hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hB := PadicSections.V.CBaseT_base κ F hF
  have hdeg1 : ∀ V : HPlace κ F, V.deg = 1 := hB.2.2.2.2.2.1
  obtain ⟨Q0⟩ : Nonempty (HPlace κ F) := by
    have := hB.2.2.2.2.1
    exact inferInstance
  have key : ∀ D : HDiv κ F, (QuotientAddGroup.mk D : Pic κ F) - degHom κ F D • QuotientAddGroup.mk (Finsupp.single Q0 1)
      ∈ P0 κ F := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D1 D2 h1 h2 =>
      have e : (QuotientAddGroup.mk (D1 + D2) : Pic κ F) - degHom κ F (D1 + D2) •
          QuotientAddGroup.mk (Finsupp.single Q0 1) =
          ((QuotientAddGroup.mk D1 : Pic κ F) - degHom κ F D1 • QuotientAddGroup.mk (Finsupp.single Q0 1)) +
          ((QuotientAddGroup.mk D2 : Pic κ F) - degHom κ F D2 • QuotientAddGroup.mk (Finsupp.single Q0 1)) := by
        rw [map_add, add_smul, QuotientAddGroup.mk_add]; abel
      rw [e]; exact (P0 κ F).add_mem h1 h2
    | single Q n =>
      have e1 : Finsupp.single Q n = n • Finsupp.single Q 1 := (Finsupp.smul_single_one Q n).symm
      have e : (QuotientAddGroup.mk (Finsupp.single Q n) : Pic κ F) - degHom κ F (Finsupp.single Q n) •
          QuotientAddGroup.mk (Finsupp.single Q0 1) = n • df Q Q0 := by
        rw [e1, map_zsmul, PadicSections.B.TranslateDifferenceClass.deg_single, hdeg1, Nat.cast_one, smul_eq_mul, mul_one, df,
          QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_sub, smul_sub]
      rw [e]
      exact (P0 κ F).zsmul_mem (AddSubgroup.subset_closure ⟨Q, Q0, rfl⟩) n
  have hM0 : M ≠ 0 := by omega
  obtain ⟨x0, rfl⟩ := tors_range hDeg hF M hM0 x 1 (by simpa using hx)
  induction x0 using QuotientAddGroup.induction_on with
  | H D =>
    have h := key (D : HDiv κ F)
    have hD : degHom κ F (D : HDiv κ F) = 0 := D.2
    rw [hD, zero_smul, sub_zero] at h
    exact h

theorem exists_primary_torsion_nsmul_eq {p : ℕ} [hp : Fact p.Prime] {κ F : Type} [Field κ] [Field F] [Algebra κ F] (T : PicardTorsionBasis p κ F)
    (t : Pic κ F) (m : ℕ) (ht : p ^ m • t = 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ t', (∃ m' : ℕ, p ^ m' • t' = 0) ∧ k • t' = t := by
  obtain ⟨v, rfl⟩ := T.rng t m ht
  set w : Fin T.w → ℚ_[p] := ((k : ℚ_[p]))⁻¹ • v with hw
  have hk' : (k : ℚ_[p]) ≠ 0 := by exact_mod_cast hk
  refine ⟨T.b w, ?_, ?_⟩
  · obtain ⟨m', hm'⟩ := pow_unbounded_of_one_lt (∑ i, ‖w i‖) (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
    refine ⟨m', ?_⟩
    rw [← map_nsmul, (T.ker _).2]
    intro i
    have hi : ‖w i‖ ≤ ∑ j, ‖w j‖ :=
      Finset.single_le_sum (f := fun j => ‖w j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
    have hpos : (0 : ℝ) < (p : ℝ) ^ m' := pow_pos (by exact_mod_cast hp.out.pos) _
    rw [inv_mul_le_iff₀ hpos, mul_one]
    linarith
  · rw [← map_nsmul]
    congr 1
    ext i
    simp [hw, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk']

theorem map_eq_zero_on_coprime_torsion {G : Type} [AddCommGroup G] (A : G →+ G) (l : ℕ)
    (hp : ∀ p : ℕ, p.Prime → p ≠ l → ∀ (r : ℕ) (x : G), p ^ r • x = 0 → A x = 0) :
    ∀ (N : ℕ), ¬ l ∣ N → ∀ x : G, N • x = 0 → A x = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hlN x hx
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · exact absurd (dvd_zero l) hlN
      · rw [one_smul] at hx; rw [hx, map_zero]
    · have hN0 : N ≠ 0 := by omega
      have hpr : N.minFac.Prime := Nat.minFac_prime (by omega)
      have hpN : N.minFac ∣ N := Nat.minFac_dvd N
      have hpl : N.minFac ≠ l := fun h => hlN (h ▸ hpN)
      obtain ⟨k, m, hm, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 N.minFac hpr.ne_one
      have hk : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hNe
        exact hm (hNe ▸ hpN)
      have hm0 : m ≠ 0 := by rintro rfl; simp at hNe; exact hN0 hNe
      have hpk : 2 ≤ N.minFac ^ k := le_trans hpr.two_le (Nat.le_self_pow hk _)
      have hmN : m < N := by
        rw [hNe]
        have : 0 < m := Nat.pos_of_ne_zero hm0
        nlinarith
      have hlm : ¬ l ∣ m := fun h => hlN (hNe ▸ Dvd.dvd.mul_left h _)
      have hcop : Nat.Coprime (N.minFac ^ k) m :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hpr).2 hm)
      have hbez := Nat.gcd_eq_gcd_ab (N.minFac ^ k) m
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      set a := Nat.gcdA (N.minFac ^ k) m
      set b := Nat.gcdB (N.minFac ^ k) m
      have hxs : x = ((m : ℤ) * b) • x + (((N.minFac ^ k : ℕ) : ℤ) * a) • x := by
        rw [← add_smul, add_comm, ← hbez, one_smul]
      have hNz : ((N : ℤ)) • x = 0 := by rw [natCast_zsmul]; exact hx
      have hNc : (N : ℤ) = ((N.minFac ^ k : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hNe
      have h1 : N.minFac ^ k • (((m : ℤ) * b) • x) = 0 := by
        rw [← natCast_zsmul, smul_smul, show ((N.minFac ^ k : ℕ) : ℤ) * ((m : ℤ) * b) = b * (N : ℤ) by
          rw [hNc]; ring, mul_smul, hNz, smul_zero]
      have h2 : m • ((((N.minFac ^ k : ℕ) : ℤ) * a) • x) = 0 := by
        rw [← natCast_zsmul, smul_smul, show (m : ℤ) * (((N.minFac ^ k : ℕ) : ℤ) * a) = a * (N : ℤ) by
          rw [hNc]; ring, mul_smul, hNz, smul_zero]
      rw [hxs, map_add, hp _ hpr hpl k _ h1, ih m hmN hlm _ h2, add_zero]

end PadicSections.G.LocalCurveModels
