import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PrescribedPole

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem exists_fin_intCast_zmod_eq {m : ℕ} (hm : 1 ≤ m) (N : ℤ) :
    ∃ i : Fin m, (N : ZMod m) = ((i : ℕ) : ZMod m) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have h0 := Int.emod_nonneg N hm0.ne'
  have h1 := Int.emod_lt_of_pos N hm0
  refine ⟨⟨(N % m).toNat, by omega⟩, ?_⟩
  show (N : ZMod m) = (((N % m).toNat : ℕ) : ZMod m)
  have h2 : (((N % m).toNat : ℕ) : ℤ) = N % m := Int.toNat_of_nonneg h0
  rw [← Int.cast_natCast, h2, ZMod.intCast_mod]

theorem exists_poleOrder_le_in_residueClass [IsAlgClosed k] (hF : IsFunField k L) (c : HPlace k L) {g : ℤ}
    (hg : IsGenus k L g) {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    ∃ n0 : ℤ, n0 ≤ 2 * g + m - 1 ∧ (n0 : ZMod m) = ((i : ℕ) : ZMod m) ∧
      ∃ z ∈ regularOffPlace c, z ≠ 0 ∧ HasPoleOrderAt c z n0 := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  set r := (((i : ℕ) : ℤ) - 2 * g) % m with hr
  have h0 : 0 ≤ r := Int.emod_nonneg _ hm0.ne'
  have h1 : r < m := Int.emod_lt_of_pos _ hm0
  refine ⟨2 * g + r, by omega, ?_, exists_hasPoleOrderAt_of_two_mul_genus_le hF c hg (by omega)⟩
  rw [← Int.cast_natCast (R := ZMod m), ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨(((i : ℕ) : ℤ) - 2 * g) / m, ?_⟩
  have := Int.emod_add_mul_ediv (((i : ℕ) : ℤ) - 2 * g) m
  rw [← hr] at this
  linarith

theorem sum_aeval_single_mul {m : ℕ} (t : L) (y : Fin m → L) (i : Fin m) (q : Polynomial k) :
    ∑ j, Polynomial.aeval t ((Pi.single i q : Fin m → Polynomial k) j) * y j =
      Polynomial.aeval t q * y i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem regularOffPlace_eq_sum_aeval_mul [IsAlgClosed k] (hF : IsFunField k L) {c : HPlace k L} {t : L} {m : ℕ}
    (hm : 1 ≤ m) (htA : t ∈ regularOffPlace c) (ht : HasPoleOrderAt c t m) {y : Fin m → L} {n : Fin m → ℤ}
    (hl : IsLeastPoleOrderInClass c m y n) :
    ∀ z ∈ regularOffPlace c, ∃ p : Fin m → Polynomial k, z = ∑ i, Polynomial.aeval t (p i) * y i := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have ht0 : t ≠ 0 := by
    intro h
    obtain ⟨u, hu⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF c
    have := ht u hu
    rw [h, map_zero] at this
    exact zpow_ne_zero _ (uniformizer_valuation_ne_zero hu) this.symm
  have key : ∀ K : ℕ, ∀ z ∈ regularOffPlace c, z ≠ 0 → ∀ N : ℤ, HasPoleOrderAt c z N → N.toNat = K →
      ∃ p : Fin m → Polynomial k, z = ∑ i, Polynomial.aeval t (p i) * y i := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih =>
      intro z hzA hz0 N hN hK
      have hN0 := poleOrder_nonneg_of_mem_regularOffPlace hF hzA hz0 hN
      obtain ⟨i, hi⟩ := exists_fin_intCast_zmod_eq hm N
      obtain ⟨hyA, hy0, hyP, hycl, hyl⟩ := hl i
      have hle := hyl z hzA hz0 N hN hi
      obtain ⟨e, he⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n i) N m).1 (hycl.trans hi.symm)
      have he0 : 0 ≤ e := by nlinarith
      set w := t ^ e.toNat * y i with hw
      have hwP : HasPoleOrderAt c w N := fun u hu => by
        have := valuation_zpow_mul_of_hasPoleOrderAt hu ht hyP (e.toNat : ℤ)
        rw [zpow_natCast] at this
        rw [hw, this, Int.toNat_of_nonneg he0]
        congr 1
        linarith
      have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) hy0
      have hwA : w ∈ regularOffPlace c := fun P hP => P.1.mul_mem _ _ (P.1.pow_mem (htA P hP) _) (hyA P hP)
      obtain ⟨a, ha⟩ := exists_sub_mul_poleOrder_lt hF hN hwP hw0
      set q : Polynomial k := Polynomial.C a * Polynomial.X ^ e.toNat with hq
      have hqw : Polynomial.aeval t q * y i = algebraMap k L a * w := by
        rw [hq, hw, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_assoc]
      rcases ha with h0 | ⟨M, hM, hMN⟩
      · refine ⟨Pi.single i q, ?_⟩
        rw [sum_aeval_single_mul, hqw]
        exact sub_eq_zero.1 h0
      · have hz'A : z - algebraMap k L a * w ∈ regularOffPlace c := fun P hP =>
          P.1.sub_mem (hzA P hP) (P.1.mul_mem _ _ (P.2.1 a) (hwA P hP))
        have hz'0 : z - algebraMap k L a * w ≠ 0 := by
          intro h
          obtain ⟨u, hu⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF c
          have := hM u hu
          rw [h, map_zero] at this
          exact zpow_ne_zero _ (uniformizer_valuation_ne_zero hu) this.symm
        have hM0 := poleOrder_nonneg_of_mem_regularOffPlace hF hz'A hz'0 hM
        obtain ⟨p', hp'⟩ := ih M.toNat (by omega) _ hz'A hz'0 M hM rfl
        refine ⟨p' + Pi.single i q, ?_⟩
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        rw [sum_aeval_single_mul, hqw, ← hp', sub_add_cancel]
  intro z hz
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0]⟩
  obtain ⟨N, hN⟩ := exists_hasPoleOrderAt hF c hz0
  exact key N.toNat z hz hz0 N hN rfl

theorem leastPoleElementsGenerate_holds : LeastPoleElementsGenerate := by
  intro k L _ _ _ _ hF c t m g hg hm htA ht
  refine ⟨?_, fun y n hl => ⟨regularOffPlace_eq_sum_aeval_mul hF hm htA ht hl, fun i => ?_⟩⟩
  · have hex : ∀ i : Fin m, ∃ N : ℤ, (∃ z, z ∈ regularOffPlace c ∧ z ≠ 0 ∧ HasPoleOrderAt c z N ∧
        (N : ZMod m) = ((i : ℕ) : ZMod m)) ∧ ∀ N' : ℤ, (∃ z, z ∈ regularOffPlace c ∧ z ≠ 0 ∧ HasPoleOrderAt c z N' ∧
        (N' : ZMod m) = ((i : ℕ) : ZMod m)) → N ≤ N' := by
      intro i
      refine Int.exists_least_of_bdd ⟨0, fun N ⟨z, hzA, hz0, hN, _⟩ =>
        poleOrder_nonneg_of_mem_regularOffPlace hF hzA hz0 hN⟩ ?_
      obtain ⟨n0, -, hcl, z, hzA, hz0, hz⟩ := exists_poleOrder_le_in_residueClass hF c hg hm i
      exact ⟨n0, z, hzA, hz0, hz, hcl⟩
    choose n hn using hex
    choose y hy using fun i => (hn i).1
    refine ⟨y, n, fun i => ⟨(hy i).1, (hy i).2.1, (hy i).2.2.1, (hy i).2.2.2, ?_⟩⟩
    intro z hzA hz0 N hN hcl
    exact (hn i).2 N ⟨z, hzA, hz0, hN, hcl⟩
  · obtain ⟨n0, hn0, hcl, z, hzA, hz0, hz⟩ := exists_poleOrder_le_in_residueClass hF c hg hm i
    exact ((hl i).2.2.2.2 z hzA hz0 n0 hz hcl).trans hn0

end G
end PadicSections
