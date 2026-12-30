import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.CMCharacterTwists
open scoped Classical
noncomputable section
namespace ArchimedeanWhittakerTheory.InfinityTypeSeparation
open AutomorphicRepresentationsGL DirichletSeriesPositivity BaseChangeAndInduction.Ar
def Ok (X : Multiset (ℤ × ℂ)) : Prop := ∀ x ∈ X, |x.2.re| < 1 ∧ 1 ≤ x.1.natAbs
theorem one_le_abs {x : ℤ} (h : 1 ≤ x.natAbs) : (1 : ℝ) ≤ |(x : ℝ)| := by
  have : (1 : ℤ) ≤ |x| := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast this
theorem ord_eq_P' {X : Multiset (ℤ × ℂ)} (hX : Ok X) {t : ℂ} (ht : t.re < 1 / 2) :
    (X.map fun x => pole (t + yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)).sum = P X t := by
  unfold P
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  have b := abs_lt.1 (hX x hx).1
  have c := one_le_abs (hX x hx).2
  have c' : (1 : ℝ) ≤ x.1.natAbs := by exact_mod_cast (hX x hx).2
  have : pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2) = 0 := pole_of_pos (by simp; linarith)
  rw [this, sub_zero]
theorem P_eq_zero' {X : Multiset (ℤ × ℂ)} (hX : Ok X) {t : ℂ} (ht : 1 / 2 ≤ t.re) : P X t = 0 := by
  unfold P
  refine Multiset.sum_eq_zero fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  have b := abs_lt.1 (hX x hx).1
  have c := one_le_abs (hX x hx).2
  have c' : (1 : ℝ) ≤ x.1.natAbs := by exact_mod_cast (hX x hx).2
  exact pole_of_pos (by simp [yv]; linarith)
theorem core' {X Y : Multiset (ℤ × ℂ)} (hX : Ok X) (hY : Ok Y) {C : ℂ} (hC : C ≠ 0)
    (e : BaseChangeAndInduction.MeromorphicEq (gR X) fun s => C * gR Y s) : X.map yv = Y.map yv := by
  have hP : ∀ t, P X t = P Y t := fun t => by
    by_cases ht : t.re < 1 / 2
    · have o1 := (hasOrd_gammaQuotient X t).2
      have o2 := ((hasOrd_zero (f := fun _ => C) analyticAt_const hC).mul (hasOrd_gammaQuotient Y t)).2
      rw [e.order t] at o1
      rw [o1, zero_add] at o2
      have := WithTop.coe_injective o2
      rwa [ord_eq_P' hX ht, ord_eq_P' hY ht] at this
    · rw [P_eq_zero' hX (not_lt.1 ht), P_eq_zero' hY (not_lt.1 ht)]
  ext y
  have a := P_succ X (-y)
  have b := P_succ Y (-y)
  rw [neg_neg, hP, hP] at a
  rw [neg_neg] at b
  have : ((X.map yv).count y : ℤ) = (Y.map yv).count y := by linarith
  exact_mod_cast this
variable {ι : Type} [Fintype ι]
theorem sep' (X Y : ι → Multiset (ℤ × ℂ)) (hX : ∀ i, ∀ x ∈ X i, |x.2.re| < 1)
    (hY : ∀ i, ∀ x ∈ Y i, |x.2.re| < 1)
    (H : ∀ a : ι → ℤ, (∀ j, ((gammaWeightBound X Y : ℕ) : ℤ) + 2 ≤ |a j|) → (sh a X).map yv = (sh a Y).map yv) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  set L := gammaWeightBound X Y
  let e := Fintype.equivFin ι
  let c : ι → ℕ := fun j => (L + 2) * ((e j : ℕ) + 1)
  have hLc : ∀ j, L + 2 ≤ c j := fun j => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hL : ∀ j x, x ∈ X j ∨ x ∈ Y j → x.1.natAbs ≤ 2 * c j := fun j x h => by
    have := natAbs_weight_le_bound (i := j) h
    have := hLc j
    omega
  have hz : ∀ j x, x ∈ X j ∨ x ∈ Y j → |x.2.re| < 1 := fun j x h => h.elim (hX j x) (hY j x)
  have hl : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(x.1 : ℝ)| ≤ L := fun j x h => by
    have h1 := natAbs_weight_le_bound (i := j) h
    have : |x.1| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have hc : ∀ i j, i ≠ j → 2 * (((L : ℝ) + 2) / 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := fun i j hij => by
    have d : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h => hij (e.injective (Fin.ext (by omega)))
    have h1 := Int.one_le_abs d
    have h2 : ((L : ℤ) + 2) ≤ |((c i : ℕ) : ℤ) - (c j : ℕ)| := by
      rw [show ((c i : ℕ) : ℤ) - (c j : ℕ) = ((L : ℤ) + 2) * (((e i : ℕ) : ℤ) - (e j : ℕ)) by
        simp only [c]; push_cast; ring, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < L + 2)]
      nlinarith
    have h3 : ((L : ℝ) + 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := by exact_mod_cast h2
    linarith
  have Hp : (sh (fun j => (c j : ℤ)) X).map yv = (sh (fun j => (c j : ℤ)) Y).map yv := H _ fun j => by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hLc j
  have Hn : (sh (fun j => -(c j : ℤ)) X).map yv = (sh (fun j => -(c j : ℤ)) Y).map yv := H _ fun j => by
    rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hLc j
  refine ⟨helper (fun j => (c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 + (x.1 : ℂ) / 2) (((L : ℝ) + 2) / 2)
    (fun j x h => by simpa using gammaShift_add_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hp i,
    helper (fun j => -(c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 - (x.1 : ℂ) / 2) (((L : ℝ) + 2) / 2)
    (fun j x h => by simpa using gammaShift_sub_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hn i⟩
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
end ArchimedeanWhittakerTheory.InfinityTypeSeparation
