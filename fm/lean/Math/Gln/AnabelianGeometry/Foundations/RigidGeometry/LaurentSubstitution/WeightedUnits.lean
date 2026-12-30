import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.ParameterInverse
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6SbC
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

def HasGeometricCoeffBound (c : ℝ) (x : K) (n : ℤ) : Prop := ∀ j m, ‖L.co x j m‖ ≤ c ^ (n - m)

theorem norm_le_of_hasSum_of_forall_le₂ {ι : Type} {f : ι → S} {s : S} {C : ℝ} (hC : 0 ≤ C) (hf : HasSum f s)
    (h : ∀ i, ‖f i‖ ≤ C) : ‖s‖ ≤ C := by
  rw [← hf.tsum_eq]; exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC h

theorem hasGeometricCoeffBound_mul {c : ℝ} (hc : 0 < c) {x y : K} {n n' : ℤ} (hx : HasGeometricCoeffBound L c x n) (hy : HasGeometricCoeffBound L c y n') :
    HasGeometricCoeffBound L c (x * y) (n + n') := by
  intro j m
  refine norm_le_of_hasSum_of_forall_le₂ (zpow_nonneg hc.le _) (L.mu x y j m) (fun i => ?_)
  rw [norm_mul]
  calc ‖L.co x j i‖ * ‖L.co y j (m - i)‖ ≤ c ^ (n - i) * c ^ (n' - (m - i)) :=
        mul_le_mul (hx j i) (hy j (m - i)) (norm_nonneg _) (zpow_nonneg hc.le _)
    _ = c ^ (n + n' - m) := by rw [← zpow_add₀ hc.ne']; congr 1; ring

theorem hasGeometricCoeffBound_one {c : ℝ} (hc : 0 < c) : HasGeometricCoeffBound L c 1 0 := by
  intro j m
  rw [laurentCoeff_one₂]
  split_ifs with h
  · subst h; simp
  · rw [norm_zero]; exact zpow_nonneg hc.le _

theorem hasGeometricCoeffBound_neg {c : ℝ} {x : K} {n : ℤ} (hx : HasGeometricCoeffBound L c x n) : HasGeometricCoeffBound L c (-x) n := by
  intro j m
  rw [map_neg, Pi.neg_apply, Pi.neg_apply, norm_neg]
  exact hx j m

theorem hasGeometricCoeffBound_pow₂ {c : ℝ} (hc : 0 < c) {x : K} (hx : HasGeometricCoeffBound L c x 0) (k : ℕ) : HasGeometricCoeffBound L c (x ^ k) 0 := by
  induction k with
  | zero => rw [pow_zero]; exact hasGeometricCoeffBound_one L hc
  | succ k ih =>
    rw [pow_succ]
    have := hasGeometricCoeffBound_mul L hc ih hx
    rwa [add_zero] at this

def DiscCoeffAddHom (j : Fin (r + 1)) (m : ℤ) : K →+ S :=
  (Pi.evalAddMonoidHom (fun _ : ℤ => S) m).comp ((Pi.evalAddMonoidHom (fun _ : Fin (r + 1) => ℤ → S) j).comp L.co)

theorem discCoeffAddHom_apply (j : Fin (r + 1)) (m : ℤ) (x : K) : DiscCoeffAddHom L j m x = L.co x j m := rfl

theorem discCoeffAddHom_cont (j : Fin (r + 1)) (m : ℤ) : Continuous (DiscCoeffAddHom L j m) :=
  AddMonoidHomClass.continuous_of_bound (DiscCoeffAddHom L j m) 1 (fun x => by rw [discCoeffAddHom_apply, one_mul]; exact norm_laurentCoeff_le₂ L x j m)

theorem co_hasSum {ι : Type} {g : ι → K} {s : K} (hs : HasSum g s) (j : Fin (r + 1)) (m : ℤ) :
    HasSum (fun k => L.co (g k) j m) (L.co s j m) :=
  hs.map (DiscCoeffAddHom L j m) (discCoeffAddHom_cont L j m)

theorem hasGeometricCoeffBound_hasSum {c : ℝ} (hc : 0 < c) {n : ℤ} {g : ℕ → K} {s : K} (hs : HasSum g s)
    (hg : ∀ k, HasGeometricCoeffBound L c (g k) n) : HasGeometricCoeffBound L c s n := fun j m =>
  norm_le_of_hasSum_of_forall_le₂ (zpow_nonneg hc.le _) (co_hasSum L hs j m) (fun k => hg k j m)

end O6SbC

section DiscCoefficientHom
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem laurentCoeff_of_of_norm_le_one (t : LaurentCoefficientFamily r S) (hn : ∀ j i, i < 0 → t j i = 0) (hb : ∀ j i, ‖t j i‖ ≤ 1) : L.co (L.of t) = t :=
  laurentCoeff_of_of_nonneg_support L t 1 hb hn

theorem norm_laurentParameterInv_le_one : ‖LaurentParameterInv L‖ ≤ 1 :=
  norm_le_of_laurentCoeff_le L zero_le_one (fun j i => by
    rw [coeff_laurentParameterInv]
    by_cases h : i = -1
    · subst h; simp
    · show ‖(Pi.single (-1 : ℤ) (1 : S) : ℤ → S) i‖ ≤ 1
      rw [Pi.single_eq_of_ne h, norm_zero]; exact zero_le_one)

theorem norm_shiftedInverseCoeffFamily_le_one (t : LaurentCoefficientFamily r S) (h1 : ∀ j, ‖t j 1‖ = 1) (hb : ∀ j i, ‖t j i‖ ≤ 1) : ‖L.of (ShiftedInverseCoeffFamily t)‖ ≤ 1 :=
  norm_le_of_laurentCoeff_le L zero_le_one (fun j i => by
    rw [coeff_of_shiftedInverseCoeffFamily L t h1 hb]; unfold ShiftedInverseCoeffFamily; split_ifs
    · simp
    · exact norm_coeff_shiftedPowerSeries_inv_le_one t j (h1 j) (hb j) _)

theorem laurentParameter_mul_shifted_add_const (t : LaurentCoefficientFamily r S) (hn : ∀ j i, i < 0 → t j i = 0) (hb : ∀ j i, ‖t j i‖ ≤ 1) :
    LaurentParameter L * L.of (ShiftedCoeffFamily t) + L.of (fun j => Pi.single (0 : ℤ) (t j 0)) = L.of t := by
  apply laurentCoeff_injective₂ L
  funext j n
  rw [map_add, Pi.add_apply, Pi.add_apply, coeff_laurentParameter_mul, coeff_of_shiftedCoeffFamily L t hb, laurentCoeff_of_single, laurentCoeff_of_of_norm_le_one L t hn hb]
  simp only [ShiftedCoeffFamily]
  by_cases h : n = 0
  · subst h; simp
  · show _ + (Pi.single (0 : ℤ) (t j 0) : ℤ → S) n = _
    rw [Pi.single_eq_of_ne h, add_zero]
    split_ifs with h2
    · exact (hn j n (by omega)).symm
    · congr 1; ring

theorem exists_unit_hasGeometricCoeffBound (hK : IsCompleteUltrametricRing K) (t : LaurentCoefficientFamily r S) (hn : ∀ j i, i < 0 → t j i = 0) (h0 : ∀ j, ‖t j 0‖ < 1)
    (h1 : ∀ j, ‖t j 1‖ = 1) (hb : ∀ j i, ‖t j i‖ ≤ 1) :
    ∃ U : Kˣ, L.co U = t ∧ ‖(U : K)‖ ≤ 1 ∧ ‖((U⁻¹ : Kˣ) : K)‖ ≤ 1 ∧ ∀ c, 0 < c → c ≤ 1 → (∀ j, ‖t j 0‖ ≤ c) →
      HasGeometricCoeffBound L c U 1 ∧ HasGeometricCoeffBound L c ((U⁻¹ : Kˣ) : K) (-1) := by
  haveI : CompleteSpace K := hK.2.1
  haveI : IsUltrametricDist K := hK.1
  set q := Finset.univ.sup' Finset.univ_nonempty (fun j => ‖t j 0‖) with hq
  have hq1 : q < 1 := (Finset.sup'_lt_iff _).2 (fun j _ => h0 j)
  have hqj : ∀ j, ‖t j 0‖ ≤ q := fun j => Finset.le_sup' (fun j => ‖t j 0‖) (Finset.mem_univ j)
  have hq0 : 0 ≤ q := le_trans (norm_nonneg _) (hqj 0)
  have hC0 := laurentCoeff_of_single L (fun j => t j 0) 0
  have hUV := shiftedCoeffFamily_mul_inverse_eq_one L t h1 hb
  have hTT := laurentParameter_mul_inv L
  have hC0n : ‖L.of (fun j => Pi.single (0 : ℤ) (t j 0))‖ ≤ q := norm_le_of_laurentCoeff_le L hq0 (fun j i => by
    rw [hC0]
    by_cases h : i = 0
    · subst h; simp [hqj]
    · show ‖(Pi.single (0 : ℤ) (t j 0) : ℤ → S) i‖ ≤ q
      rw [Pi.single_eq_of_ne h, norm_zero]; exact hq0)
  set w : K := L.of (fun j => Pi.single (0 : ℤ) (t j 0)) * LaurentParameterInv L * L.of (ShiftedInverseCoeffFamily t) with hwdef
  have hwn : ‖w‖ ≤ q := by
    calc ‖w‖ ≤ ‖L.of (fun j => Pi.single (0 : ℤ) (t j 0)) * LaurentParameterInv L‖ * ‖L.of (ShiftedInverseCoeffFamily t)‖ := norm_mul_le _ _
      _ ≤ (q * 1) * 1 := by
        apply mul_le_mul _ (norm_shiftedInverseCoeffFamily_le_one L t h1 hb) (norm_nonneg _) (by positivity)
        exact (norm_mul_le _ _).trans (mul_le_mul hC0n (norm_laurentParameterInv_le_one L) (norm_nonneg _) hq0)
      _ = q := by ring
  have hw : ‖-w‖ < 1 := by rw [norm_neg]; exact lt_of_le_of_lt hwn hq1
  let UT : Kˣ := ⟨LaurentParameter L, LaurentParameterInv L, hTT, by rw [mul_comm]; exact hTT⟩
  let UU : Kˣ := ⟨L.of (ShiftedCoeffFamily t), L.of (ShiftedInverseCoeffFamily t), hUV, by rw [mul_comm]; exact hUV⟩
  let UO : Kˣ := Units.oneSub (-w) hw
  have hval : ((UT * UU * UO : Kˣ) : K) = L.of t := by
    rw [← laurentParameter_mul_shifted_add_const L t hn hb]
    show LaurentParameter L * L.of (ShiftedCoeffFamily t) * (1 - -w) = _
    rw [hwdef]
    calc LaurentParameter L * L.of (ShiftedCoeffFamily t) * (1 - -(L.of (fun j => Pi.single (0 : ℤ) (t j 0)) * LaurentParameterInv L * L.of (ShiftedInverseCoeffFamily t)))
        = LaurentParameter L * L.of (ShiftedCoeffFamily t) + L.of (fun j => Pi.single (0 : ℤ) (t j 0)) * (LaurentParameter L * LaurentParameterInv L) * (L.of (ShiftedCoeffFamily t) * L.of (ShiftedInverseCoeffFamily t)) := by ring
      _ = _ := by rw [hTT, hUV, mul_one, mul_one]
  have hinv : (((UT * UU * UO)⁻¹ : Kˣ) : K) = (∑' k : ℕ, (-w) ^ k) * L.of (ShiftedInverseCoeffFamily t) * LaurentParameterInv L := by
    rw [mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul, ← mul_assoc]
    rfl
  have hgeo : HasSum (fun k : ℕ => (-w) ^ k) (∑' k : ℕ, (-w) ^ k) := (summable_geometric_of_norm_lt_one hw).hasSum
  refine ⟨UT * UU * UO, by rw [hval, laurentCoeff_of_of_norm_le_one L t hn hb], ?_, ?_, ?_⟩
  · rw [hval]; exact norm_le_of_laurentCoeff_le L zero_le_one (fun j i => by rw [laurentCoeff_of_of_norm_le_one L t hn hb]; exact hb j i)
  · rw [hinv]
    have hs : ‖∑' k : ℕ, (-w) ^ k‖ ≤ 1 := by
      apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one
      intro k
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [pow_zero]; exact hK.2.2
      · exact (norm_pow_le' _ hk).trans (pow_le_one₀ (norm_nonneg _) hw.le)
    calc _ ≤ ‖(∑' k : ℕ, (-w) ^ k) * L.of (ShiftedInverseCoeffFamily t)‖ * ‖LaurentParameterInv L‖ := norm_mul_le _ _
      _ ≤ (1 * 1) * 1 := mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hs (norm_shiftedInverseCoeffFamily_le_one L t h1 hb) (norm_nonneg _) zero_le_one))
          (norm_laurentParameterInv_le_one L) (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  · intro c hc hc1 htc
    constructor
    · intro j m
      rw [hval, laurentCoeff_of_of_norm_le_one L t hn hb]
      rcases lt_trichotomy m 0 with hm | hm | hm
      · rw [hn j m hm, norm_zero]; exact zpow_nonneg hc.le _
      · subst hm; simpa using htc j
      · exact (hb j m).trans (one_le_zpow_of_nonpos₀ hc hc1 (by omega))
    · rw [hinv]
      have hC0w : HasGeometricCoeffBound L c (L.of (fun j => Pi.single (0 : ℤ) (t j 0))) 1 := by
        intro j m
        rw [hC0]
        by_cases h : m = 0
        · subst h; simpa using htc j
        · show ‖(Pi.single (0 : ℤ) (t j 0) : ℤ → S) m‖ ≤ _
          rw [Pi.single_eq_of_ne h, norm_zero]; exact zpow_nonneg hc.le _
      have hTiw : HasGeometricCoeffBound L c (LaurentParameterInv L) (-1) := by
        intro j m
        rw [coeff_laurentParameterInv]
        by_cases h : m = -1
        · subst h; simp
        · show ‖(Pi.single (-1 : ℤ) (1 : S) : ℤ → S) m‖ ≤ _
          rw [Pi.single_eq_of_ne h, norm_zero]; exact zpow_nonneg hc.le _
      have hVw : HasGeometricCoeffBound L c (L.of (ShiftedInverseCoeffFamily t)) 0 := by
        intro j m
        rw [coeff_of_shiftedInverseCoeffFamily L t h1 hb]; unfold ShiftedInverseCoeffFamily; split_ifs with hm
        · rw [norm_zero]; exact zpow_nonneg hc.le _
        · exact (norm_coeff_shiftedPowerSeries_inv_le_one t j (h1 j) (hb j) _).trans (one_le_zpow_of_nonpos₀ hc hc1 (by omega))
      have hww : HasGeometricCoeffBound L c (-w) 0 := by
        apply hasGeometricCoeffBound_neg
        have := hasGeometricCoeffBound_mul L hc (hasGeometricCoeffBound_mul L hc hC0w hTiw) hVw
        simpa [hwdef] using this
      have hsw : HasGeometricCoeffBound L c (∑' k : ℕ, (-w) ^ k) 0 := hasGeometricCoeffBound_hasSum L hc hgeo (hasGeometricCoeffBound_pow₂ L hc hww)
      have := hasGeometricCoeffBound_mul L hc (hasGeometricCoeffBound_mul L hc hsw hVw) hTiw
      simpa using this
end DiscCoefficientHom
end PadicSections.G.LocalCurveModels
