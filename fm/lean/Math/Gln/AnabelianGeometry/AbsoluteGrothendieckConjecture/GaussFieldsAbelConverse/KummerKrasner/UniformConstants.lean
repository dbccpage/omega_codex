import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Main

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_genOver_le_norm_derivative_eval (hD : IntegralGeneratorDifferentBound) (S : gaussFieldSetting p CC) :
    ∃ (x : CC) (F : Polynomial CC), GenOver S.FF0 S.FF x F ∧ F.natDegree = S.F.natDegree ∧
      (p : ℝ) ^ (-(3 * ((F.natDegree : ℝ) - 1))) ≤ ‖F.derivative.eval x‖ := by
  have hC : S.C' ≤ S.FF0 := by
    intro c hc
    have : c ∈ (S.FF0 : Set CC) := by
      rw [S.FF0_eq]; exact subset_closure (Subfield.subset_closure (Or.inl hc))
    exact this
  have hcl : IsClosed (S.FF0 : Set CC) := by rw [S.FF0_eq]; exact isClosed_closure
  have hden : closure {s : CC | isAlgebraicOverSubfield S.FF0 s} = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← S.dense]
    exact closure_mono fun s hs => isAlgebraicOverSubfield_FF0_of_FF S hs
  have hx0 : isAlgebraicOverSubfield S.FF0 S.x :=
    ⟨S.F, S.F_monic.ne_zero, fun n => (S.F_coeff n).1, S.F_root⟩
  obtain ⟨x, F, hG, hb⟩ := hD p CC S.C' S.FF0 S.x S.norm_p S.C'_algClosed hC hcl hden hx0
  rw [← S.FF_eq] at hG
  exact ⟨x, F, hG, natDegree_eq_of_genOver hG (genOver_FF0_FF S), hb⟩

def settingOfGenerator (S : gaussFieldSetting p CC) (x : CC) (F : Polynomial CC) (h : GenOver S.FF0 S.FF x F) :
    gaussFieldSetting p CC where
  norm_p := S.norm_p
  zp := S.zp
  zp_cont := S.zp_cont
  g := S.g
  C' := S.C'
  C'_closed := S.C'_closed
  C'_algClosed := S.C'_algClosed
  y := S.y
  gauss := S.gauss
  FF0 := S.FF0
  FF0_eq := S.FF0_eq
  x := x
  F := F
  F_monic := h.1
  F_coeff := h.2.1
  F_root := h.2.2.1
  F_min := h.2.2.2.1
  FF := S.FF
  FF_eq := h.2.2.2.2
  dense := S.dense

theorem HyA_mono {S : gaussFieldSetting p CC} {c c' : ℝ} (hc : c ≤ c')
    (h : HyodoCocycleSplittingAt.{0, 0} S c) : HyodoCocycleSplittingAt.{0, 0} S c' := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpc : (p : ℝ) ^ c ≤ (p : ℝ) ^ c' := Real.rpow_le_rpow_of_exponent_le hp1 hc
  intro ε r κ hK I b h1 h2 h3 h4
  obtain ⟨β, x', hβ, hβ0, hx0, hβn, hxn, hrel⟩ := h ε r κ hK I b h1 h2 h3 h4
  exact ⟨β, x', hβ, hβ0, hx0, fun j i => (hβn j i).trans hpc, fun i => (hxn i).trans hpc, hrel⟩

theorem HyB_mono {S : gaussFieldSetting p CC} {c c' : ℝ} (hc : c ≤ c')
    (h : HyodoKummerIndependenceAt S c) : HyodoKummerIndependenceAt S c' := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  intro ε r κ hK β x' k hβ hyp j
  exact (h ε r κ hK β x' k hβ hyp j).trans
    (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))

theorem HyC_mono {S : gaussFieldSetting p CC} {c c' : ℝ} (hc : c ≤ c')
    (h : HyodoKummerCupIndependenceAt S c) : HyodoKummerCupIndependenceAt S c' := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  intro ε r κ hK k β z hβ hz1 hzf hdz i l hil
  exact (h ε r κ hK k β z hβ hz1 hzf hdz i l hil).trans
    (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))

theorem HyA_S (S : gaussFieldSetting p CC) :
    HyodoCocycleSplittingAt.{0, 0} S
      (max 0 ((Nat.log p S.F.natDegree : ℝ) + 1 - Real.logb p ‖S.de‖) + 3) := by
  have hU : ∀ ε r κ, isKummerData S ε r κ → hasAlmostSurjectiveTrace S κ := fun ε r κ hK =>
    almostTraceOfTraceLemma_thm AbsoluteGrothendieck.GaussFields.AlmostPurity₂.almostPurity_holds p CC S ε r κ hK
  exact cocycleSplittingOfOneCoord_holds p CC S _
    (cocycleSplittingOneCoordOfInputs_thm p CC S (Nat.log p S.F.natDegree) _ (le_max_left _ _)
      (kummerKernelCoboundaryAt_of S hU) (fun ε r κ hK => axLemmaTowerLimit_of_isKummerData S ε r κ hK)
      (cocycleSplittingOnSubgroupAt_mono (le_max_right _ _) (cocycleSplittingOnSubgroupAt_log_natDegree S)) (kummerCoeffUniqueAt_log_natDegree S) (axLemmaBaseField_holds S))

theorem HyB_S (S : gaussFieldSetting p CC) :
    HyodoKummerIndependenceAt S ((S.F.natDegree : ℝ) + 2 - Real.logb p ‖S.de‖) :=
  HyB_unif_of_inputs_thm p S.F.natDegree ‖S.de‖ CC S rfl rfl (AbsoluteGrothendieck.GaussFields.KummerTowerAverages.R6_thm S)
    (fun ε r κ hK => axLemmaTowerLimit_of_isKummerData S ε r κ hK)

theorem HyC_S (N : ℕ) (r0 : ℝ) (S : gaussFieldSetting p CC) (hN : S.F.natDegree = N)
    (hr : ‖S.de‖ = r0) : HyodoKummerCupIndependenceAt S (3 + 2 * (N : ℝ) - Real.logb p r0) := by
  obtain ⟨m0, hm0, H⟩ := cupSymmetryBound_thm p CC S
  intro ε r κ hK k β z hβ hz1 hzf hdz i l hil
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 < r0 := by rw [← hr]; exact norm_pos_iff.2 (de_ne_zero_of_charZero S)
  let γ : Fin S.g → Fin S.g → CC := fun i l => if i < l then β i l else 0
  have hγ : ∀ j l, γ j l ∈ S.FF ∧ ‖γ j l‖ ≤ 1 := by
    intro j l; simp only [γ]; split_ifs
    · exact hβ j l
    · exact ⟨S.FF.zero_mem, by simp⟩
  have hsum : ∀ σ τ : isometricAutFixing S.FF, ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ) =
      ∑ j, ∑ l, (if j < l then β j l * S.zp (κ j σ) * S.zp (κ l τ) else 0) := by
    intro σ τ
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [γ]; split_ifs <;> simp
  have h := H ε r κ hK k γ z hγ hz1 hzf (fun σ τ => by rw [hsum]; exact hdz σ τ) i l
  have hγil : γ i l - γ l i = β i l := by
    simp only [γ, if_pos hil, if_neg (lt_asymm hil), sub_zero]
  rw [hγil, norm_mul, norm_mul, hr, gaussFieldSetting_norm_prime_pow S] at h
  have hpn : (0 : ℝ) < (p : ℝ) ^ (-(((3 + 2 * m0 : ℕ)) : ℝ)) := Real.rpow_pos_of_pos hp0 _
  have hb : ‖β i l‖ ≤ (p : ℝ) ^ (-(k : ℝ)) / (r0 * (p : ℝ) ^ (-(((3 + 2 * m0 : ℕ)) : ℝ))) := by
    rw [le_div_iff₀ (mul_pos hr0 hpn)]; linarith [h]
  have hb2 : (p : ℝ) ^ (-(k : ℝ)) / (r0 * (p : ℝ) ^ (-(((3 + 2 * m0 : ℕ)) : ℝ))) =
      (p : ℝ) ^ (-(k : ℝ)) * (p : ℝ) ^ (((3 + 2 * m0 : ℕ)) : ℝ) / r0 := by
    rw [Real.rpow_neg hp0.le (((3 + 2 * m0 : ℕ)) : ℝ)]
    have : (0 : ℝ) < (p : ℝ) ^ (((3 + 2 * m0 : ℕ)) : ℝ) := Real.rpow_pos_of_pos hp0 _
    field_simp
  rw [hb2] at hb
  refine hb.trans ?_
  have hm0N : m0 ≤ N := by
      have := Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := m0)
      rw [← hN]; omega
  have e1 : (p : ℝ) ^ (3 + 2 * (N : ℝ) - Real.logb p r0 - k) =
      (p : ℝ) ^ (-(k : ℝ)) * (p : ℝ) ^ (((3 + 2 * N : ℕ)) : ℝ) / r0 := by
    rw [show 3 + 2 * (N : ℝ) - Real.logb p r0 - k =
        (((3 + 2 * N : ℕ)) : ℝ) + -(k : ℝ) - Real.logb p r0 by push_cast; ring,
      Real.rpow_sub hp0, Real.rpow_add hp0, Real.rpow_logb hp0 hp1.ne' hr0]
    ring
  rw [e1]
  apply div_le_div_of_nonneg_right _ hr0.le
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp0.le _)
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  exact_mod_cast (by omega : 3 + 2 * m0 ≤ 3 + 2 * N)

theorem higgsConstantsDependOnDegree_of_differentBound (hD : IntegralGeneratorDifferentBound) : HyConstantsDependOnDegree := by
  intro p _ N
  refine ⟨(Nat.log p N : ℝ) + 10 * N + 10, fun CC _ _ _ _ _ S hN => ?_⟩
  obtain ⟨x, F, hG, hdeg, hb⟩ := exists_genOver_le_norm_derivative_eval hD S
  let S' := settingOfGenerator S x F hG
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hN' : S'.F.natDegree = N := hdeg.trans hN
  have hb' : (p : ℝ) ^ (-(3 * ((N : ℝ) - 1))) ≤ ‖S'.de‖ := by
    have e : F.natDegree = N := hdeg.trans hN
    rw [e] at hb; exact hb
  have hpos : 0 < ‖S'.de‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hb'
  have hlog : -(3 * ((N : ℝ) - 1)) ≤ Real.logb p ‖S'.de‖ :=
    (Real.le_logb_iff_rpow_le hp1 hpos).2 hb'
  have hL : (0 : ℝ) ≤ (Nat.log p N : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have hA : HyodoCocycleSplittingAt.{0, 0} S'
        (max 0 ((Nat.log p S'.F.natDegree : ℝ) + 1 - Real.logb p ‖S'.de‖) + 3) := HyA_S S'
    rw [hN'] at hA
    have hm : max 0 ((Nat.log p N : ℝ) + 1 - Real.logb p ‖S'.de‖) ≤
        (Nat.log p N : ℝ) + 10 * N + 7 := max_le (by positivity) (by linarith)
    exact (HyA_mono (c' := (Nat.log p N : ℝ) + 10 * N + 10) (by linarith) hA : HyodoCocycleSplittingAt.{0, 0} S' _)
  · have hB : HyodoKummerIndependenceAt S' ((S'.F.natDegree : ℝ) + 2 - Real.logb p ‖S'.de‖) := HyB_S S'
    rw [hN'] at hB
    exact (HyB_mono (c' := (Nat.log p N : ℝ) + 10 * N + 10) (by linarith) hB : HyodoKummerIndependenceAt S' _)
  · have hC : HyodoKummerCupIndependenceAt S' (3 + 2 * (N : ℝ) - Real.logb p ‖S'.de‖) :=
      HyC_S N ‖S'.de‖ S' hN' rfl
    exact (HyC_mono (c' := (Nat.log p N : ℝ) + 10 * N + 10) (by linarith) hC : HyodoKummerCupIndependenceAt S' _)

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
