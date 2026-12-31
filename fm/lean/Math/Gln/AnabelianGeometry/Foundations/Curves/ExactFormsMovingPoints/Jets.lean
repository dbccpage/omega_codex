import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.JetStatement
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.DistinctValues
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.FrobeniusPowerExpansion
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem eval_mem_place_of_coeff_mem (w : HPlace k F) {π : F} (hπ : w.1.valuation π < 1) (P : F[X])
    (hP : ∀ n, P.coeff n ∈ w.1) : P.eval π ∈ w.1 := by
  rw [← w.1.valuation_le_one_iff]
  refine valuation_eval_le_of_terms_le w π P 1 fun n => ?_
  rw [← one_mul (1 : w.1.ValueGroup)]
  exact mul_le_mul' ((w.1.valuation_le_one_iff _).2 (hP n)) (pow_le_one₀ zero_le hπ.le)

theorem valuation_eval_lt_one_of_coeff_zero (w : HPlace k F) {π : F} (hπ : w.1.valuation π < 1) (P : F[X])
    (hP : ∀ n, P.coeff n ∈ w.1) (h0 : w.1.valuation (P.coeff 0) < 1) :
    w.1.valuation (P.eval π) < 1 := by
  refine lt_of_le_of_lt (valuation_eval_le_of_terms_le w π P (max (w.1.valuation (P.coeff 0)) (w.1.valuation π))
    fun n => ?_) (max_lt h0 hπ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc w.1.valuation (P.coeff n) * w.1.valuation π ^ n ≤ 1 * w.1.valuation π ^ n :=
          mul_le_mul_left ((w.1.valuation_le_one_iff _).2 (hP n)) _
      _ ≤ w.1.valuation π := by rw [one_mul]; exact pow_le_of_le_one zero_le hπ.le (by omega)
      _ ≤ _ := le_max_right _ _

theorem exists_hasseDerivative_jets (p : ℕ) : ExistsHasseDerivativeJets k F p := by
  intro hk hc hp hF t _ r
  have := hk
  have := hc
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar F p := ExpChar.prime hp
  classical
  have hq0 : 0 < p ^ r := Nat.pow_pos hp.pos
  have hrq : r ≤ p ^ r := (Nat.lt_pow_self hp.one_lt).le
  have hφ : ∀ x : F, iterateFrobenius F p r x = x ^ p ^ r := fun x => iterateFrobenius_def p r x
  have hφi : Function.Injective (iterateFrobenius F p r) := (iterateFrobenius F p r).injective
  have hFr := frobeniusUniformizerPowersSpanImplication_holds.{0} p (frobeniusRankLeImplication_holds.{0} p (finiteOverTranscendentalUnconditional_holds.{0} p))
    (frobeniusNonPowerPowersIndepUnconditional_holds.{0} p) (uniformizerNotQthPowerUnconditional_holds.{0} p)
  have hL : FrobeniusUniformizerPowersSpanOn p k F := hFr k F hp hF
  have hE : ∀ (w : HPlace k F) (π : F), IsUnif w π → ∀ h : F, ∃ R : F[X],
      R.natDegree < p ^ r ∧ h = (R.map (iterateFrobenius F p r)).eval π :=
    fun w π hπ => exists_eq_eval_map_iterateFrobenius p hp.pos π (hL w π hπ) r
  have hroot : ∀ c : k, ∃ z : k, z ^ p ^ r = c := fun c => IsAlgClosed.exists_pow_nat_eq c hq0
  have halg : ∀ z : k, iterateFrobenius F p r (algebraMap k F z) = algebraMap k F (z ^ p ^ r) :=
    fun z => by rw [hφ, map_pow]
  by_cases hex : ∃ (w0 : HPlace k F) (c0 : k), IsUnif w0 (t - algebraMap k F c0)
  swap
  · exact ⟨0, fun w c hw => absurd ⟨w, c, hw⟩ hex⟩
  obtain ⟨w0, c0, hw0⟩ := hex
  let Adm : F[X] → Prop := fun P => P.natDegree < p ^ r ∧ ∃ Q : F[X], P = Q.map (iterateFrobenius F p r)
  have hAtay : ∀ (P : F[X]) (c : k), Adm P → Adm (taylor (algebraMap k F c) P) := by
    rintro P c ⟨hd, Q, rfl⟩
    obtain ⟨z, rfl⟩ := hroot c
    refine ⟨by rw [natDegree_taylor]; exact hd, taylor (algebraMap k F z) Q, ?_⟩
    rw [map_taylor, halg]
  have hAadd : ∀ P₁ P₂ : F[X], Adm P₁ → Adm P₂ → Adm (P₁ + P₂) := by
    rintro P₁ P₂ ⟨h₁, Q₁, rfl⟩ ⟨h₂, Q₂, rfl⟩
    exact ⟨lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h₁ h₂), Q₁ + Q₂, (Polynomial.map_add _).symm⟩
  have hAsub : ∀ P₁ P₂ : F[X], Adm P₁ → Adm P₂ → Adm (P₁ - P₂) := by
    rintro P₁ P₂ ⟨h₁, Q₁, rfl⟩ ⟨h₂, Q₂, rfl⟩
    exact ⟨lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt h₁ h₂), Q₁ - Q₂, (Polynomial.map_sub _).symm⟩
  have hAsmul : ∀ (P : F[X]) (c : k), Adm P → Adm (C (algebraMap k F c) * P) := by
    rintro P c ⟨hd, Q, rfl⟩
    obtain ⟨z, rfl⟩ := hroot c
    refine ⟨lt_of_le_of_lt (natDegree_C_mul_le _ _) hd, C (algebraMap k F z) * Q, ?_⟩
    rw [Polynomial.map_mul, map_C, halg]
  have hA0 : ∀ P : F[X], Adm P → P.eval t = 0 → P = 0 := by
    intro P hP h0
    obtain ⟨hd, Q, hQ⟩ := hAtay P c0 hP
    have hQd : Q.natDegree < p ^ r := by
      rw [← natDegree_map_eq_of_injective hφi, ← hQ, natDegree_taylor]; exact hP.1
    have he : (Q.map (iterateFrobenius F p r)).eval (t - algebraMap k F c0) = 0 := by
      rw [← hQ, taylor_eval, sub_add_cancel, h0]
    have := eq_zero_of_eval_map_uniformizer_eq_zero w0 hw0 (iterateFrobenius F p r) hφ Q hQd he
    rw [this, Polynomial.map_zero, taylor_eq_zero] at hQ
    exact hQ
  have huniq : ∀ P₁ P₂ : F[X], Adm P₁ → Adm P₂ → P₁.eval t = P₂.eval t → P₁ = P₂ := by
    intro P₁ P₂ h₁ h₂ he
    exact sub_eq_zero.1 (hA0 _ (hAsub _ _ h₁ h₂) (by rw [eval_sub, he, sub_self]))
  have hshift : ∀ (R : F[X]) (c : k), R.natDegree < p ^ r →
      Adm (taylor (algebraMap k F (-c)) (R.map (iterateFrobenius F p r))) ∧
      (taylor (algebraMap k F (-c)) (R.map (iterateFrobenius F p r))).eval t =
        (R.map (iterateFrobenius F p r)).eval (t - algebraMap k F c) := by
    intro R c hR
    refine ⟨hAtay _ _ ⟨lt_of_le_of_lt natDegree_map_le hR, R, rfl⟩, ?_⟩
    rw [taylor_eval, map_neg, sub_eq_add_neg]
  have hex_t : ∀ h : F, ∃ P : F[X], Adm P ∧ P.eval t = h := by
    intro h
    obtain ⟨R, hR, hRe⟩ := hE w0 _ hw0 h
    exact ⟨_, (hshift R c0 hR).1, by rw [(hshift R c0 hR).2, ← hRe]⟩
  choose Pof hPadm hPev using hex_t
  have hPadd : ∀ a b : F, Pof (a + b) = Pof a + Pof b := fun a b =>
    huniq _ _ (hPadm _) (hAadd _ _ (hPadm a) (hPadm b)) (by rw [eval_add, hPev, hPev, hPev])
  have hPsmul : ∀ (c : k) (a : F), Pof (c • a) = C (algebraMap k F c) * Pof a := fun c a =>
    huniq _ _ (hPadm _) (hAsmul _ c (hPadm a))
      (by rw [eval_mul, eval_C, hPev, hPev, Algebra.smul_def])
  let J : Fin r → (F →ₗ[k] F) := fun i =>
    { toFun := fun h => (taylor t (Pof h)).coeff i
      map_add' := fun a b => by
        rw [hPadd a b, map_add, coeff_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [hPsmul c a, taylor_mul, taylor_C, coeff_C_mul, Algebra.smul_def] }
  refine ⟨J, ?_⟩
  intro w c hw g hg
  obtain ⟨R, hRd, hRe⟩ := hE w _ hw g
  have hRm : ∀ n, R.coeff n ∈ w.1 :=
    coeff_mem_place_of_eval_map_mem w hw (iterateFrobenius F p r) hφ R hRd (hRe ▸ hg)
  have hPg : Pof g = taylor (algebraMap k F (-c)) (R.map (iterateFrobenius F p r)) :=
    huniq _ _ (hPadm g) (hshift R c hRd).1 (by rw [hPev, (hshift R c hRd).2, ← hRe])
  have hJ : ∀ i : Fin r, J i g =
      (hasseDeriv i (R.map (iterateFrobenius F p r))).eval (t - algebraMap k F c) := by
    intro i
    show (taylor t (Pof g)).coeff i = _
    rw [hPg, taylor_taylor, taylor_coeff, map_neg, ← sub_eq_add_neg]
  have hPc : ∀ n, (R.map (iterateFrobenius F p r)).coeff n = R.coeff n ^ p ^ r := fun n => by
    rw [coeff_map, hφ]
  have hPm : ∀ n, (R.map (iterateFrobenius F p r)).coeff n ∈ w.1 := fun n => by
    rw [hPc]; exact w.1.pow_mem (hRm n) _
  have hDm : ∀ (i n : ℕ), (hasseDeriv i (R.map (iterateFrobenius F p r))).coeff n ∈ w.1 :=
    fun i n => by
      rw [hasseDeriv_coeff]; exact w.1.mul_mem _ _ (natCast_mem w.1 _) (hPm _)
  choose e he using fun n => PadicSections.V.CPDeg1_value hF w (hRm n)
  have hpi := hw.1
  have hres : ∀ n, w.1.valuation ((R.map (iterateFrobenius F p r)).coeff n -
      algebraMap k F (e n ^ p ^ r)) ≤ w.1.valuation (t - algebraMap k F c) ^ p ^ r := by
    intro n
    rw [hPc, map_pow, ← sub_pow_expChar_pow, map_pow]
    exact pow_le_pow_left₀ zero_le (hw.2 _ (he n)) _
  refine ⟨fun i => hJ i ▸ eval_mem_place_of_coeff_mem w hpi _ (hDm i), fun i => e i ^ p ^ r, ?_, ?_⟩
  · intro i
    rw [hJ i, ← eval_C (a := algebraMap k F (e i ^ p ^ r)) (x := t - algebraMap k F c), ← eval_sub]
    refine valuation_eval_lt_one_of_coeff_zero w hpi _ (fun n => ?_) ?_
    · rw [coeff_sub, coeff_C]
      split_ifs
      · exact sub_mem (hDm _ _) (w.2.1 _)
      · rw [sub_zero]; exact hDm _ _
    · rw [coeff_sub, coeff_C_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
        one_mul]
      exact lt_of_le_of_lt (hres i) (pow_lt_one₀ zero_le hpi (by omega))
  · have hsum : ∑ i : Fin r, algebraMap k F (e i ^ p ^ r) * (t - algebraMap k F c) ^ (i : ℕ) =
        (∑ i ∈ Finset.range r, C (algebraMap k F (e i ^ p ^ r)) * X ^ i).eval
          (t - algebraMap k F c) := by
      rw [eval_finsetSum, Fin.sum_univ_eq_sum_range
        (fun i => algebraMap k F (e i ^ p ^ r) * (t - algebraMap k F c) ^ i)]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [hsum, hRe, ← eval_sub]
    refine valuation_eval_le_of_terms_le w _ _ _ fun n => ?_
    rw [coeff_sub, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range r) n]
    split_ifs with hn
    · have hn' := Finset.mem_range.1 hn
      calc _ ≤ w.1.valuation (t - algebraMap k F c) ^ p ^ r * 1 :=
            mul_le_mul' (hres n) (pow_le_one₀ zero_le hpi.le)
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_of_le_one zero_le hpi.le hrq
    · have hn' : r ≤ n := by simpa using hn
      rw [sub_zero]
      calc _ ≤ 1 * w.1.valuation (t - algebraMap k F c) ^ n :=
            mul_le_mul_left ((w.1.valuation_le_one_iff _).2 (hPm n)) _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_of_le_one zero_le hpi.le hn'

end G
end PadicSections

end
