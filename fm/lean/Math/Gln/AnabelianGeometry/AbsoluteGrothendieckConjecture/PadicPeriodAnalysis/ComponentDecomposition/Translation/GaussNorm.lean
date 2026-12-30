import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.GaussIsometry

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem powDivFactorial_sum_multinomial {α : Type} [DecidableEq α] (u : Finset α) (x : α → Cp) (n : ℕ) :
    powDivFactorial (∑ j ∈ u, x j) n = ∑ I ∈ piAntidiag u n, ∏ j ∈ u, powDivFactorial (x j) (I j) := by
  unfold powDivFactorial
  rw [sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun I hI => ?_
  rw [mem_piAntidiag] at hI
  have hspec := Nat.multinomial_spec u I
  rw [hI.1] at hspec
  rw [prod_div_distrib, ← hspec]
  push_cast
  have hP : (∏ j ∈ u, ((I j).factorial : Cp)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hm : ((Nat.multinomial u I : ℕ) : Cp) ≠ 0 := Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
  field_simp

def tailExponentFinsupp {d : ℕ} (I : Fin (d + 1) → ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => I i.succ

theorem tailExponentFinsupp_inj {d k : ℕ} {I I' : Fin (d + 1) → ℕ} (hI : I ∈ piAntidiag univ k)
    (hI' : I' ∈ piAntidiag univ k) (h : tailExponentFinsupp I = tailExponentFinsupp I') : I = I' := by
  rw [mem_piAntidiag] at hI hI'
  have hs : ∀ i : Fin d, I i.succ = I' i.succ := fun i => by
    have := congrArg (fun L : Fin d →₀ ℕ => L i) h
    simpa [tailExponentFinsupp] using this
  have h0 : I 0 = I' 0 := by
    have e1 := hI.1
    have e2 := hI'.1
    rw [Fin.sum_univ_succ] at e1 e2
    rw [sum_congr rfl fun i _ => hs i] at e1
    omega
  funext j
  induction j using Fin.cases with
  | zero => exact h0
  | succ i => exact hs i

theorem monomial_term_norm_le_homogeneous_sum (S : W4Base p Cp G) {C1 : Subfield Cp} (_hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) (k : ℕ)
    (w : (Fin (S.d + 1) → ℕ) → Cp) (hw : ∀ I, w I ∈ C1) {I : Fin (S.d + 1) → ℕ}
    (hI : I ∈ piAntidiag univ k) :
    ‖w I‖ * ∏ j, ‖S.ta j‖ ^ I j ≤ ‖∑ I' ∈ piAntidiag univ k, w I' * ∏ j, S.ta j ^ I' j‖ := by
  classical
  set P : MvPolynomial (Fin S.d) Cp :=
    ∑ I' ∈ piAntidiag univ k, MvPolynomial.monomial (tailExponentFinsupp I') (w I') with hPdef
  have hcoeff : ∀ L, P.coeff L =
      ∑ I' ∈ piAntidiag univ k, if tailExponentFinsupp I' = L then w I' else 0 := by
    intro L
    rw [hPdef, CompatibilityTheory.MvPolynomial.coeff_sum]
    exact sum_congr rfl fun I' _ => CompatibilityTheory.MvPolynomial.coeff_monomial _ _ _
  have hC : ∀ L, P.coeff L ∈ C1 := by
    intro L
    rw [hcoeff]
    exact sum_mem fun I' _ => by split_ifs; exacts [hw I', zero_mem _]
  have hcI : P.coeff (tailExponentFinsupp I) = w I := by
    rw [hcoeff, sum_eq_single I]
    · simp
    · intro I' hI' hne
      rw [if_neg]
      intro h
      exact hne (tailExponentFinsupp_inj hI' hI h)
    · intro h; exact absurd hI h
  have heval : MvPolynomial.eval (fun i => S.ta i.succ) P =
      ∑ I' ∈ piAntidiag univ k, w I' * ∏ j, S.ta j ^ I' j := by
    rw [hPdef, map_sum]
    refine sum_congr rfl fun I' _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_succ, S.auxiliary_zero_case, one_pow, one_mul]
    simp [tailExponentFinsupp]
  have hbdd : BddAbove (Set.range fun L : Fin S.d →₀ ℕ =>
      ‖P.coeff L‖ * ∏ i, ‖S.ta i.succ‖ ^ (L i)) := by
    refine ⟨∑ L ∈ P.support, ‖P.coeff L‖ * ∏ i, ‖S.ta i.succ‖ ^ (L i), ?_⟩
    rintro _ ⟨L, rfl⟩
    have hnn : ∀ L', 0 ≤ ‖P.coeff L'‖ * ∏ i, ‖S.ta i.succ‖ ^ (L' i) :=
      fun L' => mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
    by_cases hL : L ∈ P.support
    · exact single_le_sum (fun L' _ => hnn L') hL
    · dsimp only
      rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hL, norm_zero, zero_mul]
      exact sum_nonneg fun L' _ => hnn L'
  have hm := hmono P hC
  rw [heval] at hm
  rw [hm]
  refine le_trans (le_of_eq ?_) (le_ciSup hbdd (tailExponentFinsupp I))
  rw [hcI, Fin.prod_univ_succ, S.auxiliary_zero_case, norm_one, one_pow, one_mul]
  simp [tailExponentFinsupp]

def lieCoordRadii (S : W4Base p Cp G) : Fin (S.d + 1) ⊕ Fin S.e → ℝ :=
  Sum.elim (fun j => ‖S.vr‖ * ‖S.ta j‖) (fun l => ‖S.vr' l‖)

def linearFormLieCoords (S : W4Base p Cp G) (t : padicRationalSpace p S.h) : Fin (S.d + 1) ⊕ Fin S.e → Cp :=
  Sum.elim (fun j => S.c j t) (fun l => S.up l t)

theorem ta_ne_zero (S : W4Base p Cp G) (j : Fin (S.d + 1)) : S.ta j ≠ 0 := by
  classical
  intro h0
  have h := S.tau_linearIndependent (Pi.single j 1) (fun j' => by
    by_cases hj : j' = j
    · subst hj; simp [one_mem]
    · simp [Pi.single_eq_of_ne hj, zero_mem]) (by simp [Pi.single_apply, h0])
  have := congrFun h j
  simp at this

theorem lieCoordRadii_pos (S : W4Base p Cp G) (x : Fin (S.d + 1) ⊕ Fin S.e) :
    0 < lieCoordRadii S x := by
  cases x with
  | inl j => exact mul_pos (norm_pos_iff.2 S.baseElementNeZero) (norm_pos_iff.2 (ta_ne_zero S j))
  | inr l => exact norm_pos_iff.2 (S.vr'_ne l)

theorem powDivFactorial_mem (F : Subfield Cp) {x : Cp} (hx : x ∈ F) (m : ℕ) : powDivFactorial x m ∈ F :=
  div_mem (pow_mem hx _) (natCast_mem F _)

theorem powDivFactorial_mul (x y : Cp) (m : ℕ) : powDivFactorial (x * y) m = powDivFactorial x m * y ^ m := by
  unfold powDivFactorial; rw [mul_pow]; ring

theorem powDivFactorial_zero (x : Cp) : powDivFactorial x 0 = 1 := by simp [powDivFactorial]

theorem powDivFactorial_one (x : Cp) : powDivFactorial x 1 = x := by simp [powDivFactorial]

theorem powDivFactorial_sum_mul_eq_sum_piAntidiag {n : ℕ} (c ta : Fin n → Cp) (k : ℕ) :
    powDivFactorial (∑ j, c j * ta j) k =
      ∑ I ∈ piAntidiag univ k, (∏ j, powDivFactorial (c j) (I j)) * ∏ j, ta j ^ I j := by
  rw [powDivFactorial_sum_multinomial]
  refine sum_congr rfl fun I _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => powDivFactorial_mul _ _ _

theorem prod_apply_pi_single_one {n : ℕ} {R : Type} [CommMonoid R] (f : Fin n → ℕ → R)
    (h0 : ∀ j, f j 0 = 1) (j : Fin n) :
    ∏ j', f j' ((Pi.single j 1 : Fin n → ℕ) j') = f j 1 := by
  classical
  rw [Fintype.prod_eq_single j (fun j' hj' => by rw [Pi.single_eq_of_ne hj', h0])]
  simp

theorem norm_lieCoord_mul_le_of_isMonomialOver (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) (t : padicRationalSpace p S.h)
    (j : Fin (S.d + 1)) : ‖S.c j t‖ * ‖S.ta j‖ ≤ ‖S.be t‖ := by
  classical
  have hI : (Pi.single j 1 : Fin (S.d + 1) → ℕ) ∈ piAntidiag univ 1 := by
    rw [mem_piAntidiag]; simp
  have h := monomial_term_norm_le_homogeneous_sum S hC1 hmono 1 (fun I => ∏ j', powDivFactorial (S.c j' t) (I j'))
    (fun I => prod_mem fun j' _ => powDivFactorial_mem C1 (hC1 (S.c_mem j' t)) _) hI
  have hbe : S.be t = ∑ I ∈ piAntidiag univ 1,
      (∏ j', powDivFactorial (S.c j' t) (I j')) * ∏ j', S.ta j' ^ I j' := by
    rw [← powDivFactorial_sum_mul_eq_sum_piAntidiag, powDivFactorial_one]; rfl
  rw [← hbe, prod_apply_pi_single_one (fun j' m => powDivFactorial (S.c j' t) m) (fun _ => powDivFactorial_zero _),
    prod_apply_pi_single_one (fun j' m => ‖S.ta j'‖ ^ m) (fun _ => pow_zero _), powDivFactorial_one,
    pow_one] at h
  exact h

theorem linearFormLieCoords_small (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) {t : padicRationalSpace p S.h}
    (ht : t ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_small S) (x : Fin (S.d + 1) ⊕ Fin S.e) :
    ‖linearFormLieCoords S t x‖ * lieCoordRadii S x < expConvergenceRadius p := by
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_mem_small] at ht
  cases x with
  | inl j =>
    have h0 := ht 0
    simp only [W4Base.rad, W4Base.lin, Fin.cons_zero] at h0
    simp only [linearFormLieCoords, lieCoordRadii, Sum.elim_inl]
    calc ‖S.c j t‖ * (‖S.vr‖ * ‖S.ta j‖) = ‖S.vr‖ * (‖S.c j t‖ * ‖S.ta j‖) := by ring
      _ ≤ ‖S.vr‖ * ‖S.be t‖ :=
          mul_le_mul_of_nonneg_left (norm_lieCoord_mul_le_of_isMonomialOver S hC1 hmono t j) (norm_nonneg _)
      _ < expConvergenceRadius p := h0
  | inr l =>
    have h0 := ht l.succ
    simp only [W4Base.rad, W4Base.lin, Fin.cons_succ] at h0
    simp only [linearFormLieCoords, lieCoordRadii, Sum.elim_inr]
    rw [mul_comm]; exact h0

theorem coeff_expLin_eq_powDivFactorial (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (K : Fin S.g →₀ ℕ) :
    MvPowerSeries.coeff K (S.expLin (S.lin t)) =
      powDivFactorial (S.be t) (K 0) * ∏ l, powDivFactorial (S.up l t) (K l.succ) := by
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin, Fin.prod_univ_succ]
  rfl

theorem coeff_expSum_eq_sum_piAntidiag {ι : Type} (S : W4Base p Cp G) (s : Finset ι) (a : ι → Cp)
    (t : ι → padicRationalSpace p S.h) (K : Fin S.g →₀ ℕ) :
    MvPowerSeries.coeff K (∑ i ∈ s, MvPowerSeries.C (a i) * S.expLin (S.lin (t i))) =
      ∑ I ∈ piAntidiag univ (K 0), expSumCoeff s a (fun i => linearFormLieCoords S (t i))
        (Sum.elim I (fun l => K l.succ)) * ∏ j, S.ta j ^ I j := by
  rw [map_sum]
  simp_rw [MvPowerSeries.coeff_C_mul, coeff_expLin_eq_powDivFactorial]
  unfold expSumCoeff
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [W4Base.be, powDivFactorial_sum_mul_eq_sum_piAntidiag, sum_mul, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [linearFormLieCoords, Sum.elim_inl, Sum.elim_inr]
  ring

theorem prod_radius_pow_eq_norm_pow_mul_prod (S : W4Base p Cp G) (K : Fin S.g →₀ ℕ) :
    K.prod (S.rad · ^ ·) = ‖S.vr‖ ^ K 0 * ∏ l, ‖S.vr' l‖ ^ K l.succ := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_succ]
  rfl

theorem radK_pos (S : W4Base p Cp G) (K : Fin S.g →₀ ℕ) : 0 < K.prod (S.rad · ^ ·) := by
  rw [prod_radius_pow_eq_norm_pow_mul_prod]
  exact mul_pos (pow_pos (norm_pos_iff.2 S.baseElementNeZero) _)
    (prod_pos fun l _ => pow_pos (norm_pos_iff.2 (S.vr'_ne l)) _)

theorem prod_lieCoordRadii_pow_sum_elim (S : W4Base p Cp G) (I : Fin (S.d + 1) → ℕ) (J : Fin S.e → ℕ) :
    ∏ x, lieCoordRadii S x ^ (Sum.elim I J x) =
      (‖S.vr‖ ^ (∑ j, I j) * ∏ l, ‖S.vr' l‖ ^ J l) * ∏ j, ‖S.ta j‖ ^ I j := by
  rw [Fintype.prod_sum_type]
  simp only [lieCoordRadii, Sum.elim_inl, Sum.elim_inr, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum]
  ring

theorem norm_coeff_expSum_mul_le_expSumGaussNorm {ι : Type} (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) {s : Finset ι}
    (a : ι → Cp) {t : ι → padicRationalSpace p S.h}
    (hsm : ∀ i ∈ s, t i ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_small S) (K : Fin S.g →₀ ℕ) :
    ‖MvPowerSeries.coeff K (∑ i ∈ s, MvPowerSeries.C (a i) * S.expLin (S.lin (t i)))‖ *
        K.prod (S.rad · ^ ·) ≤
      expSumGaussNorm (lieCoordRadii S) s a (fun i => linearFormLieCoords S (t i)) := by
  have hbdd := expSumGaussNorm_bdd S.norm_p (lieCoordRadii_pos S) (a := a)
    (lam := fun i => linearFormLieCoords S (t i)) (s := s)
    (fun i hi x => linearFormLieCoords_small S hC1 hmono (hsm i hi) x)
  have hg0 := expSumGaussNorm_nonneg (lieCoordRadii_pos S) s a (fun i => linearFormLieCoords S (t i))
  have hK := radK_pos S K
  rw [coeff_expSum_eq_sum_piAntidiag, ← le_div_iff₀ hK]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hg0 hK.le)
    fun I hI => ?_
  rw [le_div_iff₀ hK, norm_mul, norm_prod]
  simp_rw [norm_pow]
  have h := le_ciSup hbdd (Sum.elim I (fun l => K l.succ))
  have hsum := (mem_piAntidiag.1 hI).1
  change _ ≤ expSumGaussNorm (lieCoordRadii S) s a (fun i => linearFormLieCoords S (t i)) at h
  rw [prod_lieCoordRadii_pow_sum_elim, hsum] at h
  rw [prod_radius_pow_eq_norm_pow_mul_prod]
  calc _ = ‖expSumCoeff s a (fun i => linearFormLieCoords S (t i)) (Sum.elim I fun l => K l.succ)‖ *
        ((‖S.vr‖ ^ K 0 * ∏ l, ‖S.vr' l‖ ^ K l.succ) * ∏ j, ‖S.ta j‖ ^ I j) := by ring
    _ ≤ _ := h

theorem gauss_expSum_eq_expSumGaussNorm {ι : Type} (S : W4Base p Cp G) {C1 : Subfield Cp} (hC1 : S.C ≤ C1)
    (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1) {s : Finset ι}
    {a : ι → Cp} (ha : ∀ i ∈ s, a i ∈ C1) {t : ι → padicRationalSpace p S.h}
    (hsm : ∀ i ∈ s, t i ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_small S) :
    S.gauss (∑ i ∈ s, MvPowerSeries.C (a i) * S.expLin (S.lin (t i))) =
      expSumGaussNorm (lieCoordRadii S) s a (fun i => linearFormLieCoords S (t i)) := by
  classical
  set F := ∑ i ∈ s, MvPowerSeries.C (a i) * S.expLin (S.lin (t i)) with hF
  have hg0 := expSumGaussNorm_nonneg (lieCoordRadii_pos S) s a (fun i => linearFormLieCoords S (t i))
  have hbd : MvPowerSeries.HasGaussNorm (fun x : Cp => ‖x‖) S.rad F := by
    refine ⟨expSumGaussNorm (lieCoordRadii S) s a (fun i => linearFormLieCoords S (t i)), ?_⟩
    rintro _ ⟨K, rfl⟩
    exact norm_coeff_expSum_mul_le_expSumGaussNorm S hC1 hmono a hsm K
  apply le_antisymm
  · unfold W4Base.gauss MvPowerSeries.gaussNorm
    exact Real.iSup_le (fun K => norm_coeff_expSum_mul_le_expSumGaussNorm S hC1 hmono a hsm K) hg0
  · refine Real.iSup_le (fun M => ?_)
      (MvPowerSeries.gaussNorm_nonneg _ _ _ (fun x => norm_nonneg x))
    set I : Fin (S.d + 1) → ℕ := fun j => M (Sum.inl j) with hIdef
    set J : Fin S.e → ℕ := fun l => M (Sum.inr l) with hJdef
    set k := ∑ j, I j with hk
    set K : Fin S.g →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons k J : Fin (S.e + 1) → ℕ)
      with hKdef
    have hK0 : K 0 = k := by simp [hKdef]
    have hKs : (fun l => K l.succ) = J := by funext l; simp [hKdef]
    have hM : M = Sum.elim I J := by funext x; cases x <;> rfl
    have hI : I ∈ piAntidiag univ k := by rw [mem_piAntidiag]; simp [hk]
    have hw : ∀ I', expSumCoeff s a (fun i => linearFormLieCoords S (t i)) (Sum.elim I' J) ∈ C1 := by
      intro I'
      refine sum_mem fun i hi => mul_mem (ha i hi) (prod_mem fun x _ => ?_)
      refine powDivFactorial_mem C1 ?_ _
      cases x with
      | inl j => exact hC1 (S.c_mem j (t i))
      | inr l => exact hC1 (S.up_mem l (t i))
    have hmle := monomial_term_norm_le_homogeneous_sum S hC1 hmono k
      (fun I' => expSumCoeff s a (fun i => linearFormLieCoords S (t i)) (Sum.elim I' J)) hw hI
    have hcoef := coeff_expSum_eq_sum_piAntidiag S s a t K
    rw [hK0, hKs] at hcoef
    rw [← hcoef] at hmle
    have hle := MvPowerSeries.le_gaussNorm _ _ _ hbd K
    rw [hM, prod_lieCoordRadii_pow_sum_elim]
    calc ‖expSumCoeff s a (fun i => linearFormLieCoords S (t i)) (Sum.elim I J)‖ *
          ((‖S.vr‖ ^ k * ∏ l, ‖S.vr' l‖ ^ J l) * ∏ j, ‖S.ta j‖ ^ I j)
        = (‖expSumCoeff s a (fun i => linearFormLieCoords S (t i)) (Sum.elim I J)‖ *
            ∏ j, ‖S.ta j‖ ^ I j) * K.prod (S.rad · ^ ·) := by
          rw [prod_radius_pow_eq_norm_pow_mul_prod, hK0, ← hKs]; ring
      _ ≤ ‖MvPowerSeries.coeff K F‖ * K.prod (S.rad · ^ ·) :=
          mul_le_mul_of_nonneg_right hmle (radK_pos S K).le
      _ ≤ S.gauss F := hle

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation
