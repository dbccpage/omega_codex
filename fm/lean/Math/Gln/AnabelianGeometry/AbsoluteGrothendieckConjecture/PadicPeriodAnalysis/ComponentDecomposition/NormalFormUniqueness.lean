import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Lemmas

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem aedeca_coeff_expLin (S : W4Base p Cp G) (lam : Fin S.g → Cp) (I : Fin S.g →₀ ℕ) :
    coeff I (S.expLin lam) = ∏ i, lam i ^ I i / ((I i).factorial : Cp) := rfl

theorem aedeca_binom (x y : Cp) (n : ℕ) :
    (x + y) ^ n / (n.factorial : Cp) = ∑ q ∈ antidiagonal n,
      (x ^ q.1 / (q.1.factorial : Cp)) * (y ^ q.2 / (q.2.factorial : Cp)) := by
  rw [(Commute.all x y).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  have key : ((q.1 + q.2).factorial : Cp) =
      ((q.1 + q.2).choose q.1 : Cp) * (q.1.factorial * q.2.factorial) := by
    rw [Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial q.1 q.2).symm
  have h1 : (((q.1 + q.2).choose q.1 : ℕ) : Cp) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [key, nsmul_eq_mul, mul_div_mul_left _ _ h1, div_mul_div_comm]

theorem aedeca_expLin_add (S : W4Base p Cp G) (lam mu : Fin S.g → Cp) :
    S.expLin (lam + mu) = S.expLin lam * S.expLin mu := by
  classical
  ext K
  rw [coeff_mul, aedeca_coeff_expLin]
  simp_rw [Pi.add_apply, aedeca_binom, Finset.prod_univ_sum, aedeca_coeff_expLin]
  refine Finset.sum_nbij' (fun x => (Finsupp.equivFunOnFinite.symm fun i => (x i).1,
      Finsupp.equivFunOnFinite.symm fun i => (x i).2)) (fun q i => (q.1 i, q.2 i))
      ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hx i
  · intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← hq]
    rfl
  · intro x _
    funext i
    simp
  · intro q _
    ext i <;> simp
  · intro x _
    simp [Finset.prod_mul_distrib]

theorem aedeca_expLin_zero (S : W4Base p Cp G) : S.expLin 0 = 1 := by
  classical
  ext K
  rw [aedeca_coeff_expLin, coeff_one]
  split_ifs with hK
  · subst hK; simp
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h
      exact hK (Finsupp.ext fun i => by
        by_contra h'
        exact h ⟨i, h'⟩)
    exact Finset.prod_eq_zero (mem_univ i) (by simp [zero_pow hi])

theorem aedeca_lin_add (S : W4Base p Cp G) (a b : padicRationalSpace p S.h) :
    S.lin (a + b) = S.lin a + S.lin b := by
  funext i
  induction i using Fin.cases with
  | zero => simp [W4Base.lin, W4Base.be, map_add, add_mul, Finset.sum_add_distrib]
  | succ l => simp [W4Base.lin, map_add]

theorem aedeca_lin_zero (S : W4Base p Cp G) : S.lin 0 = 0 := by
  funext i
  induction i using Fin.cases with
  | zero => simp [W4Base.lin, W4Base.be]
  | succ l => simp [W4Base.lin]

theorem aedeca_lin_neg (S : W4Base p Cp G) (a : padicRationalSpace p S.h) : S.lin (-a) = -S.lin a := by
  have h := aedeca_lin_add S a (-a)
  rw [add_neg_cancel, aedeca_lin_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem aedeca_rad_pos (S : W4Base p Cp G) (i : Fin S.g) : 0 < S.rad i := by
  induction i using Fin.cases with
  | zero => simpa [W4Base.rad] using S.baseElementNeZero
  | succ l => simpa [W4Base.rad] using S.vr'_ne l

theorem componentDecomposition_lemma1 : 0 < expConvergenceRadius p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact Real.rpow_pos_of_pos this _

def aedeca_small (S : W4Base p Cp G) : AddSubgroup (padicRationalSpace p S.h) where
  carrier := {t | ∀ i, S.rad i * ‖S.lin t i‖ < expConvergenceRadius p}
  zero_mem' := by
    intro i
    simp [aedeca_lin_zero, componentDecomposition_lemma1]
  add_mem' := by
    intro a b ha hb i
    have h0 := (aedeca_rad_pos S i).le
    rw [aedeca_lin_add, Pi.add_apply]
    calc S.rad i * ‖S.lin a i + S.lin b i‖ ≤ S.rad i * max ‖S.lin a i‖ ‖S.lin b i‖ :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) h0
      _ = max (S.rad i * ‖S.lin a i‖) (S.rad i * ‖S.lin b i‖) := mul_max_of_nonneg _ _ h0
      _ < expConvergenceRadius p := max_lt (ha i) (hb i)
  neg_mem' := by
    intro a ha i
    simpa [aedeca_lin_neg] using ha i

theorem aedeca_mem_small (S : W4Base p Cp G) {t : padicRationalSpace p S.h} :
    t ∈ aedeca_small S ↔ ∀ i, S.rad i * ‖S.lin t i‖ < expConvergenceRadius p := Iff.rfl

theorem aedeca_closure_le (S : W4Base p Cp G) : AddSubgroup.closure S.T ≤ aedeca_small S := by
  rw [AddSubgroup.closure_le]
  intro t ht i
  have hb : BddAbove (Set.range fun j => S.rad j * ‖S.lin t j‖) := (Set.finite_range _).bddAbove
  exact lt_of_le_of_lt (le_ciSup hb i) ht

theorem aedeca_norm_coprime (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {m : ℕ} (hm : ¬ p ∣ m) :
    ‖(m : Cp)‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one Cp m) ?_
  by_contra h
  rw [not_le] at h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have hC : (a : Cp) * (p : Cp) + (b : Cp) * (m : Cp) = 1 := by
    have := congrArg (Int.cast : ℤ → Cp) hab
    push_cast at this
    exact this
  have h1 : ‖(a : Cp) * (p : Cp)‖ < 1 := by
    rw [norm_mul, hpC]
    calc ‖(a : Cp)‖ * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one Cp a
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hp1
  have h2 : ‖(b : Cp) * (m : Cp)‖ < 1 := by
    rw [norm_mul]
    calc ‖(b : Cp)‖ * ‖(m : Cp)‖ ≤ 1 * ‖(m : Cp)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one Cp b
      _ < 1 := by rw [one_mul]; exact h
  have := IsUltrametricDist.norm_add_le_max ((a : Cp) * (p : Cp)) ((b : Cp) * (m : Cp))
  rw [hC, norm_one] at this
  exact absurd this (not_le.2 (max_lt h1 h2))

theorem componentDecomposition_lemma2 (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    expConvergenceRadius p ^ n ≤ ‖(n.factorial : Cp)‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n.factorial p
  have hnd := Nat.not_dvd_ordCompl hp hne
  have hv : n.factorial.factorization p = padicValNat p n.factorial :=
    Nat.factorization_def _ hp
  have hnorm : ‖(n.factorial : Cp)‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℝ)) := by
    conv_lhs => rw [← hdec]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hpC, aedeca_norm_coprime hpC hnd,
      mul_one, hv, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  have hom : expConvergenceRadius p ^ n = (p : ℝ) ^ (-(n : ℝ) / ((p : ℝ) - 1)) := by
    rw [expConvergenceRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hnorm, hom]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hle : (p - 1) * padicValNat p n.factorial ≤ n := by
    rw [sub_one_mul_padicValNat_factorial]; exact Nat.sub_le _ _
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le]; simp
  have hle' : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤ n := by
    rw [← hcast]; exact_mod_cast hle
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hpos]
  linarith

theorem aedeca_radPow_add (S : W4Base p Cp G) (s t : Fin S.g →₀ ℕ) :
    (s + t).prod (S.rad · ^ ·) = s.prod (S.rad · ^ ·) * t.prod (S.rad · ^ ·) := by
  classical
  exact Finsupp.prod_add_index' (by simp) (fun i a b => pow_add _ _ _)

theorem aedeca_exp_term_le (S : W4Base p Cp G) {t : padicRationalSpace p S.h} (ht : t ∈ aedeca_small S)
    (J : Fin S.g →₀ ℕ) :
    ‖coeff J (S.expLin (S.lin t))‖ * J.prod (S.rad · ^ ·) ≤ 1 := by
  rw [aedeca_mem_small] at ht
  rw [aedeca_coeff_expLin, norm_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun i _ => mul_nonneg (norm_nonneg _)
    (pow_nonneg (aedeca_rad_pos S i).le _)) (fun i _ => ?_)
  have hf : (0 : ℝ) < ‖(((J i).factorial : ℕ) : Cp)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  rw [norm_div, norm_pow, div_mul_eq_mul_div, ← mul_pow, div_le_one hf]
  calc (‖S.lin t i‖ * S.rad i) ^ (J i) ≤ expConvergenceRadius p ^ (J i) :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (aedeca_rad_pos S i).le)
          (by rw [mul_comm]; exact (ht i).le) _
    _ ≤ _ := componentDecomposition_lemma2 S.norm_p _

open Classical in
def aedeca_psi (S : W4Base p Cp G) (b : padicRationalSpace p S.h) :
    AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+ S.PS where
  toFun x := x.coeff.sum fun a f =>
    if a - b ∈ AddSubgroup.closure S.T then f * S.expLin (S.lin (a - b)) else 0
  map_zero' := by simp
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun a => by simp) (fun a f₁ f₂ => ?_)
    split_ifs <;> simp [add_mul]

open Classical in
theorem aedeca_psi_single (S : W4Base p Cp G) (b a : padicRationalSpace p S.h) (f : S.PS) :
    aedeca_psi S b (AddMonoidAlgebra.single a f) =
      if a - b ∈ AddSubgroup.closure S.T then f * S.expLin (S.lin (a - b)) else 0 := by
  change (AddMonoidAlgebra.single a f).coeff.sum (fun a f =>
    if a - b ∈ AddSubgroup.closure S.T then f * S.expLin (S.lin (a - b)) else 0) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

theorem aedeca_psi_mul_rel (S : W4Base p Cp G) (b : padicRationalSpace p S.h)
    (c : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) {r : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hr : r ∈ S.rel) : aedeca_psi S b (c * r) = 0 := by
  obtain ⟨t, ht, rfl⟩ := hr
  have htc : t ∈ AddSubgroup.closure S.T := AddSubgroup.subset_closure ht
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | single a f =>
    rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, map_sub,
      aedeca_psi_single, aedeca_psi_single, add_zero, mul_one]
    have hiff : a + t - b ∈ AddSubgroup.closure S.T ↔ a - b ∈ AddSubgroup.closure S.T := by
      have : a + t - b = (a - b) + t := by abel
      rw [this]
      exact AddSubgroup.add_mem_cancel_right _ htc
    by_cases h : a - b ∈ AddSubgroup.closure S.T
    · rw [if_pos (hiff.2 h), if_pos h, sub_eq_zero, mul_assoc, ← aedeca_expLin_add,
        ← aedeca_lin_add]
      congr 3
      abel
    · rw [if_neg (mt hiff.1 h), if_neg h, sub_zero]

theorem aedeca_psi_ideal (S : W4Base p Cp G) (b : padicRationalSpace p S.h)
    {z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hz : z ∈ Ideal.span S.rel) :
    aedeca_psi S b z = 0 := by
  have key : ∀ c, aedeca_psi S b (c * z) = 0 := by
    induction hz using Submodule.span_induction with
    | mem r hr => exact fun c => aedeca_psi_mul_rel S b c hr
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using key 1

theorem aedeca_psi_sum (S : W4Base p Cp G) {s : Finset (padicRationalSpace p S.h)}
    {f : padicRationalSpace p S.h → S.PS}
    (hdist : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b)
    {b : padicRationalSpace p S.h} (hb : b ∈ s) :
    aedeca_psi S b (∑ c ∈ s, AddMonoidAlgebra.single c (f c)) = f b := by
  rw [map_sum, Finset.sum_eq_single b]
  · rw [aedeca_psi_single, if_pos (by simp), sub_self, aedeca_lin_zero, aedeca_expLin_zero,
      mul_one]
  · intro c hc hcb
    rw [aedeca_psi_single, if_neg (fun h => hcb (hdist c hc b hb h))]
  · intro h
    exact absurd hb h

theorem aedeca_psi_gauss_le (S : W4Base p Cp G) (b : padicRationalSpace p S.h)
    {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : ∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) :
    S.gauss (aedeca_psi S b y) ≤ S.repNorm y := by
  classical
  have hg0 : ∀ f, 0 ≤ S.gauss f :=
    fun f => MvPowerSeries.gaussNorm_nonneg _ _ f (fun a => norm_nonneg a)
  have hbdd : BddAbove (Set.range fun a => S.gauss (y.coeff a)) := by
    refine ⟨∑ a ∈ y.coeff.support, S.gauss (y.coeff a), ?_⟩
    rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ y.coeff.support
    · exact Finset.single_le_sum (fun c _ => hg0 _) ha
    · show S.gauss (y.coeff a) ≤ _
      rw [Finsupp.notMem_support_iff.1 ha, W4Base.gauss, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
      exact Finset.sum_nonneg fun c _ => hg0 _
  have hM0 : 0 ≤ S.repNorm y := Real.iSup_nonneg fun a => hg0 _
  have hterm : ∀ a I, ‖coeff I (y.coeff a)‖ * I.prod (S.rad · ^ ·) ≤ S.repNorm y := by
    intro a I
    have hG : MvPowerSeries.HasGaussNorm (fun x : Cp => ‖x‖) S.rad (y.coeff a) :=
      Filter.Tendsto.bddAbove_range_of_cofinite (Subring.mem_inf.1 (hy a)).1
    exact (MvPowerSeries.le_gaussNorm _ _ _ hG I).trans (le_ciSup hbdd a)
  rw [W4Base.gauss, MvPowerSeries.gaussNorm]
  refine Real.iSup_le (fun K => ?_) hM0
  have hKpos : 0 < K.prod (S.rad · ^ ·) :=
    Finset.prod_pos fun i _ => pow_pos (aedeca_rad_pos S i) _
  rw [← le_div_iff₀ hKpos]
  have hpsi : aedeca_psi S b y = ∑ a ∈ y.coeff.support,
      (if a - b ∈ AddSubgroup.closure S.T then y.coeff a * S.expLin (S.lin (a - b)) else 0) := rfl
  rw [hpsi, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM0 hKpos.le)
    fun a _ => ?_
  split_ifs with hab
  · rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM0 hKpos.le)
      fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [le_div_iff₀ hKpos, ← hq, aedeca_radPow_add, norm_mul]
    have hE := aedeca_exp_term_le S (aedeca_closure_le S hab) q.2
    calc ‖coeff q.1 (y.coeff a)‖ * ‖coeff q.2 (S.expLin (S.lin (a - b)))‖ *
          (q.1.prod (S.rad · ^ ·) * q.2.prod (S.rad · ^ ·))
        = (‖coeff q.1 (y.coeff a)‖ * q.1.prod (S.rad · ^ ·)) *
          (‖coeff q.2 (S.expLin (S.lin (a - b)))‖ * q.2.prod (S.rad · ^ ·)) := by ring
      _ ≤ S.repNorm y * 1 :=
          mul_le_mul (hterm a q.1) hE (mul_nonneg (norm_nonneg _)
            (Finset.prod_nonneg fun i _ => pow_nonneg (aedeca_rad_pos S i).le _)) hM0
      _ = S.repNorm y := mul_one _
  · rw [map_zero, norm_zero]
    exact div_nonneg hM0 hKpos.le

theorem aedeca_partA_thm (S : W4Base p Cp G) : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.classComponentsUnique S := by
  intro _ s f hdist hsum b hb
  have hx : (∑ c ∈ s, AddMonoidAlgebra.single c (f c)) ∈ Ideal.span S.rel := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    exact hsum
  have := aedeca_psi_ideal S b hx
  rwa [aedeca_psi_sum S hdist hb] at this

theorem aedeca_partA'_thm (S : W4Base p Cp G) : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.quotientNormEqMaxComponent S := by
  classical
  intro _ s f hdist hf b hb
  set x := ∑ c ∈ s, AddMonoidAlgebra.single c (f c) with hxdef
  have hxOP : ∀ a, x.coeff a ∈ S.PolydiscTateAlgebra ⊤ := by
    intro a
    rw [hxdef, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun c hc => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact hf c hc
    · exact Subring.zero_mem _
  have hmono : ∑ c ∈ s, S.mono c (f c) = Ideal.Quotient.mk (Ideal.span S.rel) x := by
    rw [hxdef, map_sum]
    rfl
  rw [hmono]
  unfold W4Base.qnorm
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk (Ideal.span S.rel) y =
        Ideal.Quotient.mk (Ideal.span S.rel) x} := ⟨⟨x, hxOP, rfl⟩⟩
  refine le_ciInf fun y => ?_
  obtain ⟨y, hyOP, hyx⟩ := y
  have hpsi : aedeca_psi S b y = f b := by
    rw [← aedeca_psi_sum S hdist hb (f := f)]
    have hmem : y - x ∈ Ideal.span S.rel := Ideal.Quotient.eq.1 hyx
    have h0 := aedeca_psi_ideal S b hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [← hpsi]
  exact aedeca_psi_gauss_le S b hyOP

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA
