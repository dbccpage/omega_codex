import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.TaylorExpansion.RingHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.RestrictedConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Norm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.NormalForm

namespace AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion MvPowerSeries Filter Topology

noncomputable section

section General

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def charEvalAtZero (χ : AddChar (padicRationalSpace p S.h) Cp) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* Cp :=
  (constantCoeff (σ := Fin S.g) (R := Cp)).comp (groupRingTaylorHom S χ)

theorem charEvalAtZero_single (χ : AddChar (padicRationalSpace p S.h) Cp) (a : padicRationalSpace p S.h) (f : S.PS) :
    charEvalAtZero S χ (AddMonoidAlgebra.single a f) = χ a * constantCoeff f := by
  rw [charEvalAtZero, RingHom.comp_apply, groupRingTaylorHom_single, map_mul, map_mul, constantCoeff_C,
    AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_expLin, mul_one]

theorem charEvalAtZero_le (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ1 : ∀ a, ‖χ a‖ ≤ 1)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (hy : ∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) :
    ‖charEvalAtZero S χ y‖ ≤ S.repNorm y := by
  have hC : 0 ≤ S.repNorm y :=
    (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.gauss_nn' S (y.coeff 0)).trans (le_ciSup (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.repNorm_bdd S y) 0)
  have hsum : charEvalAtZero S χ y = ∑ a ∈ y.coeff.support, χ a * constantCoeff (y.coeff a) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single y]
    rw [map_finsuppSum]
    simp only [Finsupp.sum, charEvalAtZero_single]
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ => ?_
  rw [norm_mul]
  calc ‖χ a‖ * ‖constantCoeff (y.coeff a)‖ ≤ 1 * ‖constantCoeff (y.coeff a)‖ :=
        mul_le_mul_of_nonneg_right (hχ1 a) (norm_nonneg _)
    _ = ‖constantCoeff (y.coeff a)‖ := one_mul _
    _ ≤ S.gauss (y.coeff a) := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_le_gauss S _ (hy a)
    _ ≤ S.repNorm y := le_ciSup (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.repNorm_bdd S y) a

theorem taylorConstCoeffAtChar_mk (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    constantCoeff (ainfTaylorHom S χ hχ (Ideal.Quotient.mk _ y)) = charEvalAtZero S χ y := by
  rw [ainfTaylorHom, Ideal.Quotient.lift_mk]
  rfl

theorem ev_le_qnorm (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (hχ1 : ∀ a, ‖χ a‖ ≤ 1) (z : S.Ainf) (hz : z ∈ (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S).range) :
    ‖constantCoeff (ainfTaylorHom S χ hχ z)‖ ≤ S.qnorm z := by
  obtain ⟨y', rfl⟩ := hz
  unfold W4Base.qnorm
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S y'} :=
    ⟨⟨AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra ⊤).subtype y', fun a => by simp, rfl⟩⟩
  refine le_ciInf fun y => ?_
  have e : constantCoeff (ainfTaylorHom S χ hχ (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S y')) = charEvalAtZero S χ y.1 := by
    rw [← taylorConstCoeffAtChar_mk S χ hχ, y.2.2]
  rw [e]
  exact charEvalAtZero_le S χ hχ1 y.1 y.2.1

theorem norm_constantCoeff_ainfTaylorHom_le_snorm (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (hχ1 : ∀ a, ‖χ a‖ ≤ 1) (n : ℕ) (x : S.Ainf) (hx : x ∈ S.A n ⊤) :
    ‖constantCoeff (ainfTaylorHom S χ hχ x)‖ ≤ S.snorm x := by
  unfold W4Base.snorm
  refine le_ciInf fun k => ?_
  have hk : x ^ (k + 1) ∈ (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.representativeRingHom S).range :=
    AbsoluteGrothendieck.LeafBundles.LeafBundleExample.A_le_range_representativeRingHom S n (pow_mem hx _)
  have h1 := ev_le_qnorm S χ hχ hχ1 _ hk
  rw [map_pow, map_pow, norm_pow] at h1
  have hk0 : (k + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k
  have e : (1 : ℝ) / ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; ring
  rw [e]
  calc ‖constantCoeff (ainfTaylorHom S χ hχ x)‖ =
        (‖constantCoeff (ainfTaylorHom S χ hχ x)‖ ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hk0).symm
    _ ≤ S.qnorm (x ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)

end General

section Mult

variable (p : ℕ) [Fact p.Prime]

theorem mem_rankOneBaseCp_T_of_norm_lt (t : padicRationalSpace p 1) (ht : ‖t 0‖ < expConvergenceRadius p) : t ∈ (rankOneBaseCp p).T :=
  (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.rankOneBase_gnorm _ t).trans_lt ht

theorem norm_char_le_one_of_trivial_on_ball (χ : AddChar (padicRationalSpace p 1) ℂ_[p])
    (hχ : ∀ t : padicRationalSpace p 1, ‖t 0‖ < expConvergenceRadius p → χ t = 1) (a : padicRationalSpace p 1) : ‖χ a‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hom : 0 < expConvergenceRadius p := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((p : ℝ)⁻¹) ^ m < expConvergenceRadius p / (‖a 0‖ + 1) :=
    exists_pow_lt_of_lt_one (div_pos hom (by positivity)) (inv_lt_one_of_one_lt₀ hp1)
  have hT : ‖((p ^ m : ℕ) • a : padicRationalSpace p 1) 0‖ < expConvergenceRadius p := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Pi.smul_apply, smul_eq_mul, norm_mul, Nat.cast_pow,
      norm_pow, Padic.norm_p]
    have h1 : ‖a 0‖ < ‖a 0‖ + 1 := by linarith
    calc ((p : ℝ)⁻¹) ^ m * ‖a 0‖ ≤ ((p : ℝ)⁻¹) ^ m * (‖a 0‖ + 1) :=
          mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ < expConvergenceRadius p / (‖a 0‖ + 1) * (‖a 0‖ + 1) :=
          mul_lt_mul_of_pos_right hm (by positivity)
      _ = expConvergenceRadius p := by field_simp
  have h1 := hχ _ hT
  rw [AddChar.map_nsmul_eq_pow] at h1
  have h2 : ‖χ a‖ ^ (p ^ m) = 1 := by rw [← norm_pow, h1, norm_one]
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h2
  exact h2.le

theorem torsionRootOfUnity_pow (hp3 : 3 ≤ p) (χ : AddChar (padicRationalSpace p 1) ℂ_[p])
    (hχ : ∀ t : padicRationalSpace p 1, ‖t 0‖ < expConvergenceRadius p → χ t = 1) (n : ℕ) :
    χ (fun _ => ((p : ℚ_[p]) ^ n)⁻¹) ^ (p ^ (n + 1)) = 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← AddChar.map_nsmul_eq_pow]
  apply hχ
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Pi.smul_apply, smul_eq_mul, Nat.cast_pow, pow_succ,
    mul_comm ((p : ℚ_[p]) ^ n), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), mul_one,
    Padic.norm_p]
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  unfold expConvergenceRadius
  rw [← Real.rpow_neg_one]
  apply Real.rpow_lt_rpow_of_exponent_lt (by linarith)
  rw [neg_div, neg_lt_neg_iff, div_lt_one (by linarith)]
  linarith

end Mult

section EvC

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (i : Fin g)

def seriesEvalInVariable (x : ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, coeff (Finsupp.single i k) f * x ^ k

theorem prod_single_pow_const (r : ℝ) (k : ℕ) :
    (Finsupp.single i k).prod (fun _ e => r ^ e) = r ^ k :=
  Finsupp.prod_single_index (pow_zero r)

theorem tendsto_norm_coeff_single_mul_pow (r : ℝ) {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    Tendsto (fun k : ℕ => ‖coeff (Finsupp.single i k) f‖ * r ^ k) cofinite (𝓝 0) := by
  have h : Tendsto (fun t : Fin g →₀ ℕ => ‖coeff t f‖ * t.prod (fun _ e => r ^ e)) cofinite (𝓝 0) :=
    hf
  have h2 := h.comp (Finsupp.single_injective i).tendsto_cofinite
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply, prod_single_pow_const]

theorem norm_coeff_single_mul_pow_le {r : ℝ} {x : ℂ_[p]} (hx : ‖x‖ ≤ r) (f : MvPowerSeries (Fin g) ℂ_[p])
    (k : ℕ) : ‖coeff (Finsupp.single i k) f * x ^ k‖ ≤ ‖coeff (Finsupp.single i k) f‖ * r ^ k := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx k) (norm_nonneg _)

theorem seriesEvalInVariable_summable {r : ℝ} {x : ℂ_[p]} (hx : ‖x‖ ≤ r)
    {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    Summable (fun k : ℕ => coeff (Finsupp.single i k) f * x ^ k) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_coeff_single_mul_pow_le i hx f) (tendsto_norm_coeff_single_mul_pow i r hf)

theorem seriesEvalInVariable_le {r : ℝ} {x : ℂ_[p]} (hx : ‖x‖ ≤ r)
    {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    ‖seriesEvalInVariable i x f‖ ≤ polyradiusGaussNorm (fun _ : Fin g => r) f := by
  have hs := (seriesEvalInVariable_summable i hx hf).hasSum.tendsto_sum_nat
  have hg0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin g => r) f :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a
  refine le_of_tendsto hs.norm (Eventually.of_forall fun N => ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hg0 fun k _ => ?_
  refine (norm_coeff_single_mul_pow_le i hx f k).trans ?_
  have := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf (Finsupp.single i k)
  rwa [prod_single_pow_const] at this

theorem seriesEvalInVariable_add {r : ℝ} {x : ℂ_[p]} (hx : ‖x‖ ≤ r)
    {f h : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] g r) : seriesEvalInVariable i x (f + h) = seriesEvalInVariable i x f + seriesEvalInVariable i x h := by
  unfold seriesEvalInVariable
  rw [← (seriesEvalInVariable_summable i hx hf).tsum_add (seriesEvalInVariable_summable i hx hh)]
  congr 1
  funext k
  rw [map_add, add_mul]

theorem seriesEvalInVariable_sub {r : ℝ} {x : ℂ_[p]} (hx : ‖x‖ ≤ r)
    {f h : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] g r) : seriesEvalInVariable i x (f - h) = seriesEvalInVariable i x f - seriesEvalInVariable i x h := by
  unfold seriesEvalInVariable
  rw [← (seriesEvalInVariable_summable i hx hf).tsum_sub (seriesEvalInVariable_summable i hx hh)]
  congr 1
  funext k
  rw [map_sub, sub_mul]

theorem seriesEvalInVariable_C_mul (x c : ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    seriesEvalInVariable i x (C c * f) = c * seriesEvalInVariable i x f := by
  unfold seriesEvalInVariable
  rw [← tsum_mul_left]
  congr 1
  funext k
  rw [coeff_C_mul, mul_assoc]

theorem seriesEvalInVariable_one (x : ℂ_[p]) : seriesEvalInVariable i x (1 : MvPowerSeries (Fin g) ℂ_[p]) = 1 := by
  unfold seriesEvalInVariable
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    rw [coeff_one, if_neg, zero_mul]
    intro h
    exact hk (by simpa using congrArg (fun I => I i) h)

def seriesTruncInVariable (N : ℕ) (f : MvPowerSeries (Fin g) ℂ_[p]) : MvPowerSeries (Fin g) ℂ_[p] :=
  ∑ k ∈ Finset.range N, C (coeff (Finsupp.single i k) f) * X i ^ k

theorem seriesTruncInVariable_coeff (N k : ℕ) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    coeff (Finsupp.single i k) (seriesTruncInVariable i N f) =
      if k < N then coeff (Finsupp.single i k) f else 0 := by
  classical
  simp only [seriesTruncInVariable, map_sum, coeff_C_mul, coeff_X_pow]
  have hinj : ∀ j, (Finsupp.single i k = Finsupp.single i j) ↔ k = j :=
    fun j => (Finsupp.single_injective i).eq_iff
  simp only [hinj, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem X_mem_tateAlgebraEqualRadius₂ (r : ℝ) : (X i : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem seriesTruncInVariable_mem (N : ℕ) (f : MvPowerSeries (Fin g) ℂ_[p]) (r : ℝ) :
    seriesTruncInVariable i N f ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
    (Subring.pow_mem _ (X_mem_tateAlgebraEqualRadius₂ i r) k)

theorem seriesEvalInVariable_tr (x : ℂ_[p]) (N : ℕ) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    seriesEvalInVariable i x (seriesTruncInVariable i N f) =
      ∑ k ∈ Finset.range N, coeff (Finsupp.single i k) f * x ^ k := by
  unfold seriesEvalInVariable
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [seriesTruncInVariable_coeff, if_pos (Finset.mem_range.1 hk)]
  · intro k hk
    rw [seriesTruncInVariable_coeff, if_neg (fun h => hk (Finset.mem_range.2 h)), zero_mul]

theorem exists_gaussNorm_sub_seriesTruncInVariable_le [Subsingleton (Fin g)] {r : ℝ} {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, polyradiusGaussNorm (fun _ : Fin g => r) (f - seriesTruncInVariable i N f) ≤ ε := by
  have h := tendsto_norm_coeff_single_mul_pow i r hf
  rw [Nat.cofinite_eq_atTop] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 ε hε)
  refine ⟨N, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le hε.le fun t => ?_⟩
  have ht : t = Finsupp.single i (t i) := by
    ext j
    rw [Subsingleton.elim j i, Finsupp.single_eq_same]
  rw [ht, prod_single_pow_const, map_sub, seriesTruncInVariable_coeff]
  by_cases hk : t i < N
  · rw [if_pos hk, sub_self, norm_zero, zero_mul]; exact hε.le
  · rw [if_neg hk, sub_zero]
    exact (hN _ (by omega)).le

end EvC

section Phi

variable (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)

def taylorConstCoeffAtChar (n : ℕ) (χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p]) (f : (rankOneBaseCp p).PS) : ℂ_[p] :=
  constantCoeff (taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f))

theorem multFormalGroupData_n0_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) : (multFormalGroupData p hp3).n0 ≤ n :=
  Nat.zero_le n

theorem X_zero_mem_tateAlgebra_rankOneBaseCp {p : ℕ} [Fact p.Prime] (r : ℝ) :
    (X 0 : (rankOneBaseCp p).PS) ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := by
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

variable {p} (n : ℕ) (χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p])
  (hχ : ∀ t ∈ (rankOneBaseCp p).T, χ t = 1)
include hχ

theorem taylorConstCoeffAtChar_eq (f : (rankOneBaseCp p).PS) :
    taylorConstCoeffAtChar p hp3 n χ f = constantCoeff (ainfTaylorHom (rankOneBaseCp p) χ hχ ((multFormalGroupFunctions p hp3).jt n f)) := by
  rw [taylorConstCoeffAtChar, taylorExpansionAtChar_eq_ainfTaylorHom _ χ hχ]

theorem taylorConstCoeffAtChar_add {f g : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n))
    (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) :
    taylorConstCoeffAtChar p hp3 n χ (f + g) = taylorConstCoeffAtChar p hp3 n χ f + taylorConstCoeffAtChar p hp3 n χ g := by
  rw [taylorConstCoeffAtChar_eq hp3 n χ hχ, taylorConstCoeffAtChar_eq hp3 n χ hχ, taylorConstCoeffAtChar_eq hp3 n χ hχ,
    (multFormalGroupFunctions p hp3).jt_add n (multFormalGroupData_n0_le hp3 n) f hf g hg, map_add, map_add]

theorem taylorConstCoeffAtChar_sub {f g : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n))
    (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) :
    taylorConstCoeffAtChar p hp3 n χ (f - g) = taylorConstCoeffAtChar p hp3 n χ f - taylorConstCoeffAtChar p hp3 n χ g := by
  rw [taylorConstCoeffAtChar_eq hp3 n χ hχ, taylorConstCoeffAtChar_eq hp3 n χ hχ, taylorConstCoeffAtChar_eq hp3 n χ hχ,
    AbsoluteGrothendieck.SenModuleBundle.Bd.jt_map_sub (multFormalGroupFunctions p hp3) (multFormalGroupData_n0_le hp3 n) hf hg, map_sub, map_sub]

theorem taylorConstCoeffAtChar_mul {f g : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n))
    (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) :
    taylorConstCoeffAtChar p hp3 n χ (f * g) = taylorConstCoeffAtChar p hp3 n χ f * taylorConstCoeffAtChar p hp3 n χ g := by
  rw [taylorConstCoeffAtChar_eq hp3 n χ hχ, taylorConstCoeffAtChar_eq hp3 n χ hχ, taylorConstCoeffAtChar_eq hp3 n χ hχ,
    (multFormalGroupFunctions p hp3).jt_mul n (multFormalGroupData_n0_le hp3 n) f hf g hg, map_mul, map_mul]

theorem taylorConstCoeffAtChar_C (c : ℂ_[p]) : taylorConstCoeffAtChar p hp3 n χ (C c) = c := by
  rw [taylorConstCoeffAtChar_eq hp3 n χ hχ, (multFormalGroupFunctions p hp3).jt_C n (multFormalGroupData_n0_le hp3 n), ainfTaylorHom_mono,
    map_mul, map_mul, constantCoeff_C, constantCoeff_C, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_expLin,
    AddChar.map_zero_eq_one, one_mul, one_mul]

theorem taylorConstCoeffAtChar_pow {f : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) (k : ℕ) :
    taylorConstCoeffAtChar p hp3 n χ (f ^ k) = taylorConstCoeffAtChar p hp3 n χ f ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one (C (σ := Fin (rankOneBaseCp p).g) (R := ℂ_[p])), taylorConstCoeffAtChar_C hp3 n χ hχ]
  | succ k ih =>
    rw [pow_succ, taylorConstCoeffAtChar_mul hp3 n χ hχ (pow_mem hf k) hf, ih, pow_succ]

theorem norm_char_padicRationalSpace_le_one (a : padicRationalSpace p 1) : ‖χ a‖ ≤ 1 :=
  norm_char_le_one_of_trivial_on_ball p χ (fun t ht => hχ t (mem_rankOneBaseCp_T_of_norm_lt p t ht)) a

theorem taylorConstCoeffAtChar_le {f : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) :
    ‖taylorConstCoeffAtChar p hp3 n χ f‖ ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) f := by
  rw [taylorConstCoeffAtChar_eq hp3 n χ hχ]
  refine (norm_constantCoeff_ainfTaylorHom_le_snorm (rankOneBaseCp p) χ hχ (norm_char_padicRationalSpace_le_one χ hχ) n _
    ((multFormalGroupFunctions p hp3).levelRestriction_mem₂ n (multFormalGroupData_n0_le hp3 n) f hf)).trans ?_
  exact (multFormalGroupFunctions p hp3).levelRestriction_norm n (multFormalGroupData_n0_le hp3 n) f hf


theorem taylorConstCoeffAtChar_X : taylorConstCoeffAtChar p hp3 n χ (X 0) = torsionRootOfUnity p χ n - 1 := by
  set v1 : padicRationalSpace p 1 := fun _ => 1 with hv1
  have hlat : v1 ∈ (rankOneBaseCp p).lat 0 := by
    intro i; rw [pow_zero, hv1]; simp
  have hz : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.integralCoordinate v1 = 1 := by
    apply PadicInt.ext
    rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.integralCoordinate_coe v1 (by rw [hv1]; simp), PadicInt.coe_one]
  have hua : (multFormalGroupFunctions p hp3).ua v1 = 1 + X 0 := by
    show AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ _ (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.integralCoordinate v1) = _
    rw [hz]
    exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.binomialSeries_one_eq_one_add_X _
  have hmem1 : (1 + X 0 : (rankOneBaseCp p).PS) ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
    add_mem (one_mem _) (X_zero_mem_tateAlgebra_rankOneBaseCp _)
  have hX : (X 0 : (rankOneBaseCp p).PS) = (1 + X 0) - C 1 := by rw [map_one]; ring
  rw [hX, taylorConstCoeffAtChar_sub hp3 n χ hχ hmem1 (by rw [map_one]; exact one_mem _), taylorConstCoeffAtChar_C hp3 n χ hχ,
    ← hua, taylorConstCoeffAtChar_eq hp3 n χ hχ, (multFormalGroupFunctions p hp3).levelRestriction_unit n (multFormalGroupData_n0_le hp3 n) v1 hlat,
    ainfTaylorHom_mono, map_mul, map_mul, constantCoeff_C, map_one, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_expLin, mul_one,
    mul_one]
  have hv : ((p : ℚ_[p]) ^ n)⁻¹ • v1 = (fun _ => ((p : ℚ_[p]) ^ n)⁻¹ : padicRationalSpace p 1) := by
    funext i
    rw [hv1, Pi.smul_apply, smul_eq_mul, mul_one]
  congr 2

include hp3 in
theorem torsionRootOfUnity_le : ‖torsionRootOfUnity p χ n - 1‖ ≤ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n := by
  rw [← taylorConstCoeffAtChar_X hp3 n χ hχ]
  refine (taylorConstCoeffAtChar_le hp3 n χ hχ (X_zero_mem_tateAlgebra_rankOneBaseCp _)).trans_eq ?_
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => AbsoluteGrothendieck.SenModuleBundle.Bd.pos_of_mem_admissibleNormRadii₃ ((multFormalGroupFunctions p hp3).rho_mem n)) 0

end Phi

section PhiEv

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) (χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p])
  (hχ : ∀ t ∈ (rankOneBaseCp p).T, χ t = 1)
include hχ

theorem taylorConstCoeffAtChar_tr (N : ℕ) (f : (rankOneBaseCp p).PS) :
    taylorConstCoeffAtChar p hp3 n χ (seriesTruncInVariable 0 N f) =
      ∑ k ∈ Finset.range N, coeff (Finsupp.single 0 k) f * (torsionRootOfUnity p χ n - 1) ^ k := by
  have hm : ∀ k ∈ Finset.range N, (C (coeff (Finsupp.single 0 k) f) * X 0 ^ k : (rankOneBaseCp p).PS) ∈
      tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g ((multFormalGroupFunctions p hp3).rho n) := fun k _ =>
    Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (Subring.pow_mem _ (X_zero_mem_tateAlgebra_rankOneBaseCp _) k)
  unfold seriesTruncInVariable
  rw [taylorConstCoeffAtChar_eq hp3 n χ hχ, AbsoluteGrothendieck.SenModuleBundle.Bd.jt_map_sum₂ (multFormalGroupFunctions p hp3) (multFormalGroupData_n0_le hp3 n) _ _ hm,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← taylorConstCoeffAtChar_eq hp3 n χ hχ, taylorConstCoeffAtChar_mul hp3 n χ hχ (MvPowerSeries.isRestricted_C _ _)
    (Subring.pow_mem _ (X_zero_mem_tateAlgebra_rankOneBaseCp _) k), taylorConstCoeffAtChar_C hp3 n χ hχ,
    taylorConstCoeffAtChar_pow hp3 n χ hχ (X_zero_mem_tateAlgebra_rankOneBaseCp _), taylorConstCoeffAtChar_X hp3 n χ hχ]

instance subsingleton_fin_rankOneBaseCp_g : Subsingleton (Fin (rankOneBaseCp p).g) := by
  show Subsingleton (Fin 1); infer_instance

theorem taylorConstCoeffAtChar_ev {f : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) :
    taylorConstCoeffAtChar p hp3 n χ f = seriesEvalInVariable 0 (torsionRootOfUnity p χ n - 1) f := by
  have hz := torsionRootOfUnity_le hp3 n χ hχ
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have := subsingleton_fin_rankOneBaseCp_g (p := p)
  obtain ⟨N, hN⟩ := exists_gaussNorm_sub_seriesTruncInVariable_le 0 hf hε
  have hg : f - seriesTruncInVariable 0 N f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
    sub_mem hf (seriesTruncInVariable_mem 0 N f _)
  have e1 : taylorConstCoeffAtChar p hp3 n χ f = taylorConstCoeffAtChar p hp3 n χ (f - seriesTruncInVariable 0 N f) +
      taylorConstCoeffAtChar p hp3 n χ (seriesTruncInVariable 0 N f) := by
    rw [← taylorConstCoeffAtChar_add hp3 n χ hχ hg (seriesTruncInVariable_mem 0 N f _), sub_add_cancel]
  have e2 : seriesEvalInVariable 0 (torsionRootOfUnity p χ n - 1) f =
      seriesEvalInVariable 0 (torsionRootOfUnity p χ n - 1) (f - seriesTruncInVariable 0 N f) +
      seriesEvalInVariable 0 (torsionRootOfUnity p χ n - 1) (seriesTruncInVariable 0 N f) := by
    rw [← seriesEvalInVariable_add 0 hz hg (seriesTruncInVariable_mem 0 N f _), sub_add_cancel]
  rw [e1, e2, taylorConstCoeffAtChar_tr hp3 n χ hχ, seriesEvalInVariable_tr, add_sub_add_right_eq_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (taylorConstCoeffAtChar_le hp3 n χ hχ hg).trans hN
  · rw [norm_neg]; exact (seriesEvalInVariable_le 0 hz hg).trans hN

theorem coeff_one_taylor_eq_torsionRootOfUnity_mul_pderiv {f : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) :
    coeff (Finsupp.single 0 1) (taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f)) =
      ((p : ℂ_[p]) ^ n)⁻¹ * torsionRootOfUnity p χ n *
        seriesEvalInVariable 0 (torsionRootOfUnity p χ n - 1) (pderiv (R := ℂ_[p]) 0 f) := by
  have hrpos : 0 < AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n := AbsoluteGrothendieck.SenModuleBundle.Bd.pos_of_mem_admissibleNormRadii₃ ((multFormalGroupFunctions p hp3).rho_mem n)
  have hd : pderiv (R := ℂ_[p]) 0 f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
    (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateDerivBound_thm (fun _ => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) (fun _ => hrpos) 0 f hf).1
  have hmem1 : (1 + X 0 : (rankOneBaseCp p).PS) ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
    add_mem (one_mem _) (X_zero_mem_tateAlgebra_rankOneBaseCp _)
  have hds : (multFormalGroupFunctions p hp3).ds f = (1 + X 0) * pderiv (R := ℂ_[p]) 0 f :=
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation_apply (Cp := ℂ_[p]) f
  have h1 : taylorConstCoeffAtChar p hp3 n χ ((multFormalGroupFunctions p hp3).ds f) =
      (p : ℂ_[p]) ^ n * coeff (Finsupp.single 0 1) (taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f)) := by
    unfold taylorConstCoeffAtChar
    rw [(multFormalGroupFunctions p hp3).levelRestriction_leafDeriv n (multFormalGroupData_n0_le hp3 n) f hf,
      ((AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionRingHom_holds (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3)) χ hχ).2.2.2 n, map_mul,
      constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp
  have h2 : taylorConstCoeffAtChar p hp3 n χ ((multFormalGroupFunctions p hp3).ds f) =
      torsionRootOfUnity p χ n * seriesEvalInVariable 0 (torsionRootOfUnity p χ n - 1) (pderiv (R := ℂ_[p]) 0 f) := by
    rw [hds, taylorConstCoeffAtChar_mul hp3 n χ hχ hmem1 hd, taylorConstCoeffAtChar_add hp3 n χ hχ (one_mem _) (X_zero_mem_tateAlgebra_rankOneBaseCp _),
      ← map_one (C (σ := Fin (rankOneBaseCp p).g) (R := ℂ_[p])), taylorConstCoeffAtChar_C hp3 n χ hχ,
      taylorConstCoeffAtChar_X hp3 n χ hχ, taylorConstCoeffAtChar_ev hp3 n χ hχ hd, add_sub_cancel]
  have hpn : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [h1] at h2
  rw [mul_assoc, ← h2, ← mul_assoc, inv_mul_cancel₀ hpn, one_mul]

end PhiEv

theorem firstTwoTaylorCoeffs_holds : firstTwoTaylorCoeffs := by
  intro p _ hp3 n χ hχ
  refine ⟨torsionRootOfUnity_pow p hp3 χ (fun t ht => hχ t (mem_rankOneBaseCp_T_of_norm_lt p t ht)) n,
    torsionRootOfUnity_le hp3 n χ hχ, fun f hf => ⟨taylorConstCoeffAtChar_ev hp3 n χ hχ hf, coeff_one_taylor_eq_torsionRootOfUnity_mul_pderiv hp3 n χ hχ hf⟩⟩

end

end AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm
