import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.IsotypicTrace
import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.ShellOperatorMatrix
import Mathlib
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurLemma
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.OnePlace
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Norm
import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.BoundedConductor
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S) (X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S))

def postcompRepresentation : Representation ℂ (∀ w : S, (LocalAlgebraAt B w.1)ˣ) (X.E →L[ℂ] (LC ∅ hD').E) where
  toFun k := { toFun := fun T => ((LC ∅ hD').ρ (jS f k)).toContinuousLinearEquiv.toContinuousLinearMap.comp T
               map_add' := fun _ _ => ContinuousLinearMap.comp_add _ _ _
               map_smul' := fun _ _ => ContinuousLinearMap.comp_smul _ _ _ }
  map_one' := by ext T u; simp [LocalHarmonicAnalysis.UnitaryContinuousRep.one]
  map_mul' k k' := by ext T u; simp [LocalHarmonicAnalysis.UnitaryContinuousRep.mul]

theorem postcompRepresentation_apply (k : ∀ w : S, (LocalAlgebraAt B w.1)ˣ) (T : X.E →L[ℂ] (LC ∅ hD').E) (u : X.E) :
    postcompRepresentation hD' f X k T u = (LC ∅ hD').ρ (jS f k) (T u) := rfl

theorem norm_postcompRepresentation (k : ∀ w : S, (LocalAlgebraAt B w.1)ˣ) (T : X.E →L[ℂ] (LC ∅ hD').E) : ‖postcompRepresentation hD' f X k T‖ = ‖T‖ :=
  ((LC ∅ hD').ρ (jS f k)).toLinearIsometry.norm_toContinuousLinearMap_comp

abbrev emb (w : S) : (LocalAlgebraAt B w.1)ˣ →* ∀ w : S, (LocalAlgebraAt B w.1)ˣ := MonoidHom.mulSingle (fun v : S => (LocalAlgebraAt B v.1)ˣ) w

theorem mul_emb_eq_emb_conj_mul (w : S) (k : ∀ w : S, (LocalAlgebraAt B w.1)ˣ) (x : (LocalAlgebraAt B w.1)ˣ) :
    k * emb w x = emb w (k w * x * (k w)⁻¹) * k := by
  funext v
  by_cases h : v = w
  · subst h; simp [emb]
  · simp [emb, Pi.mulSingle_eq_of_ne h]

theorem Rw_eq (w : S) (ν : Measure (LocalAlgebraAt B w.1)ˣ) (φ : (LocalAlgebraAt B w.1)ˣ → ℂ) (T : X.E →L[ℂ] (LC ∅ hD').E)
    (hi : Integrable (fun x => φ x • postcompRepresentation hD' f X (emb w x) T) ν) (u : X.E) :
    LocalConvolutionAction hD' f w ν φ (T u) = shellOperator (postcompRepresentation hD' f X) (emb w) ν φ T u := by
  rw [shellOperator, ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply]; rfl
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open Filter Topology
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness

theorem contr {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (a : ι → ℝ) (c : ι → ℂ) (G : ℝ → V)
    (i0 : ι) (hc0 : c i0 ≠ 0) (ha : ∀ i, i ≠ i0 → c i ≠ 0 → a i0 < a i) (N0 : ℝ)
    (hsum : Summable fun i => ‖c i‖ * Real.exp (-(N0 * a i)))
    (hG : ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ C, ∀ s, ‖G s‖ ≤ C * Real.exp (-(N * s)))
    (heq : ∀ s, HasSum (fun i => c i • G (s + a i)) 0) : G = 0 := by
  classical
  set f : ℝ → ι → ℝ := fun N i => if i = i0 then 0 else ‖c i‖ * Real.exp (-(N * (a i - a i0))) with hf
  have hbd : Summable fun i => ‖c i‖ * Real.exp (-(N0 * (a i - a i0))) := by
    refine (hsum.mul_right (Real.exp (N0 * a i0))).congr fun i => ?_
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hle : ∀ N, N0 ≤ N → ∀ i, ‖f N i‖ ≤ ‖c i‖ * Real.exp (-(N0 * (a i - a i0))) := by
    intro N hN i
    by_cases h : i = i0
    · simp only [hf, h, if_true, norm_zero]; positivity
    · by_cases hci : c i = 0
      · simp [hf, h, hci]
      simp only [hf, h, if_false]
      have hd : 0 ≤ a i - a i0 := (sub_pos.2 (ha i h hci)).le
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
  have hlim : Tendsto (fun N => ∑' i, f N i) atTop (𝓝 (∑' _i : ι, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbd (fun i => ?_) ?_
    · by_cases h : i = i0
      · simp [hf, h]
      · by_cases hci : c i = 0
        · simp [hf, h, hci]
        simp only [hf, h, if_false]
        have hd : 0 < a i - a i0 := sub_pos.2 (ha i h hci)
        have : Tendsto (fun N : ℝ => Real.exp (-(N * (a i - a i0)))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hd))
        simpa using this.const_mul ‖c i‖
    · filter_upwards [eventually_ge_atTop N0] with N hN i using hle N hN i
  rw [tsum_zero] at hlim
  have hpos : 0 < ‖c i0‖ := norm_pos_iff.2 hc0
  obtain ⟨N₁, hN₁⟩ := hG
  obtain ⟨N, hN1, hN0, hN2⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and ((eventually_ge_atTop N0).and (eventually_ge_atTop N₁))).exists
  have hsN : Summable (f N) := Summable.of_norm_bounded hbd (hle N hN0)
  set ε := (∑' i, f N i) / ‖c i0‖
  have hε0 : 0 ≤ ε := div_nonneg (tsum_nonneg fun i => by
    simp only [hf]; split_ifs <;> positivity) hpos.le
  have hε1 : ε < 1 := (div_lt_one hpos).2 hN1
  have step : ∀ Bd : ℝ, (∀ s, ‖G s‖ ≤ Bd * Real.exp (-(N * s))) → ∀ s, ‖G s‖ ≤ ε * Bd * Real.exp (-(N * s)) := by
    intro Bd hB s
    have h1 := hasSum_ite_sub_hasSum (heq (s - a i0)) i0
    have h2 : HasSum (fun i => Bd * Real.exp (-(N * s)) * f N i) (Bd * Real.exp (-(N * s)) * ∑' i, f N i) :=
      hsN.hasSum.mul_left _
    have h3 := h1.norm_le_of_bounded h2 fun i => by
      by_cases h : i = i0
      · simp [hf, h]
      · simp only [hf, h, if_false, norm_smul]
        calc ‖c i‖ * ‖G (s - a i0 + a i)‖ ≤ ‖c i‖ * (Bd * Real.exp (-(N * (s - a i0 + a i)))) := by
              gcongr; exact hB _
          _ = Bd * Real.exp (-(N * s)) * (‖c i‖ * Real.exp (-(N * (a i - a i0)))) := by
              rw [show -(N * (s - a i0 + a i)) = -(N * s) + -(N * (a i - a i0)) by ring, Real.exp_add]; ring
    rw [zero_sub, norm_neg, norm_smul, sub_add_cancel] at h3
    rw [show ε * Bd * Real.exp (-(N * s)) = Bd * Real.exp (-(N * s)) * (∑' i, f N i) / ‖c i0‖ by
      simp only [ε]; ring]
    rw [le_div_iff₀ hpos]; linarith [h3]
  obtain ⟨C, hC⟩ := hN₁ N hN2
  have hit : ∀ k : ℕ, ∀ s, ‖G s‖ ≤ ε ^ k * C * Real.exp (-(N * s)) := by
    intro k; induction k with
    | zero => simpa using hC
    | succ k ih => intro s; have := step _ ih s; rw [pow_succ]; linarith [this, show ε * (ε ^ k * C) = ε ^ k * ε * C by ring]
  funext s
  have ht : Tendsto (fun k : ℕ => ε ^ k * C * Real.exp (-(N * s))) atTop (𝓝 (0 * C * Real.exp (-(N * s)))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1).mul_const _).mul_const _
  rw [zero_mul, zero_mul] at ht
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht fun k => hit k s)

end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open Filter Topology
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness

theorem summable_pi_prod {S : Type} [Fintype S] [DecidableEq S] (f : S → ℤ → ℝ) (h0 : ∀ w j, 0 ≤ f w j)
    (hs : ∀ w, Summable (f w)) : Summable fun k : S → ℤ => ∏ w, f w (k w) := by
  classical
  refine summable_of_sum_le (c := ∏ w, ∑' j, f w j) (fun k => Finset.prod_nonneg fun w _ => h0 w _) fun u => ?_
  calc ∑ k ∈ u, ∏ w, f w (k w) ≤ ∑ k ∈ Fintype.piFinset (fun w => u.image (· w)), ∏ w, f w (k w) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Fintype.mem_piFinset.2 fun w =>
          Finset.mem_image_of_mem _ hk) fun k _ _ => Finset.prod_nonneg fun w _ => h0 w _
    _ = ∏ w, ∑ j ∈ u.image (· w), f w j := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ w, ∑' j, f w j := Finset.prod_le_prod₀ (fun w _ => Finset.sum_nonneg fun j _ => h0 w j)
        fun w _ => (hs w).sum_le_tsum _ fun j _ => h0 w j

theorem summable_shell (b : ℤ → ℂ) (L : ℤ) (hL : ∀ k, b k ≠ 0 → L ≤ k) (Bd : ℝ) (hB : ∀ k, ‖b k‖ ≤ Bd)
    {l : ℝ} (hl : 0 < l) : Summable fun k : ℤ => ‖b k‖ * Real.exp (-(k * l)) := by
  have h0 : ∀ k : ℤ, 0 ≤ ‖b k‖ * Real.exp (-(k * l)) := fun k => by positivity
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun k => h0 k) (fun k => ?_) ((summable_geometric_of_lt_one
      (Real.exp_pos (-l)).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left Bd)
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (k : ℝ) * -l = -(k * l) by ring]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
  · refine summable_of_ne_finset_zero (s := Finset.range (Int.toNat (-L) + 1)) fun k hk => ?_
    have : b (-(k : ℤ)) = 0 := by
      by_contra h
      have := hL _ h
      simp only [Finset.mem_range, not_lt] at hk
      omega
    simp [this]

section cmp
variable {S Y : Type} [Fintype S] [DecidableEq S] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (lq : S → ℝ) (hlq : ∀ w, 0 < lq w) (G Fv : ℝ → Y) (hF : Fv 0 ≠ 0)
  (hG : ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ C, ∀ s, ‖G s‖ ≤ C * Real.exp (-(N * s)))
include hlq hF hG

theorem cmp_le (b b0 : S → ℤ → ℂ) (e e0 : ℂ) (he : e ≠ 0) (he0 : e0 ≠ 0) (Bd : ℝ) (hB : ∀ w k, ‖b w k‖ ≤ Bd)
    (hB0 : ∀ w k, ‖b0 w k‖ ≤ Bd) (ℓ ℓ0 : S → ℤ) (hℓ : ∀ w, b w (ℓ w) ≠ 0 ∧ ∀ k, b w k ≠ 0 → ℓ w ≤ k)
    (hℓ0 : ∀ w, b0 w (ℓ0 w) ≠ 0 ∧ ∀ k, b0 w k ≠ 0 → ℓ0 w ≤ k)
    (h : ∀ s, HasSum (fun k : S → ℤ => (∏ w, b w (k w)) • G (s + ∑ w, (k w : ℝ) * lq w)) (e • Fv s))
    (h0 : ∀ s, HasSum (fun k : S → ℤ => (∏ w, b0 w (k w)) • G (s + ∑ w, (k w : ℝ) * lq w)) (e0 • Fv s)) :
    ∑ w, (ℓ0 w : ℝ) * lq w ≤ ∑ w, (ℓ w : ℝ) * lq w := by
  classical
  by_contra hlt
  push Not at hlt
  set a : (S → ℤ) → ℝ := fun k => ∑ w, (k w : ℝ) * lq w with ha
  set c : (S → ℤ) → ℂ := fun k => ∏ w, b w (k w)
  set c0 : (S → ℤ) → ℂ := fun k => ∏ w, b0 w (k w)
  have hc : ∀ k, c k ≠ 0 → ∀ w, ℓ w ≤ k w := fun k hk w =>
    (hℓ w).2 _ (Finset.prod_ne_zero_iff.1 hk w (Finset.mem_univ _))
  have hc0 : ∀ k, c0 k ≠ 0 → ∀ w, ℓ0 w ≤ k w := fun k hk w =>
    (hℓ0 w).2 _ (Finset.prod_ne_zero_iff.1 hk w (Finset.mem_univ _))
  have amono : ∀ k k' : S → ℤ, (∀ w, k w ≤ k' w) → a k ≤ a k' := fun k k' hk =>
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hk w) (hlq w).le
  have c0l : c0 ℓ = 0 := by
    by_contra hne
    exact absurd (amono _ _ (hc0 ℓ hne)) (not_le.2 hlt)
  have cl : c ℓ ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => (hℓ w).1
  set d : (S → ℤ) → ℂ := fun k => e0 * c k - e * c0 k
  have hd : ∀ s, HasSum (fun k => d k • G (s + a k)) 0 := fun s => by
    have := ((h s).const_smul e0).sub ((h0 s).const_smul e)
    simp only [smul_smul, ← sub_smul] at this
    convert this using 1
    rw [mul_comm e0 e, sub_self, zero_smul]
  have G0 := contr a d G ℓ (by simp [d, c0l, he0, cl]) (fun k hk hdk => by
      by_cases hck : c k ≠ 0
      · have hle := hc k hck
        obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ k w := by
          by_contra hall; push Not at hall; exact hk (funext fun w => (hall w).symm)
        exact Finset.sum_lt_sum (fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hle w) (hlq w).le)
          ⟨w, Finset.mem_univ _, mul_lt_mul_of_pos_right (by exact_mod_cast lt_of_le_of_ne (hle w) hw) (hlq w)⟩
      · push Not at hck
        have hc0k : c0 k ≠ 0 := fun h0 => hdk (by simp [d, hck, h0])
        exact hlt.trans_le (amono _ _ (hc0 k hc0k)))
    1 (by
      have sb : ∀ (bb : S → ℤ → ℂ) (ll : S → ℤ), (∀ w, bb w (ll w) ≠ 0 ∧ ∀ k, bb w k ≠ 0 → ll w ≤ k) →
          (∀ w k, ‖bb w k‖ ≤ Bd) → Summable fun k : S → ℤ => ‖∏ w, bb w (k w)‖ * Real.exp (-(1 * a k)) := by
        intro bb ll hll hbb
        have := summable_pi_prod (fun w j => ‖bb w j‖ * Real.exp (-(j * lq w))) (fun w j => by positivity)
          fun w => summable_shell (bb w) (ll w) (hll w).2 Bd (hbb w) (hlq w)
        refine this.congr fun k => ?_
        rw [Finset.prod_mul_distrib, ← norm_prod, ← Real.exp_sum, one_mul, ha]
        simp only [Finset.sum_neg_distrib]
      refine (((sb b ℓ hℓ hB).mul_left ‖e0‖).add ((sb b0 ℓ0 hℓ0 hB0).mul_left ‖e‖)).of_nonneg_of_le
        (fun k => by positivity) fun k => ?_
      calc ‖d k‖ * Real.exp (-(1 * a k)) ≤ (‖e0‖ * ‖c k‖ + ‖e‖ * ‖c0 k‖) * Real.exp (-(1 * a k)) := by
            gcongr
            exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
        _ = _ := by ring)
    hG hd
  have h00 := h 0
  simp only [G0, Pi.zero_apply, smul_zero] at h00
  have := hasSum_zero.unique h00
  exact hF ((smul_eq_zero.1 this.symm).resolve_left he)

theorem cmp_eq (b b0 : S → ℤ → ℂ) (e e0 : ℂ) (he : e ≠ 0) (he0 : e0 ≠ 0) (Bd Bd0 : ℝ) (hB : ∀ w k, ‖b w k‖ ≤ Bd)
    (hB0 : ∀ w k, ‖b0 w k‖ ≤ Bd0) (ℓ ℓ0 : S → ℤ) (hℓ : ∀ w, b w (ℓ w) ≠ 0 ∧ ∀ k, b w k ≠ 0 → ℓ w ≤ k)
    (hℓ0 : ∀ w, b0 w (ℓ0 w) ≠ 0 ∧ ∀ k, b0 w k ≠ 0 → ℓ0 w ≤ k)
    (h : ∀ s, HasSum (fun k : S → ℤ => (∏ w, b w (k w)) • G (s + ∑ w, (k w : ℝ) * lq w)) (e • Fv s))
    (h0 : ∀ s, HasSum (fun k : S → ℤ => (∏ w, b0 w (k w)) • G (s + ∑ w, (k w : ℝ) * lq w)) (e0 • Fv s)) :
    ∑ w, (ℓ w : ℝ) * lq w = ∑ w, (ℓ0 w : ℝ) * lq w := by
  have hB1 : ∀ w k, ‖b w k‖ ≤ max Bd Bd0 := fun w k => (hB w k).trans (le_max_left _ _)
  have hB2 : ∀ w k, ‖b0 w k‖ ≤ max Bd Bd0 := fun w k => (hB0 w k).trans (le_max_right _ _)
  exact le_antisymm (cmp_le lq hlq G Fv hF hG b0 b e0 e he0 he _ hB2 hB1 ℓ0 ℓ hℓ0 hℓ h0 h)
    (cmp_le lq hlq G Fv hF hG b b0 e e0 he he0 _ hB1 hB2 ℓ ℓ0 hℓ hℓ0 h h0)
end cmp

theorem cond_bound {S : Type} [Fintype S] [DecidableEq S] (lq : S → ℝ) (hlq : ∀ w, 0 < lq w) (e : S → ℕ)
    (he : ∀ w, 0 < e w) (cS : S → ℤ) (c : S → ℕ) (ℓ : S → ℤ)
    (hb : ∀ w, ℓ w ≤ -((e w * (c w - 1) : ℕ) : ℤ) + cS w) (L0 : ℝ) (hL : ∑ w, (ℓ w : ℝ) * lq w = L0) (w : S) :
    c w ≤ max 1 ⌈1 + ((cS w : ℝ) - (L0 - ∑ w, |(cS w : ℝ)| * lq w) / lq w)⌉₊ := by
  have hup : ∀ w, (ℓ w : ℝ) ≤ cS w := fun w => by
    have h := hb w
    have : (0 : ℤ) ≤ ((e w * (c w - 1) : ℕ) : ℤ) := by positivity
    exact_mod_cast (show ℓ w ≤ cS w by omega)
  have hlow : (L0 - ∑ w, |(cS w : ℝ)| * lq w) / lq w ≤ ℓ w := by
    rw [div_le_iff₀ (hlq w)]
    have split := Finset.add_sum_erase Finset.univ (fun w => (ℓ w : ℝ) * lq w) (Finset.mem_univ w)
    have split' := Finset.add_sum_erase Finset.univ (fun w => |(cS w : ℝ)| * lq w) (Finset.mem_univ w)
    have h1 : ∑ x ∈ Finset.univ.erase w, (ℓ x : ℝ) * lq x ≤ ∑ x ∈ Finset.univ.erase w, |(cS x : ℝ)| * lq x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ((hup x).trans (le_abs_self _)) (hlq x).le
    have h2 : 0 ≤ |(cS w : ℝ)| * lq w := mul_nonneg (abs_nonneg _) (hlq w).le
    linarith
  have hc : ((c w - 1 : ℕ) : ℝ) ≤ cS w - ℓ w := by
    have h := hb w
    have h3 : ((c w - 1 : ℕ) : ℤ) ≤ ((e w * (c w - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ (he w)
    have : ((c w - 1 : ℕ) : ℤ) ≤ cS w - ℓ w := by omega
    exact_mod_cast this
  refine le_max_of_le_right (Nat.cast_le.1 ((show (c w : ℝ) ≤ _ from ?_).trans (Nat.le_ceil _)))
  have : (c w : ℝ) ≤ ((c w - 1 : ℕ) : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos (c w) with h | h
    · rw [h]; simp
    · rw [Nat.cast_sub h]; simp
  linarith
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {G : Type} [Group G] [TopologicalSpace G] (X : SymplecticTransfer.URep G) {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [CompleteSpace W] (ρ : G →* (W ≃ₗᵢ[ℂ] W))

theorem schur_pull (T : X.E →L[ℂ] W) (hT : ∀ g u, T (X.ρ g u) = ρ g (T u)) (hT0 : T ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u, (ContinuousLinearMap.adjoint T) (T u) = c • u := by
  set A := ContinuousLinearMap.adjoint T ∘L T
  have hA : ∀ g x, A (X.ρ g x) = X.ρ g (A x) := fun g x => ext_inner_left ℂ fun y => by
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hT]
    rw [show ⟪y, X.ρ g ((ContinuousLinearMap.adjoint T) (T x))⟫_ℂ =
        ⟪X.ρ g⁻¹ y, (ContinuousLinearMap.adjoint T) (T x)⟫_ℂ by rw [WhittakerFunctionals.rho_adj, inv_inv],
      ContinuousLinearMap.adjoint_inner_right, hT, ← (ρ g).inner_map_map (ρ g⁻¹ (T y)), map_inv]
    simp
  obtain ⟨c, hc⟩ := WhittakerFunctionals.schur_op X A hA
  refine ⟨c, fun h0 => hT0 ?_, hc⟩
  ext u
  have : ⟪T u, T u⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, show (ContinuousLinearMap.adjoint T) (T u) = A u from rfl, hc, h0,
      zero_smul, inner_zero_right]
  simpa using this

theorem pull {T : X.E →L[ℂ] W} {c : ℂ} (hc : c ≠ 0) (hcu : ∀ u, (ContinuousLinearMap.adjoint T) (T u) = c • u)
    {ι : Type} {f : ι → X.E} {y : X.E} (h : HasSum (fun k => T (f k)) (T y)) : HasSum f y := by
  have := (h.mapL (ContinuousLinearMap.adjoint T)).const_smul c⁻¹
  simpa [hcu, smul_smul, inv_mul_cancel₀ hc] using this
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S) (X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S))
  [∀ w : S, FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1)] [∀ w : S, Nontrivial (LocalAlgebraAt B w.1)]
  (um : ∀ w : S, ∀ x y : LocalAlgebraAt B w.1, nm w.1 (x + y) ≤ max (nm w.1 x) (nm w.1 y))

def ProductOfHigherUnits (m : S → ℕ) (hm : ∀ w, 1 ≤ m w) : Subgroup (∀ w : S, (LocalAlgebraAt B w.1)ˣ) :=
  Subgroup.pi Set.univ fun w => DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) (m w) (hm w)

theorem mem_lvl' (m : S → ℕ) (hm : ∀ w, 1 ≤ m w) (T : X.E →L[ℂ] (LC ∅ hD').E) (hT : T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j)
    (h : ∀ w, ∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) (m w) (hm w), postcompRepresentation hD' f X (emb w x) T = T) (k) (hk : k ∈ ProductOfHigherUnits um m hm) (u : X.E) : (LC ∅ hD').ρ (jS f k) (T u) = T u := by
  let St : Subgroup (∀ w : S, (LocalAlgebraAt B w.1)ˣ) :=
    { carrier := {k | ∀ u, (LC ∅ hD').ρ (jS f k) (T u) = T u}
      one_mem' := fun u => by rw [show jS f 1 = 1 from map_one _]; exact (LC ∅ hD').one _
      mul_mem' := fun {a b} (ha : ∀ u, (LC ∅ hD').ρ (jS f a) (T u) = T u)
          (hb : ∀ u, (LC ∅ hD').ρ (jS f b) (T u) = T u) u => by
        show (LC ∅ hD').ρ (jS f (a * b)) (T u) = T u
        rw [show jS f (a * b) = jS f a * jS f b from map_mul _ _ _, LocalHarmonicAnalysis.UnitaryContinuousRep.mul, hb u, ha u]
      inv_mem' := fun {a} (ha : ∀ u, (LC ∅ hD').ρ (jS f a) (T u) = T u) u => by
        show (LC ∅ hD').ρ (jS f a⁻¹) (T u) = T u
        conv_lhs => rw [← ha u]
        rw [← LocalHarmonicAnalysis.UnitaryContinuousRep.mul, show jS f a⁻¹ * jS f a = 1 by rw [← map_mul, inv_mul_cancel, map_one], LocalHarmonicAnalysis.UnitaryContinuousRep.one] }
  have hle : ProductOfHigherUnits um m hm ≤ St := (Subgroup.pi_le_iff).2 fun w => by
    rintro _ ⟨x, hx, rfl⟩ u
    exact congrArg (fun S' : X.E →L[ℂ] (LC ∅ hD').E => S' u) (h w x hx)
  exact hle hk u

theorem mem_lvl (m : S → ℕ) (hm : ∀ w, 1 ≤ m w) (T : X.E →L[ℂ] (LC ∅ hD').E) (hT : T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j)
    (h : ∀ w, ∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) (m w) (hm w), postcompRepresentation hD' f X (emb w x) T = T) :
    T ∈ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um m hm) := by
  exact ⟨hT, fun k hk u => mem_lvl' hD' f X um m hm T hT h k hk u⟩

theorem lvl_fix (m : S → ℕ) (hm : ∀ w, 1 ≤ m w) {T : X.E →L[ℂ] (LC ∅ hD').E}
    (hT : T ∈ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um m hm)) (w : S) :
    ∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) (m w) (hm w), postcompRepresentation hD' f X (emb w x) T = T := fun x hx => by
  ext u
  refine hT.2 _ (fun v _ => ?_) u
  by_cases h : v = w
  · subst h; simpa [emb] using hx
  · simp [emb, Pi.mulSingle_eq_of_ne h]

theorem Rw_smul (w : S) (ν : Measure (LocalAlgebraAt B w.1)ˣ) (φ : (LocalAlgebraAt B w.1)ˣ → ℂ) (c : ℂ) (y : (LC ∅ hD').E) :
    LocalConvolutionAction hD' f w ν φ (c • y) = c • LocalConvolutionAction hD' f w ν φ y := by
  simp only [LocalConvolutionAction, map_smul, smul_comm (φ _) c]
  exact integral_smul c _

theorem productConvolutionAction_eq_prod_smul (ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ) (φ : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ) (β : S → ℂ)
    (T : X.E →L[ℂ] (LC ∅ hD').E) (h : ∀ w y, LocalConvolutionAction hD' f w (ν w) (φ w) (T y) = β w • T y) (y : X.E) :
    ProductConvolutionAction hD' f ν φ (T y) = (∏ w, β w) • T y := by
  have key : ∀ L : List S, L.foldr (fun w z => LocalConvolutionAction hD' f w (ν w) (φ w) z) (T y) = (L.map β).prod • T y := by
    intro L; induction L with
    | nil => simp
    | cons w L ih => rw [List.foldr_cons, ih, Rw_smul, h, smul_smul, List.map_cons, List.prod_cons, mul_comm]
  rw [ProductConvolutionAction, key, Finset.prod_map_toList]
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S) (X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S))
  [∀ w : S, FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1)] [∀ w : S, Nontrivial (LocalAlgebraAt B w.1)]
  (um : ∀ w : S, ∀ x y : LocalAlgebraAt B w.1, nm w.1 (x + y) ≤ max (nm w.1 x) (nm w.1 y))

abbrev lq (w : S) : ℝ := Real.log (SymplecticTransfer.qv w.1)

structure Ctx (ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ) (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1))
    (ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ) (F G : ℝ → X.E →L[ℂ] X.E) (e : S → ℕ) (cS : S → ℤ) (vol : S → ℕ → ℝ) : Prop where
  hF : F 0 ≠ 0
  hG : ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ C, ∀ s, ‖G s‖ ≤ C * Real.exp (-(N * s))
  opi : ∀ m : S → ℕ, (∀ w, 1 ≤ m w) → ∀ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j, ∀ s u,
      HasSum (fun k : S → ℤ => ProductConvolutionAction hD' f ν (fun w => auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w))
          (T (G (s + ∑ w, (k w : ℝ) * lq w) u)))
        (ProductConvolutionAction hD' f ν (fun w x => (PrincipalUnitSet w.1 (m w)).indicator 1 (x : LocalAlgebraAt B w.1)) (T (F s u)))
  place : ∀ (w : S) (r : Submodule ℂ (X.E →L[ℂ] (LC ∅ hD').E)) [FiniteDimensional ℂ r], Irr (postcompRepresentation hD' f X) r →
    ∀ m (hm : 1 ≤ m), FixAt (postcompRepresentation hD' f X) (emb w) (um w) r m hm →
    (∀ h2 : 2 ≤ m, ¬ FixAt (postcompRepresentation hD' f X) (emb w) (um w) r (m - 1) (by omega)) →
    ∃ b : ℤ → ℂ, (∀ k, ∀ T ∈ r, ∀ y, LocalConvolutionAction hD' f w (ν w) (auxiliaryTransform w.1 (ψ w) (μ w) m k) (T y) = b k • T y) ∧
      (∀ k, b k ≠ 0 → -((e w * m : ℕ) : ℤ) - cS w ≤ k) ∧
      (∀ k, b k ≠ 0 → ∃ k', k' ≤ -((e w * (m - 1) : ℕ) : ℤ) + cS w ∧ b k' ≠ 0) ∧ ∃ Bd, ∀ k, ‖b k‖ ≤ Bd
  hvol : ∀ w m (hm : 1 ≤ m) (T : X.E →L[ℂ] (LC ∅ hD').E),
    (∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) m hm, postcompRepresentation hD' f X (emb w x) T = T) →
    ∀ y, LocalConvolutionAction hD' f w (ν w) (fun x => (PrincipalUnitSet w.1 m).indicator 1 (x : LocalAlgebraAt B w.1)) (T y) = (vol w m : ℂ) • T y
  vol_ne_zero₃ : ∀ w m, 1 ≤ m → vol w m ≠ 0
  he : ∀ w, 0 < e w
  fd : ∀ m hm, FiniteDimensional ℂ (IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um m hm))

variable {hD' f X um} {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)}
  {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} {F G : ℝ → X.E →L[ℂ] X.E} {e : S → ℕ} {cS : S → ℤ} {vol : S → ℕ → ℝ}

set_option maxHeartbeats 1000000 in
theorem data (C : Ctx hD' f X um ψ μ ν F G e cS vol) {m : S → ℕ} {hm : ∀ w, 1 ≤ m w}
    {r : Submodule ℂ (X.E →L[ℂ] (LC ∅ hD').E)} [FiniteDimensional ℂ r] (hr : Irr (postcompRepresentation hD' f X) r)
    (hle : r ≤ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um m hm)) :
    ∃ (c : S → ℕ) (hc : ∀ w, 1 ≤ c w) (b : S → ℤ → ℂ) (ℓ : S → ℤ),
      (∀ w, FixAt (postcompRepresentation hD' f X) (emb w) (um w) r (c w) (hc w)) ∧
      (∀ w, b w (ℓ w) ≠ 0 ∧ ∀ k, b w k ≠ 0 → ℓ w ≤ k) ∧
      (∀ w, -((e w * c w : ℕ) : ℤ) - cS w ≤ ℓ w ∧ ℓ w ≤ -((e w * (c w - 1) : ℕ) : ℤ) + cS w) ∧
      (∃ Bd, ∀ w k, ‖b w k‖ ≤ Bd) ∧
      ∃ V0 : ℂ, V0 ≠ 0 ∧ ∀ s u, HasSum (fun k : S → ℤ => (∏ w, b w (k w)) • G (s + ∑ w, (k w : ℝ) * lq w) u)
        (V0 • F s u) := by
  have ex : ∀ w, ∃ j, ∃ hj : 1 ≤ j, FixAt (postcompRepresentation hD' f X) (emb w) (um w) r j hj := fun w =>
    ⟨m w, hm w, fun x hx T hT => lvl_fix hD' f X um m hm (hle hT) w x hx⟩
  let c : S → ℕ := fun w => Nat.find (ex w)
  have hc : ∀ w, 1 ≤ c w := fun w => (Nat.find_spec (ex w)).1
  have hfix : ∀ w, FixAt (postcompRepresentation hD' f X) (emb w) (um w) r (c w) (hc w) := fun w => (Nat.find_spec (ex w)).2
  have hmin : ∀ w, ∀ h2 : 2 ≤ c w, ¬ FixAt (postcompRepresentation hD' f X) (emb w) (um w) r (c w - 1) (by omega) := fun w h2 hf =>
    Nat.find_min (ex w) (show c w - 1 < c w by omega) ⟨by omega, hf⟩
  have hp := fun w => C.place w r hr (c w) (hc w) (hfix w) (hmin w)
  choose b hbR hbL hbM hbB using hp
  choose Bd hBd using hbB
  obtain ⟨T, hT, hT0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.2.1
  have hTG : T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j := (hle hT).1
  obtain ⟨c0, hc0, hcu⟩ := schur_pull X ((LC ∅ hD').ρ.comp f.j) T (fun g u => hTG g u) hT0
  set V0 : ℂ := ∏ w, (vol w (c w) : ℂ)
  have hV0 : V0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => by exact_mod_cast C.vol_ne_zero₃ w (c w) (hc w)
  have hsum : ∀ s u, HasSum (fun k : S → ℤ => (∏ w, b w (k w)) • G (s + ∑ w, (k w : ℝ) * lq w) u) (V0 • F s u) := by
    intro s u
    have h := C.opi c hc T hTG s u
    rw [productConvolutionAction_eq_prod_smul hD' f X ν _ (fun w => (vol w (c w) : ℂ)) T (fun w y => C.hvol w (c w) (hc w) T
      (fun x hx => hfix w x hx T hT) y)] at h
    have h' : HasSum (fun k : S → ℤ => T ((∏ w, b w (k w)) • G (s + ∑ w, (k w : ℝ) * lq w) u)) (T (V0 • F s u)) := by
      rw [map_smul]
      refine h.congr_fun fun k => ?_
      rw [map_smul, productConvolutionAction_eq_prod_smul hD' f X ν _ (fun w => b w (k w)) T (fun w y => hbR w (k w) T hT y)]
    exact pull X hc0 hcu h'
  have hne : ∀ w, ∃ k, b w k ≠ 0 := by
    intro w
    by_contra hall
    push Not at hall
    apply C.hF
    ext u
    have h := hsum 0 u
    have z : ∀ k : S → ℤ, (∏ w, b w (k w)) = 0 := fun k =>
      Finset.prod_eq_zero (Finset.mem_univ w) (hall (k w))
    simp only [z, zero_smul] at h
    have := hasSum_zero.unique h
    simpa [hV0] using this.symm
  have hℓ : ∀ w, ∃ l, b w l ≠ 0 ∧ ∀ k, b w k ≠ 0 → l ≤ k := fun w =>
    Int.exists_least_of_bdd ⟨_, fun k hk => hbL w k hk⟩ (hne w)
  choose ℓ hℓ using hℓ
  refine ⟨c, hc, b, ℓ, hfix, hℓ, fun w => ⟨hbL w _ (hℓ w).1, ?_⟩, ⟨∑ w, |Bd w|, fun w k => (hBd w k).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun w => |Bd w|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ w)))⟩, V0, hV0, hsum⟩
  obtain ⟨k', hk', hk'0⟩ := hbM w _ (hℓ w).1
  exact ((hℓ w).2 k' hk'0).trans hk'
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} {hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ'} {f : Fr A S} {X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)}
  [∀ w : S, FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1)] [∀ w : S, Nontrivial (LocalAlgebraAt B w.1)]
  {um : ∀ w : S, ∀ x y : LocalAlgebraAt B w.1, nm w.1 (x + y) ≤ max (nm w.1 x) (nm w.1 y)}
  {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)}
  {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} {F G : ℝ → X.E →L[ℂ] X.E} {e : S → ℕ} {cS : S → ℤ} {vol : S → ℕ → ℝ}

theorem lq_pos (w : S) : 0 < lq w := Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ w.1)

theorem fix_mono {w : S} {r : Submodule ℂ (X.E →L[ℂ] (LC ∅ hD').E)} {j j' : ℕ} {hj : 1 ≤ j} (hj' : 1 ≤ j')
    (hle : j ≤ j') (h : FixAt (postcompRepresentation hD' f X) (emb w) (um w) r j hj) :
    FixAt (postcompRepresentation hD' f X) (emb w) (um w) r j' hj' := fun x hx T hT => h x (by
  have hx' : nm w.1 ((x : LocalAlgebraAt B w.1) - 1) ≤ (SymplecticTransfer.qv w.1 ^ j')⁻¹ := hx
  show nm w.1 ((x : LocalAlgebraAt B w.1) - 1) ≤ (SymplecticTransfer.qv w.1 ^ j)⁻¹
  exact hx'.trans (inv_anti₀ (pow_pos (SymplecticTransfer.residueCard_pos₃ _) _) (pow_le_pow_right₀ (SymplecticTransfer.one_lt_residueCard₇ _).le hle))) T hT

theorem irr_bound (C : Ctx hD' f X um ψ μ ν F G e cS vol) : ∃ (Cb : S → ℕ) (hCb : ∀ w, 1 ≤ Cb w),
    ∀ m hm (r : Submodule ℂ (X.E →L[ℂ] (LC ∅ hD').E)), Irr (postcompRepresentation hD' f X) r →
      r ≤ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um m hm) → r ≤ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um Cb hCb) := by
  by_cases hex : ∃ (m : S → ℕ) (hm : ∀ w, 1 ≤ m w) (r : Submodule ℂ (X.E →L[ℂ] (LC ∅ hD').E)),
      Irr (postcompRepresentation hD' f X) r ∧ r ≤ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um m hm)
  swap
  · exact ⟨fun _ => 1, fun _ => le_rfl, fun m hm r hr hle => absurd ⟨m, hm, r, hr, hle⟩ hex⟩
  obtain ⟨m0, hm0, r0, hr0, hle0⟩ := hex
  have := C.fd m0 hm0
  have : FiniteDimensional ℂ r0 := Submodule.finiteDimensional_of_le hle0
  obtain ⟨c0, hc0, b0, ℓ0, -, hℓ0, hb0, ⟨Bd0, hBd0⟩, V00, hV00, hs0⟩ := data C hr0 hle0
  obtain ⟨u0, hu0⟩ : ∃ u, F 0 u ≠ 0 := by
    by_contra h; push Not at h; exact C.hF (ContinuousLinearMap.ext h)
  have hG' : ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ K, ∀ s, ‖G s u0‖ ≤ K * Real.exp (-(N * s)) := by
    obtain ⟨N₀, hN⟩ := C.hG
    refine ⟨N₀, fun N hN' => ?_⟩
    obtain ⟨K, hK⟩ := hN N hN'
    exact ⟨K * ‖u0‖, fun s => ((G s).le_opNorm u0).trans (by
      have := hK s
      calc ‖G s‖ * ‖u0‖ ≤ K * Real.exp (-(N * s)) * ‖u0‖ := by gcongr
        _ = _ := by ring)⟩
  set L0 := ∑ w, (ℓ0 w : ℝ) * lq w
  refine ⟨fun w => max 1 ⌈1 + ((cS w : ℝ) - (L0 - ∑ w, |(cS w : ℝ)| * lq w) / lq w)⌉₊, fun w => le_max_left _ _,
    fun m hm r hr hle => ?_⟩
  have := C.fd m hm
  have : FiniteDimensional ℂ r := Submodule.finiteDimensional_of_le hle
  obtain ⟨c, hc, b, ℓ, hfix, hℓ, hb, ⟨Bd, hBd⟩, V0, hV0, hs⟩ := data C hr hle
  have hL : ∑ w, (ℓ w : ℝ) * lq w = L0 :=
    cmp_eq lq lq_pos (fun s => G s u0) (fun s => F s u0) hu0 hG' b b0 V0 V00 hV0 hV00 Bd Bd0 hBd hBd0 ℓ ℓ0 hℓ hℓ0
      (fun s => hs s u0) (fun s => hs0 s u0)
  intro T hT
  refine mem_lvl hD' f X um _ _ T (hle hT).1 fun w x hx => ?_
  exact fix_mono (hj := hc w) _ (cond_bound lq lq_pos e C.he cS c ℓ (fun w => (hb w).2) L0 hL w) (hfix w) x hx T hT
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open scoped SimpleTraceFormula.BoundedConductorFiniteness
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def RamifiedPlaceOperatorsExist : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' hD' f => ∀ X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  (∃ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1 ∧ X.ρ g ≠ 1) →
  ∃ (_ : ∀ w : S, FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1)) (_ : ∀ w : S, Nontrivial (LocalAlgebraAt B w.1))
    (um : ∀ w : S, ∀ x y : LocalAlgebraAt B w.1, BoundedConductorFiniteness.nm w.1 (x + y) ≤ max (BoundedConductorFiniteness.nm w.1 x) (BoundedConductorFiniteness.nm w.1 y))
    (ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ) (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)) (ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ)
    (F G : ℝ → X.E →L[ℂ] X.E) (e : S → ℕ) (cS : S → ℤ) (vol : S → ℕ → ℝ),
    BoundedConductorFiniteness.Ctx hD' f X um ψ μ ν F G e cS vol
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
namespace RamifiedPlaceOperators
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S) (X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S))
  [∀ w : S, FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1)] [∀ w : S, Nontrivial (LocalAlgebraAt B w.1)]
  [∀ w : S, IsTopologicalRing (LocalAlgebraAt B w.1)] [∀ w : S, LocallyCompactSpace (LocalAlgebraAt B w.1)]
  [∀ w : S, LG (LocalAlgebraAt B w.1)ˣ] [∀ w : S, BorelSpace (LocalAlgebraAt B w.1)]
  (um : ∀ w : S, ∀ x y : LocalAlgebraAt B w.1, nm w.1 (x + y) ≤ max (nm w.1 x) (nm w.1 y))
  (cont : ∀ w : S, Continuous (nm w.1 : LocalAlgebraAt B w.1 → ℝ))

include cont in
theorem indicator_op_eq_vol_smul (w : S) (ν : Measure (LocalAlgebraAt B w.1)ˣ) (m : ℕ) (hm : 1 ≤ m) (T : X.E →L[ℂ] (LC ∅ hD').E)
    (hfix : ∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) m hm, postcompRepresentation hD' f X (emb w x) T = T) (y : X.E) :
    LocalConvolutionAction hD' f w ν (fun x => (PrincipalUnitSet w.1 m).indicator 1 (x : LocalAlgebraAt B w.1)) (T y) =
      ((ν.real {g : (LocalAlgebraAt B w.1)ˣ | (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m} : ℝ) : ℂ) • T y := by
  have hs : MeasurableSet {g : (LocalAlgebraAt B w.1)ˣ | (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m} :=
    (isOpen_Uu (um w) (cont w) m hm).measurableSet
  have e : ∀ x : (LocalAlgebraAt B w.1)ˣ, (PrincipalUnitSet w.1 m).indicator (1 : LocalAlgebraAt B w.1 → ℂ) (x : LocalAlgebraAt B w.1) •
      (LC ∅ hD').ρ (jS f (Pi.mulSingle w x)) (T y) =
      ({g : (LocalAlgebraAt B w.1)ˣ | (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m}).indicator (fun _ => T y) x := by
    intro x
    by_cases hx : (x : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m
    · have h1 := congrArg (fun S' : X.E →L[ℂ] (LC ∅ hD').E => S' y) (hfix x hx)
      have h2 : (LC ∅ hD').ρ (jS f (Pi.mulSingle w x)) (T y) = T y := h1
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ {g : (LocalAlgebraAt B w.1)ˣ | (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m} from hx), h2]
      simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ {g : (LocalAlgebraAt B w.1)ˣ | (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m} from hx), zero_smul]
  simp only [LocalConvolutionAction, e]
  rw [integral_indicator hs, setIntegral_const]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)

set_option maxHeartbeats 1000000 in
include cont in
theorem place_of (w : S) {ψ : AddChar (LocalAlgebraAt B w.1) ℂ} {μ : Measure (LocalAlgebraAt B w.1)} {ν : Measure (LocalAlgebraAt B w.1)ˣ}
    [μ.IsAddHaarMeasure] [IsTwoSidedHaarMeasure ν] (hψ : Continuous ψ)
    (cpt : ∀ ε : ℝ, IsCompact {x : LocalAlgebraAt B w.1 | nm w.1 x ≤ ε}) (hU : ∀ m : ℕ, IsCompact (PrincipalUnitSet w.1 m : Set (LocalAlgebraAt B w.1)))
    (hSh : ∀ k, IsCompact (DivisionAlgebraNormShell.Sh w.1 (LocalAlgebraAt B w.1) k)) {e : ℕ} {cS : ℤ}
    (hS : ∀ (d : ℕ) (r : (LocalAlgebraAt B w.1)ˣ →* Mat d ℂ) (m : ℕ), IsIrreducibleSmoothDivisionRep r → 1 ≤ m →
      (∀ g : (LocalAlgebraAt B w.1)ˣ, (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m → r g = 1) →
      (2 ≤ m → ∃ g : (LocalAlgebraAt B w.1)ˣ, (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 (m - 1) ∧ r g ≠ 1) →
      (∀ k (g x : (LocalAlgebraAt B w.1)ˣ), auxiliaryTransform w.1 ψ μ m k (g * x * g⁻¹) = auxiliaryTransform w.1 ψ μ m k x) ∧
      (∀ k, ∃ b : ℂ, shellCoefficient w.1 ψ μ ν r m k = b • (1 : Mat d ℂ)) ∧
      (∀ k, shellCoefficient w.1 ψ μ ν r m k ≠ 0 → -((e * m : ℕ) : ℤ) - cS ≤ k) ∧
      (∀ k, shellCoefficient w.1 ψ μ ν r m k ≠ 0 → ∃ k', k' ≤ -((e * (m - 1) : ℕ) : ℤ) + cS ∧ shellCoefficient w.1 ψ μ ν r m k' ≠ 0))
    (r : Submodule ℂ (X.E →L[ℂ] (LC ∅ hD').E)) [FiniteDimensional ℂ r] (hr : Irr (postcompRepresentation hD' f X) r)
    (m : ℕ) (hm : 1 ≤ m) (hfix : FixAt (postcompRepresentation hD' f X) (emb w) (um w) r m hm)
    (hmin : ∀ h2 : 2 ≤ m, ¬ FixAt (postcompRepresentation hD' f X) (emb w) (um w) r (m - 1) (by omega)) :
    ∃ b : ℤ → ℂ, (∀ k, ∀ T ∈ r, ∀ y, LocalConvolutionAction hD' f w ν (auxiliaryTransform w.1 ψ μ m k) (T y) = b k • T y) ∧
      (∀ k, b k ≠ 0 → -((e * m : ℕ) : ℤ) - cS ≤ k) ∧
      (∀ k, b k ≠ 0 → ∃ k', k' ≤ -((e * (m - 1) : ℕ) : ℤ) + cS ∧ b k' ≠ 0) ∧ ∃ Bd, ∀ k, ‖b k‖ ≤ Bd := by
  have hφ : ∀ m k, Integrable (auxiliaryTransform w.1 ψ μ m k) ν := fun m k =>
    DivisionAlgebraNormShell.integrable_shf (um w) (cont w) hψ hU hSh m k
  obtain ⟨b, hb, h1, h2⟩ := place (v := w.1) (postcompRepresentation hD' f X) (emb w) (um w) (cont w)
    (Pi.evalMonoidHom _ w) (fun k x => mul_emb_eq_emb_conj_mul w k x) (norm_postcompRepresentation hD' f X) hφ hS hr m hm hfix hmin
  refine ⟨b, fun k T hT y => ?_, h1, h2, μ.real (PrincipalUnitSet w.1 m) * ν.real (DivisionAlgebraNormShell.Sh w.1 (LocalAlgebraAt B w.1) 0), fun k => ?_⟩
  · have hi : Integrable (fun x => auxiliaryTransform w.1 ψ μ m k x • postcompRepresentation hD' f X (emb w x) T) ν :=
      int_of (hφ m k) (loc_const (postcompRepresentation hD' f X) (emb w) (isOpen_Uu (um w) (cont w) m hm)
        fun x hx => hfix x hx T hT) (C := ‖T‖) fun x => (norm_postcompRepresentation hD' f X _ _).le
    rw [Rw_eq hD' f X w ν _ T hi, hb k T hT]; rfl
  · obtain ⟨T, hT, hT0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.2.1
    have hpos : 0 < ‖T‖ := norm_pos_iff.2 hT0
    have h3 := norm_shellOperator_le (postcompRepresentation hD' f X) (emb w) (ν := ν) (norm_postcompRepresentation hD' f X) (hφ m k) T
    rw [hb k T hT, norm_smul] at h3
    have h4 := DivisionAlgebraNormShell.integral_norm_shf_le (ν := ν) (μ := μ) (um w) (cont w) cpt hψ hU hSh m k
    exact le_of_mul_le_mul_right (h3.trans (mul_le_mul_of_nonneg_right h4 hpos.le)) hpos
end RamifiedPlaceOperators
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} {hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ'} {f : Fr A S} {X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)}
  [∀ w : S, FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1)] [∀ w : S, Nontrivial (LocalAlgebraAt B w.1)]
  {um : ∀ w : S, ∀ x y : LocalAlgebraAt B w.1, nm w.1 (x + y) ≤ max (nm w.1 x) (nm w.1 y)}
  {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)}
  {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} {F G : ℝ → X.E →L[ℂ] X.E} {e : S → ℕ} {cS : S → ℤ} {vol : S → ℕ → ℝ}

theorem postcompRepresentation_eq : postcompRepresentation hD' f X = postcomposeRepOnOperators (LC ∅ hD') (jS f) X := rfl

instance ProductOfHigherUnits_normal (m : S → ℕ) (hm : ∀ w, 1 ≤ m w) : (ProductOfHigherUnits um m hm).Normal := ⟨fun k hk g w _ => by
  have := (DivisionAlgebraNormShell.normal_Uu (um w) (m w) (hm w)).conj_mem (k w) (hk w (Set.mem_univ _)) (g w)
  simpa using this⟩

theorem j_mul_jS_comm : ∀ a b, f.j a * jS f b = jS f b * f.j a := fun a b => by
  simp only [Fr.j, jS, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
  change f.e.symm _ * f.e.symm _ = f.e.symm _ * f.e.symm _
  rw [← map_mul, ← map_mul]
  exact congrArg f.e.symm (Prod.ext (by simp) (by simp))

theorem ucd (C : Ctx hD' f X um ψ μ ν F G e cS vol) : ∃ (Cb : S → ℕ) (hCb : ∀ w, 1 ≤ Cb w),
    ∀ m hm, IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um m hm) ≤ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) (ProductOfHigherUnits um Cb hCb) := by
  obtain ⟨Cb, hCb, h⟩ := irr_bound C
  refine ⟨Cb, hCb, fun m hm => ?_⟩
  have := C.fd m hm
  exact proj j_mul_jS_comm _ _ fun r hr hle => h m hm r hr hle
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness

theorem boundedConductor_of_ramifiedPlaceOperatorsExist (hb : RamifiedCompletionProperties) (hsm : SmoothingStatement) (hc : RamifiedPlaceOperatorsExist) : BoundedConductor₂ := by
  intro n E _ _ _ B _ _ _ A S h1 hce hr hd hsp _ _ μ' _ D' hD' f X hX
  obtain ⟨i1, i2, um, ψ, μ, ν, F, G, e, cS, vol, C⟩ := hc n E B A S h1 hce hr hd hsp μ' D' hD' f X hX
  obtain ⟨Cb, hCb, hu⟩ := ucd C
  have hbw := hb n E B A S h1 hce hr hd hsp
  have Uopen : ∀ (m : S → ℕ) (hm : ∀ w, 1 ≤ m w), IsOpen (ProductOfHigherUnits um m hm : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)) := by
    intro m hm
    have e : (ProductOfHigherUnits um m hm : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)) = Set.pi Set.univ fun w => (DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) (m w) (hm w) : Set _) := by
      ext k; simp [ProductOfHigherUnits, Subgroup.mem_pi]
    rw [e]
    refine isOpen_set_pi Set.finite_univ fun w _ => ?_
    obtain ⟨-, -, itr, -, -, -, -, -, -, cont, -⟩ := hbw w
    exact isOpen_Uu (um w) cont (m w) (hm w)
  refine ⟨ProductOfHigherUnits um Cb hCb, Uopen Cb hCb, fun T hT k hk u => ?_⟩
  refine (hsm n E B A S h1 hce hr hd hsp μ' D' hD' f X (ProductOfHigherUnits um Cb hCb) inferInstance (Uopen Cb hCb)
    (fun J' _ hJ'o _ => ?_) hT).2 k hk u
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.1 hJ'o 1 J'.one_mem
  have hj : ∀ w : S, ∃ j : ℕ, 1 ≤ j ∧ (w ∈ I → ∀ g : (LocalAlgebraAt B w.1)ˣ,
      nm w.1 ((g : LocalAlgebraAt B w.1) - 1) ≤ (SymplecticTransfer.qv w.1 ^ j)⁻¹ → g ∈ t w) := by
    intro w
    by_cases hw : w ∈ I
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, nb⟩ := hbw w
      obtain ⟨j, hj⟩ := nb (t w) ((ht w hw).1.mem_nhds (ht w hw).2)
      refine ⟨max 1 j, le_max_left _ _, fun _ g hg => hj g (hg.trans ?_)⟩
      exact inv_anti₀ (pow_pos (SymplecticTransfer.residueCard_pos₃ _) _) (pow_le_pow_right₀ (SymplecticTransfer.one_lt_residueCard₇ _).le (le_max_right _ _))
    · exact ⟨1, le_rfl, fun h => absurd h hw⟩
  choose m hm hmt using hj
  have hle : ProductOfHigherUnits um m hm ≤ J' := fun k hk => hsub fun w hw => hmt w hw (k w) (hk w (Set.mem_univ _))
  intro T' hT'
  exact hu m hm ⟨hT'.1, fun k hk u => hT'.2 k (hle hk) u⟩
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open scoped SimpleTraceFormula.BoundedConductorFiniteness
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
set_option maxHeartbeats 1000000 in
theorem fdJ (hs : DivisionIdeleGroupProperties) {n : ℕ} {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {B : Type} [DivisionRing B]
    [Algebra E B] [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)} (h1 : 1 < n)
    (hce : Algebra.IsCentral E B) (hr : Module.finrank E B = n ^ 2) (hd : ∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x)
    (hsp : ∀ w ∉ S, Nonempty (Spl B n w)) [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
    {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S) (X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S))
    (J : Subgroup (∀ w : S, (LocalAlgebraAt B w.1)ˣ)) (hJ : IsOpen (J : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ))) :
    FiniteDimensional ℂ (IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) J) := by
  obtain ⟨-, -, -, -, -, -, -, -, hΓ, -, ⟨D0, -, ⟨Q, hQ, hDQ⟩, hfd⟩, -⟩ := hs n E B A S h1 hce hr hd hsp
  have hD0 := hfd μ'
  have hf : μ' D' < ⊤ := by
    rw [hD'.measure_eq hD0]; exact (measure_mono hDQ).trans_lt hQ.measure_lt_top
  have hsm0 : LocalHarmonicAnalysis.Smoother (RationalUnitsLattice A) ∅ μ' D0 := UnitaryTraceComparison.Spec.smoother hD0 ⟨Q, hQ, hDQ⟩
  have hsm : LocalHarmonicAnalysis.Smoother (RationalUnitsLattice A) ∅ μ' D' := fun U hU => by
    obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := hsm0 U hU
    exact ⟨α, a1, a2, a3, a4, a5, fun φ hφ => a6 φ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.c2_tr hD0 hD' hφ)⟩
  have hcai := LocalHarmonicAnalysis.compactApproximateIdentity_of_smoother (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') hD' hΓ hf hsm
  have he : ∀ x : DivisionAlgebraAdelicUnits A, x = f.j (f.e x).1 * jS f (f.e x).2 := fun x => by
    simp only [Fr.j, jS, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    change x = f.e.symm _ * f.e.symm _
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply]
  have hcomm : ∀ a b, f.j a * jS f b = jS f b * f.j a := fun a b => by
    simp only [Fr.j, jS, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    change f.e.symm _ * f.e.symm _ = f.e.symm _ * f.e.symm _
    rw [← map_mul, ← map_mul]
    exact congrArg f.e.symm (Prod.ext (by simp) (by simp))
  have hj : Continuous f.j := f.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  exact finiteDimensional_intertwinersFixedBySubgroup sep (LC ∅ hD') μ' hcai f.j (jS f) hj (fun x => (f.e x).1) (fun x => (f.e x).2)
    (continuous_fst.comp f.e.continuous) (continuous_snd.comp f.e.continuous) (by simp) (by simp) he hcomm X J hJ

set_option maxHeartbeats 1000000 in
theorem ramifiedPlaceOperatorsExist_of_fourierOperatorIdentity (hS : DivisionIdeleGroupProperties) (hD : DivisionAlgebraUnitsProperties) (hB : RamifiedCompletionProperties) (hO : FourierOperatorIdentity) : RamifiedPlaceOperatorsExist := by
  intro n E _ _ _ B _ _ _ A S hn hc hd hdiv hspl _ _ μ' _ D' hD' f X hX
  have hb := hB n E B A S hn hc hd hdiv hspl
  obtain ⟨-, -, hLG, hmt, hcd, -, hUH, -⟩ := hS n E B A S hn hc hd hdiv hspl
  choose i1 i2 i3 i4 i5 i6 i7 i8 um cont cpt hSh hU hnb using hb
  have := i1
  have := i2
  have := i3
  have := i5
  have j1 : ∀ w : S, LG (LocalAlgebraAt B w.1)ˣ := fun w => hLG w.1
  have j2 : ∀ w : S, BorelSpace (LocalAlgebraAt B w.1) := fun w => ⟨rfl⟩
  obtain ⟨ψ, hψ, rest⟩ := hO n E B A S hn hc hd hdiv hspl μ' D' hD' f X hX
  let μ : ∀ w : S, Measure (LocalAlgebraAt B w.1) := fun w => Measure.addHaar
  let ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ := fun w => Measure.haar
  have j3 : ∀ w, (μ w).IsAddHaarMeasure := fun w => inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  have j4 : ∀ w, (ν w).IsHaarMeasure := fun w => inferInstanceAs (Measure.haar).IsHaarMeasure
  have j5 : ∀ w, IsTwoSidedHaarMeasure (ν w) := fun w => hUH w.1 w.2 _ (j4 w)
  obtain ⟨F, G, hF, hG, hopi⟩ := rest μ ν j3 j4
  have hsh := fun w : S => (haveI := hmt w.1
    auxiliaryItem₄ hD E w.1 n (LocalAlgebraAt B w.1) (by omega) (hdiv w.1 w.2) (hcd w.1).1 (hcd w.1).2 (ψ w) (μ w) (ν w) (hψ w) (j3 w) (j4 w))
  choose e cS he hSl using hsh
  refine ⟨i1, i2, um, ψ, μ, ν, F, G, e, cS, fun w m => (ν w).real {g | (g : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m}, ?_⟩
  exact
    { hF := hF
      hG := hG
      opi := hopi
      place := fun w r _ hr m hm hfix hmin => RamifiedPlaceOperators.place_of hD' f X um cont w (hψ w).1 (cpt w) (hU w) (hSh w)
        (hSl w) r hr m hm hfix hmin
      hvol := fun w m hm T hfix y => RamifiedPlaceOperators.indicator_op_eq_vol_smul hD' f X um cont w (ν w) m hm T hfix y
      vol_ne_zero₃ := fun w m hm => (vol_pos (um w) (cont w) (hSh w 0) m hm).ne'
      he := he
      fd := fun m hm => fdJ hS hn hc hd hdiv hspl hD' f X _ (by
        show IsOpen (Set.pi Set.univ fun w => (DivisionAlgebraNormShell.PrincipalUnitSubgroup (um w) (m w) (hm w) : Set (LocalAlgebraAt B w.1)ˣ))
        exact isOpen_set_pi Set.finite_univ fun w _ => isOpen_Uu (um w) (cont w) (m w) (hm w)) }
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
