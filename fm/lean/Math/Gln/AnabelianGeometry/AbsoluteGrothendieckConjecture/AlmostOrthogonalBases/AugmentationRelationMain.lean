import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AugmentationRelation.ClassSumsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AugmentationRelation.RelationOnClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation MvPowerSeries

theorem relationLinearTermBound_holds : relationLinearTermBound := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hB hDec r
  classical
  obtain ⟨n0, hn0⟩ := hB.hnorm.T_sub
  have hfin : S.finOverF' S.F' :=
    ⟨{1}, fun x _ => ⟨fun _ => x, fun _ => by assumption, by simp⟩⟩
  obtain ⟨CF, hCF⟩ := hDec hB.hnorm hB.tmono S.F' S.F'_closed le_rfl hfin
  refine ⟨(p : ℝ) ^ n0 * max CF 0, ?_⟩
  intro n hTn g s φ hφ hrel j
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hnf := fun i => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.nf_sum S (le_refl S.F') n (φ i) s (fun a ha => hφ i a ha)
  choose s' u hu hd heq using hnf
  set f : Fin r → S.Ainf := fun i => ∑ a ∈ s, S.mono a (φ i a) with hf
  set sup := ⨆ i, S.snorm (f i) with hsup
  have hsup0 : 0 ≤ sup := Real.iSup_nonneg fun i => snorm_nonneg S _
  set M := max CF 0 * sup with hM
  have hM0 : 0 ≤ M := mul_nonneg (le_max_right _ _) hsup0
  have hcoef : ∀ i, ∀ x ∈ s' i, ‖constantCoeff (u i x)‖ ≤ M := by
    intro i x hx
    have h1 := norm_constantCoeff_le_gauss S (hu i x hx).2
    have h2 := hCF n hTn (s' i) (u i) (hu i) (hd i) x hx
    rw [← heq i] at h2
    have h3 : S.snorm (f i) ≤ sup :=
      le_ciSup (f := fun i => S.snorm (f i)) (Set.finite_range _).bddAbove i
    calc ‖constantCoeff (u i x)‖ ≤ CF * S.snorm (f i) := h1.trans h2
      _ ≤ max CF 0 * S.snorm (f i) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (snorm_nonneg S _)
      _ ≤ M := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
  set γ : Fin r → padicRationalSpace p S.h := fun i => ((p : ℚ_[p]) ^ n)⁻¹ • fun j => (g i j : ℚ_[p]) with hγ
  have hγn : ∀ i, γ i ∈ S.lat n := by
    intro i k
    simp only [hγ, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p,
      inv_pow, inv_inv]
    exact mul_le_of_le_one_right (by positivity) (g i k).2
  let U : Finset ((Σ _ : Fin r, padicRationalSpace p S.h) × Bool) :=
    (Finset.univ.sigma s') ×ˢ Finset.univ
  let bb : (Σ _ : Fin r, padicRationalSpace p S.h) × Bool → padicRationalSpace p S.h :=
    fun k => if k.2 then k.1.2 + γ k.1.1 else k.1.2
  let cc : (Σ _ : Fin r, padicRationalSpace p S.h) × Bool → Cp :=
    fun k => if k.2 then constantCoeff (u k.1.1 k.1.2) else -constantCoeff (u k.1.1 k.1.2)
  have hsumU : ∀ F : (Σ _ : Fin r, padicRationalSpace p S.h) × Bool → Cp,
      ∑ k ∈ U, F k = ∑ i, ∑ x ∈ s' i, (F (⟨i, x⟩, true) + F (⟨i, x⟩, false)) := by
    intro F
    rw [Finset.sum_product, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool]
  have hbU : ∀ k ∈ U, bb k ∈ S.lat n := by
    intro k hk
    obtain ⟨⟨i, x⟩, t⟩ := k
    have hx : x ∈ s' i := (Finset.mem_sigma.1 (Finset.mem_product.1 hk).1).2
    cases t
    · exact (hu i x hx).1
    · exact add_mem (hu i x hx).1 (hγn i)
  have hcU : ∀ k ∈ U, ‖cc k‖ ≤ M := by
    intro k hk
    obtain ⟨⟨i, x⟩, t⟩ := k
    have hx : x ∈ s' i := (Finset.mem_sigma.1 (Finset.mem_product.1 hk).1).2
    cases t
    · show ‖-constantCoeff (u i x)‖ ≤ M
      rw [norm_neg]
      exact hcoef i x hx
    · exact hcoef i x hx
  have h0 : ∀ x : padicRationalSpace p S.h, ∑ k ∈ U, (if bb k - x ∈ S.T then cc k else 0) = 0 := by
    intro x
    have hz := congrArg (classCoeff S x) hrel
    rw [map_zero] at hz
    have hexp : ∑ i, f i * (S.mono (γ i) 1 - 1) =
        ∑ i, ∑ b ∈ s' i, (S.mono (b + γ i) (u i b) - S.mono b (u i b)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf]
      simp only
      rw [heq i, sum_mono_mul_mono_sub_one]
    rw [show (∑ i, (∑ a ∈ s, S.mono a (φ i a)) *
        (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • fun j => (g i j : ℚ_[p])) 1 - 1)) =
        ∑ i, f i * (S.mono (γ i) 1 - 1) from rfl, hexp] at hz
    simp only [map_sum, map_sub, classCoeff_mono] at hz
    rw [hsumU]
    refine Eq.trans ?_ hz
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [bb, cc, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> simp
  have hval : ∑ k ∈ U, cc k * scaledCoord S n j (bb k) =
      ∑ i, (∑ a ∈ s, constantCoeff (φ i a)) * S.ι (g i j) := by
    rw [hsumU]
    refine Finset.sum_congr rfl fun i _ => ?_
    have haug : ∑ a ∈ s, constantCoeff (φ i a) = ∑ b ∈ s' i, constantCoeff (u i b) := by
      have := congrArg (augmentationHom S) (heq i)
      simpa only [map_sum, augmentationHom_mono] using this
    rw [haug, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [bb, cc, if_true, Bool.false_eq_true, if_false]
    rw [scaledCoord_int S n j (hu i b hb).1 (g i)]
    ring
  obtain ⟨m, hmn, hmn0, hTm⟩ : ∃ m, m ≤ n ∧ m ≤ n0 ∧ S.T ⊆ (S.lat m : Set (padicRationalSpace p S.h)) := by
    rcases le_total n0 n with h | h
    · exact ⟨n0, h, le_rfl, hn0⟩
    · exact ⟨n, le_rfl, h, hTn⟩
  have hkey := norm_sum_scaledCoord_le_of_classSums_key S U bb cc hmn hTm j hbU hM0 hcU h0
  rw [hval] at hkey
  refine hkey.trans ?_
  have heqp : ((p : ℝ) ^ (n - m))⁻¹ = (p : ℝ) ^ m * ((p : ℝ) ^ n)⁻¹ := by
    rw [← Nat.sub_add_cancel hmn, pow_add, Nat.add_sub_cancel]
    field_simp
  rw [heqp, hM]
  have hpm : (p : ℝ) ^ m ≤ (p : ℝ) ^ n0 := pow_le_pow_right₀ hp1 hmn0
  have hpn : 0 ≤ ((p : ℝ) ^ n)⁻¹ := by positivity
  calc (p : ℝ) ^ m * ((p : ℝ) ^ n)⁻¹ * (max CF 0 * sup)
      ≤ (p : ℝ) ^ n0 * ((p : ℝ) ^ n)⁻¹ * (max CF 0 * sup) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpm hpn)
          (mul_nonneg (le_max_right _ _) hsup0)
    _ = (p : ℝ) ^ n0 * max CF 0 * ((p : ℝ) ^ n)⁻¹ * sup := by ring

end AbsoluteGrothendieck.UniformSenBounds.Core
