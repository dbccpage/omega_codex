import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.InducedSectionStability
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RankinSelbergTheory (G)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

theorem logAbsDet_one₄ (hB : IsobaricSumTheory.Bas) (n : ℕ) : IsobaricSumTheory.LogAbsDet (1 : G K n) = 0 := by
  have h := (hB K n).2.1 1 1
  rw [mul_one] at h
  linarith

theorem sum_single (hB : IsobaricSumTheory.Bas) (c : Fin r → ℝ) (i : Fin r) (h : G K (m i)) :
    ∑ j, c j * IsobaricSumTheory.LogAbsDet ((Pi.mulSingle i h : ∀ j, G K (m j)) j) = c i * IsobaricSumTheory.LogAbsDet h := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, logAbsDet_one₄ hB, mul_zero]
  · simp

theorem hf_lev (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i) {Hf : G K (∑ i, m i) → Fin r → ℝ}
    (hH : IsobaricSumTheory.IsIwasawaLogHeight m Hf) (s : ∀ i, G K (m i)) (g : G K (∑ i, m i)) (j : Fin r) :
    Hf (IsobaricSumTheory.adelicBlockDiagonal s * g) j = Hf g j + IsobaricSumTheory.LogAbsDet (s j) := by
  have hl := hL hB K r m hm
  obtain ⟨p, y, k, hk, hp, rfl⟩ := hl.2.2.2.2.2.2.2.2.1 g
  have h1 := hl.2.2.2.2.1 _ _ _ _ (hl.1 s) hp
  rw [← mul_assoc, hH.2 _ _ k hk h1, hH.2 _ _ k hk hp]
  simp only [Pi.mul_apply]
  rw [(hB K (m j)).2.1]
  ring

theorem hf_unip (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i) {Hf : G K (∑ i, m i) → Fin r → ℝ}
    (hH : IsobaricSumTheory.IsIwasawaLogHeight m Hf) (u : G K (∑ i, m i)) (hu : HasAdelicLeviComponent u (1 : ∀ i, G K (m i))) (g : G K (∑ i, m i)) :
    Hf (u * g) = Hf g := by
  have hl := hL hB K r m hm
  obtain ⟨p, y, k, hk, hp, rfl⟩ := hl.2.2.2.2.2.2.2.2.1 g
  have h1 := hl.2.2.2.2.1 _ _ _ _ hu hp
  rw [← mul_assoc, hH.2 _ _ k hk h1, hH.2 _ _ k hk hp, one_mul]

theorem tw_mem (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))}
    {Hf : G K (∑ i, m i) → Fin r → ℝ} (hH : IsobaricSumTheory.IsIwasawaLogHeight m Hf) {t : ℂ} {f : Fa K (∑ i, m i)}
    (hf : IsobaricSumTheory.IsContinuousInducedSection π t f) (t' : ℂ) : IsobaricSumTheory.IsContinuousInducedSection π (t + t') (IsobaricSumTheory.twH Hf t' f) := by
  obtain ⟨hc, hu, hi⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · unfold IsobaricSumTheory.twH
    have h0 : Continuous fun g => ∑ i, rho m i * Hf g i :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hH.1)
    have h1 : Continuous fun g => exp (t' * ((∑ i, rho m i * Hf g i : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h0))
    exact h1.fun_mul hc
  · intro u h1 g
    simp only [IsobaricSumTheory.twH]
    rw [hf_unip hB hL hm hH u h1, hu u h1]
  · intro i g
    have key := Submodule.smul_mem (π i).1 (exp (t' * ((∑ j, rho m j * Hf g j : ℝ) : ℂ))) (hi i g)
    convert key using 1
    funext h
    simp only [IsobaricSumTheory.twH, Pi.smul_apply, smul_eq_mul]
    have hs : (∑ j, rho m j * Hf (IsobaricSumTheory.adelicBlockDiagonal (Pi.mulSingle i h) * g) j) =
        (∑ j, rho m j * Hf g j) + rho m i * IsobaricSumTheory.LogAbsDet h := by
      rw [← sum_single hB (rho m) i h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf_lev hB hL hm hH]
      ring
    rw [hs, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem bd_lev (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i) {Hf : G K (∑ i, m i) → Fin r → ℝ}
    (hH : IsobaricSumTheory.IsIwasawaLogHeight m Hf) {f : Fa K (∑ i, m i)} {c : Fin r → ℝ} {Cf : ℝ}
    (hf : ∀ p y, ∀ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y → ‖f (p * k)‖ ≤ Cf * Real.exp (∑ i, c i * IsobaricSumTheory.LogAbsDet (y i)))
    (i : Fin r) (h : G K (m i)) (g : G K (∑ i, m i)) :
    ‖f (IsobaricSumTheory.adelicBlockDiagonal (Pi.mulSingle i h) * g)‖ ≤ Cf * Real.exp ((∑ j, c j * Hf g j) + c i * IsobaricSumTheory.LogAbsDet h) := by
  have hl := hL hB K r m hm
  obtain ⟨p, y, k, hk, hp, rfl⟩ := hl.2.2.2.2.2.2.2.2.1 g
  have h1 := hl.2.2.2.2.1 _ _ _ _ (hl.1 (Pi.mulSingle i h)) hp
  have h2 := hf _ _ k hk h1
  rw [← mul_assoc]
  refine h2.trans_eq ?_
  rw [hH.2 _ _ k hk hp, ← sum_single hB c i h, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply]
  rw [(hB K (m j)).2.1]
  ring

theorem act_mem (hB : IsobaricSumTheory.Bas) (hO : IsobaricSumTheory.OpAlg) (hL : IsobaricSumTheory.Lev) (hI : IsobaricSumTheory.CuspidalIntegralClosure) (hm : ∀ i, 0 < m i)
    {π : ∀ i, Cusp K (Fin (m i))} {Hf : G K (∑ i, m i) → Fin r → ℝ} (hH : IsobaricSumTheory.IsIwasawaLogHeight m Hf) {t : ℂ}
    {f : Fa K (∑ i, m i)} (hf : IsobaricSumTheory.IsContinuousInducedSection π t f) (x : Fin r → ℝ) (hx : ∀ i, IsobaricSumTheory.HasSplitExponentRealPart (π i) (x i))
    (hb : IsobaricSumTheory.BdW (fun i => x i + (1 + t.re) * rho m i) f) (o : IsobaricSumTheory.Oper (G K (∑ i, m i))) :
    IsobaricSumTheory.IsContinuousInducedSection π t (o.act f) := by
  obtain ⟨hc, hu, hi⟩ := hf
  let _ := o.ms
  have := o.sf
  have hl := hL hB K r m hm
  have hoc : Continuous (o.act f) := (((hO K _).2.2.1 o f).2.1) hc
  refine ⟨hoc, ?_, ?_⟩
  · intro u h1 g
    simp only [IsobaricSumTheory.Oper.act, mul_assoc]
    simp only [hu u h1]
  · intro i g
    obtain ⟨Cf, hCf⟩ := hb
    set c : Fin r → ℝ := fun i => x i + (1 + t.re) * rho m i with hcdef
    have hcont : Continuous fun w => Real.exp (∑ j, c j * Hf (g * w) j) := by
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
      exact (continuous_apply j).comp (hH.1.comp (continuous_const.mul continuous_id))
    obtain ⟨B, hBd⟩ := o.cpt.exists_bound_of_continuousOn hcont.continuousOn
    let Φ : o.Z → Fa K (m i) := fun z h =>
      exp (-((1 + t) * rho m i * IsobaricSumTheory.LogAbsDet h)) * f (IsobaricSumTheory.adelicBlockDiagonal (Pi.mulSingle i h) * (g * o.j z))
    have hms : Continuous fun h : G K (m i) => (Pi.mulSingle i h : ∀ j, G K (m j)) := by
      refine continuous_pi fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Pi.mulSingle_eq_same]
        exact continuous_id
      · simp only [Pi.mulSingle_eq_of_ne hj]
        exact continuous_const
    have hsv : Continuous fun h : G K (m i) => IsobaricSumTheory.adelicBlockDiagonal (Pi.mulSingle i h : ∀ j, G K (m j)) :=
      hl.2.2.2.1.comp hms
    have hld : Continuous (IsobaricSumTheory.LogAbsDet : G K (m i) → ℝ) := (hB K (m i)).1
    have hE : Continuous fun h : G K (m i) => exp (-((1 + t) * rho m i * IsobaricSumTheory.LogAbsDet h)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp hld)).neg)
    have hmeas : Measurable (Function.uncurry Φ) := by
      have h1 : Measurable fun p : o.Z × G K (m i) => IsobaricSumTheory.adelicBlockDiagonal (Pi.mulSingle i p.2 : ∀ j, G K (m j)) * (g * o.j p.1) :=
        (hsv.measurable.comp measurable_snd).fun_mul ((o.mj.const_mul g).comp measurable_fst)
      exact (hE.measurable.comp measurable_snd).fun_mul (hc.measurable.comp h1)
    have hint := hI hB K (m i) (hm i) (π i) (x i) (hx i) o.Z o.ν o.a Φ (|Cf| * B) o.ma o.int hmeas ?_ ?_
    · convert hint using 1
      funext h
      simp only [IsobaricSumTheory.Oper.act, Φ]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [mul_assoc]
      ring
    · intro z hz
      refine ⟨?_, fun h => ?_⟩
      · exact hi i (g * o.j z)
      · have h1 := bd_lev hB hL hm hH hCf i h (g * o.j z)
        have h2 := hBd _ (o.supp z hz)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h2
        simp only [Φ]
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((1 + t) * rho m i * IsobaricSumTheory.LogAbsDet h)).re = -((1 + t.re) * rho m i * IsobaricSumTheory.LogAbsDet h) := by
          simp [Complex.mul_re]
        rw [hre]
        have h3 : Real.exp (-((1 + t.re) * rho m i * IsobaricSumTheory.LogAbsDet h)) *
            (Cf * Real.exp ((∑ j, c j * Hf (g * o.j z) j) + c i * IsobaricSumTheory.LogAbsDet h)) =
            Cf * Real.exp (∑ j, c j * Hf (g * o.j z) j) * Real.exp (x i * IsobaricSumTheory.LogAbsDet h) := by
          have hci : c i = x i + (1 + t.re) * rho m i := rfl
          rw [mul_left_comm, ← Real.exp_add, mul_assoc Cf, ← Real.exp_add, hci]
          congr 2
          ring
        calc _ ≤ Real.exp (-((1 + t.re) * rho m i * IsobaricSumTheory.LogAbsDet h)) *
              (Cf * Real.exp ((∑ j, c j * Hf (g * o.j z) j) + c i * IsobaricSumTheory.LogAbsDet h)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = _ := h3
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            calc Cf * Real.exp (∑ j, c j * Hf (g * o.j z) j)
                ≤ |Cf| * Real.exp (∑ j, c j * Hf (g * o.j z) j) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
              _ ≤ |Cf| * B := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · have h0 : Continuous fun h : G K (m i) => exp (-((1 + t) * rho m i * IsobaricSumTheory.LogAbsDet h)) *
          o.act f (IsobaricSumTheory.adelicBlockDiagonal (Pi.mulSingle i h : ∀ j, G K (m j)) * g) :=
        hE.fun_mul (hoc.comp (hsv.fun_mul continuous_const))
      convert h0 using 2 with h
      simp only [IsobaricSumTheory.Oper.act, Φ]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [mul_assoc]
      ring

end IsobaricSumTheory.InducedSectionStability

namespace IsobaricSumTheory
theorem height_twist_preserves_sections : IsobaricSumTheory.InducedSectionStabilityOfInputs := by
  intro hB hO hL hI K _ _ r m π hm Hf hH t f hf
  exact ⟨fun t' => InducedSectionStability.tw_mem hB hL hm hH hf t',
    fun x hx hb o => InducedSectionStability.act_mem hB hO hL hI hm hH hf x hx hb o⟩
end IsobaricSumTheory
end
