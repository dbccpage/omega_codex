import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
section
open MeasureTheory Complex Filter Topology
noncomputable section
namespace IsobaricSumTheory.FlatSectionsContinuity

theorem diff_int {Z : Type} [MeasurableSpace Z] (ν : Measure Z) (a c f : Z → ℂ)
    (ha : Integrable a ν) (hc : AEStronglyMeasurable c ν) (hf : AEStronglyMeasurable f ν) (M B : ℝ)
    (hb : ∀ z, a z ≠ 0 → ‖c z‖ ≤ M ∧ ‖f z‖ ≤ B) :
    Differentiable ℂ fun t : ℂ => ∫ z, a z * (cexp (t * c z) * f z) ∂ν := by
  intro t₀
  set M' := max M 0
  set B' := max B 0
  have hb' : ∀ z, ∀ t : ℂ, ‖t‖ ≤ ‖t₀‖ + 1 →
      ‖a z * (cexp (t * c z) * f z)‖ ≤ ‖a z‖ * (Real.exp ((‖t₀‖ + 1) * M') * B') ∧
      ‖a z * (c z * cexp (t * c z) * f z)‖ ≤ ‖a z‖ * (M' * Real.exp ((‖t₀‖ + 1) * M') * B') := by
    intro z t ht
    by_cases h0 : a z = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := hb z h0
    have hc' : ‖c z‖ ≤ M' := h1.trans (le_max_left _ _)
    have hf' : ‖f z‖ ≤ B' := h2.trans (le_max_left _ _)
    have he : ‖cexp (t * c z)‖ ≤ Real.exp ((‖t₀‖ + 1) * M') := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      calc (t * c z).re ≤ ‖t * c z‖ := Complex.re_le_norm _
        _ = ‖t‖ * ‖c z‖ := norm_mul _ _
        _ ≤ (‖t₀‖ + 1) * M' := mul_le_mul ht hc' (norm_nonneg _) (by positivity)
    constructor
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul he hf' (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hc' he (norm_nonneg _) (le_max_right _ _)) hf'
        (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have hE : ∀ t : ℂ, AEStronglyMeasurable (fun z => cexp (t * c z)) ν := fun t =>
    Complex.continuous_exp.comp_aestronglyMeasurable (hc.const_mul t)
  have hmeas : ∀ t : ℂ, AEStronglyMeasurable (fun z => a z * (cexp (t * c z) * f z)) ν := fun t =>
    ha.aestronglyMeasurable.mul ((hE t).mul hf)
  have hball : Metric.ball t₀ 1 ∈ 𝓝 t₀ := Metric.ball_mem_nhds _ one_pos
  have hin : ∀ t ∈ Metric.ball t₀ 1, ‖t‖ ≤ ‖t₀‖ + 1 := fun t ht => by
    have h1 := norm_le_norm_add_norm_sub' t t₀
    rw [Metric.mem_ball, dist_eq_norm] at ht
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t z => a z * (cexp (t * c z) * f z)) (F' := fun t z => a z * (c z * cexp (t * c z) * f z))
    (bound := fun z => ‖a z‖ * (M' * Real.exp ((‖t₀‖ + 1) * M') * B')) hball (Eventually.of_forall hmeas)
    (Integrable.mono' (ha.norm.mul_const _) (hmeas t₀)
      (Eventually.of_forall fun z => (hb' z t₀ (by linarith [norm_nonneg t₀])).1))
    (ha.aestronglyMeasurable.mul ((hc.mul (hE t₀)).mul hf))
    (Eventually.of_forall fun z t ht => (hb' z t (hin t ht)).2) (ha.norm.mul_const _)
    (Eventually.of_forall fun z t ht => by
      have h := ((((hasDerivAt_id' t).mul_const (c z)).cexp).mul_const (f z)).const_mul (a z)
      exact h.congr_deriv (by ring))
  exact key.2.differentiableAt

theorem pts_inv {X : Type} {d : ℕ} (s : Vec d →ₗ[ℂ] (X → ℂ)) (hs : Function.Injective s) :
    ∃ (P : Finset X) (l : (P → ℂ) →ₗ[ℂ] Vec d), ∀ w, l (fun x => s w x.1) = w := by
  have : FiniteDimensional ℂ (LinearMap.range s) := LinearMap.finiteDimensional_range s
  obtain ⟨P, hP⟩ := UnitaryWhittaker.CuspidalAdmissibility.pts (LinearMap.range s)
  let ev : Vec d →ₗ[ℂ] (P → ℂ) :=
    { toFun := fun w x => s w x.1
      map_add' := fun w w' => by funext x; simp
      map_smul' := fun c w => by funext x; simp }
  have hk : LinearMap.ker ev = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    have h0 : s w = 0 := hP _ (LinearMap.mem_range_self s w) fun x hx => congrFun hw ⟨x, hx⟩
    exact hs (h0.trans (map_zero s).symm)
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective ev hk
  exact ⟨P, l, fun w => LinearMap.congr_fun hl w⟩

theorem diff_clm {d : ℕ} (A : ℂ → Vec d →L[ℂ] Vec d)
    (h : ∀ j, Differentiable ℂ fun t => A t (Pi.single j 1)) : Differentiable ℂ A := by
  have e : A = fun t => ∑ j, ContinuousLinearMap.smulRightL ℂ (Vec d) (Vec d)
      (ContinuousLinearMap.proj j) (A t (Pi.single j 1)) := by
    funext t
    ext1 w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Pi.single j (w j) = w j • (Pi.single j 1 : Vec d) := by
      ext k; by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [this, map_smul]
    rfl
  rw [e]
  exact Differentiable.fun_sum fun j _ =>
    (ContinuousLinearMap.smulRightL ℂ (Vec d) (Vec d) (ContinuousLinearMap.proj j)).differentiable.comp (h j)

end IsobaricSumTheory.FlatSectionsContinuity

end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace FlatSectionsContinuity
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {Hf : G K (∑ i, m i) → Fin r → ℝ}

theorem heightTwist_heightTwist (s t : ℂ) (f : Fa K (∑ i, m i)) : twH Hf s (twH Hf t f) = twH Hf (s + t) f := by
  funext g
  simp only [twH]
  rw [← mul_assoc, ← Complex.exp_add, add_mul]

theorem heightTwist_zero (f : Fa K (∑ i, m i)) : twH Hf 0 f = f := by
  funext g
  simp [twH]

theorem heightTwist_add (t : ℂ) (f f' : Fa K (∑ i, m i)) : twH Hf t (f + f') = twH Hf t f + twH Hf t f' := by
  funext g
  simp only [twH, Pi.add_apply]
  ring

theorem heightTwist_smul (t c : ℂ) (f : Fa K (∑ i, m i)) : twH Hf t (c • f) = c • twH Hf t f := by
  funext g
  simp only [twH, Pi.smul_apply, smul_eq_mul]
  ring

theorem invK (hH : IsIwasawaLogHeight m Hf) (hiwa : ∀ g : G K (∑ i, m i), ∃ p y, ∃ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y ∧ g = p * k)
    (g : G K (∑ i, m i)) (κ : G K (∑ i, m i)) (hκ : κ ∈ StandardMaximalCompactAdelic K _) : Hf (g * κ) = Hf g := by
  obtain ⟨p, y, k, hk, hpy, rfl⟩ := hiwa g
  rw [mul_assoc, hH.2 p y _ ((StandardMaximalCompactAdelic K _).mul_mem hk hκ) hpy, hH.2 p y k hk hpy]

theorem hasKTypesIn_twist {T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)}
    (hinv : ∀ g : G K (∑ i, m i), ∀ κ ∈ StandardMaximalCompactAdelic K _, Hf (g * κ) = Hf g) (t : ℂ) (f : Fa K (∑ i, m i))
    (hf : HasKTypesIn T f) : HasKTypesIn T (twH Hf t f) := by
  intro a
  have e : (fun κ : StandardMaximalCompactAdelic K (∑ i, m i) => twH Hf t f (a * κ.1)) =
      exp (t * ∑ i, (rho m i * Hf a i : ℝ)) • fun κ : StandardMaximalCompactAdelic K (∑ i, m i) => f (a * κ.1) := by
    funext κ
    simp only [twH, Pi.smul_apply, smul_eq_mul, hinv a κ.1 κ.2]
  rw [e]
  exact T.smul_mem _ (hf a)

theorem cont_tw (hH : IsIwasawaLogHeight m Hf) (t : ℂ) (f : Fa K (∑ i, m i)) (hf : Continuous f) :
    Continuous (twH Hf t f) := by
  unfold twH
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hH.1))))).mul hf

theorem weightBounded_heightTwist (hH : IsIwasawaLogHeight m Hf) (ex : Fin r → ℝ) (t : ℂ) (f : Fa K (∑ i, m i))
    (hf : BdW (fun i => ex i + rho m i) f) : BdW (fun i => ex i + (1 + t.re) * rho m i) (twH Hf t f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun p y k hk hpy => ?_⟩
  have h1 := hC p y k hk hpy
  have hre : (t * ∑ i, (rho m i * Hf (p * k) i : ℝ)).re = t.re * ∑ i, rho m i * LogAbsDet (y i) := by
    rw [hH.2 p y k hk hpy]
    exact Complex.re_mul_ofReal _ _
  have hs : ∑ i, (ex i + (1 + t.re) * rho m i) * LogAbsDet (y i) =
      ∑ i, (ex i + rho m i) * LogAbsDet (y i) + t.re * ∑ i, rho m i * LogAbsDet (y i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [twH]
  rw [norm_mul, Complex.norm_exp, hre, hs, Real.exp_add]
  calc Real.exp (t.re * ∑ i, rho m i * LogAbsDet (y i)) * ‖f (p * k)‖
      ≤ Real.exp (t.re * ∑ i, rho m i * LogAbsDet (y i)) * (C * Real.exp (∑ i, (ex i + rho m i) * LogAbsDet (y i))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C * (Real.exp (∑ i, (ex i + rho m i) * LogAbsDet (y i)) * Real.exp (t.re * ∑ i, rho m i * LogAbsDet (y i))) := by ring

end FlatSectionsContinuity

theorem flatSectionsContinuity_holds₂ : FlatSectionsContinuityOfInputs := by
  intro hB hO hL hBig hW hI K _ _ r m π hm T Hf d sec hT hH hS
  obtain ⟨hs, hinj, hran⟩ := hS
  obtain ⟨-, -, -, -, -, -, -, -, hiwa, -⟩ := hL hB K r m hm
  have hinv := FlatSectionsContinuity.invK hH hiwa
  obtain ⟨hOc, hOl, hOa, -⟩ := hO K (∑ i, m i)
  have h0 : ∀ w, IsContinuousInducedSection π 0 (sec 0 w) ∧ HasKTypesIn T (sec 0 w) := fun w => (hran _).1 ⟨w, rfl⟩
  have hc0 : ∀ w, Continuous (sec 0 w) := fun w => (h0 w).1.1
  have hct : ∀ t w, Continuous (sec t w) ∧ HasKTypesIn T (sec t w) := fun t w => by
    rw [hs t w]; exact ⟨FlatSectionsContinuity.cont_tw hH t _ (hc0 w), FlatSectionsContinuity.hasKTypesIn_twist hinv t _ (h0 w).2⟩
  have hback : ∀ t w, sec 0 w = twH Hf (-t) (sec t w) := fun t w => by
    rw [hs t w, FlatSectionsContinuity.heightTwist_heightTwist, neg_add_cancel, FlatSectionsContinuity.heightTwist_zero]
  refine ⟨hct, fun t w w' h => hinj (by rw [hback t w, hback t w', h]), fun o ho => ?_⟩
  choose ex hex using fun i => (hBig hB K (m i) (hm i) (π i)).1
  have hkey : ∀ t w, ∃ w', sec 0 w' = twH Hf (-t) (o.act (sec t w)) := by
    intro t w
    have hbd := ((hW K r m π hm T hT.fd).2 (sec 0 w) (h0 w).1 (h0 w).2).2 hT.cont ex hex
    have hI1 := (hI K r m π hm Hf hH 0 (sec 0 w) (h0 w).1).1 t
    rw [zero_add, ← hs t w] at hI1
    have hbt : BdW (fun i => ex i + (1 + t.re) * rho m i) (sec t w) := by
      rw [hs t w]; exact FlatSectionsContinuity.weightBounded_heightTwist hH ex t _ hbd
    have hIo := (hI K r m π hm Hf hH t (sec t w) hI1).2 ex hex hbt o
    have hIo' := (hI K r m π hm Hf hH t _ hIo).1 (-t)
    rw [add_neg_cancel] at hIo'
    exact (hran _).2 ⟨hIo', FlatSectionsContinuity.hasKTypesIn_twist hinv (-t) _ (ho _ (hct t w).1 (hct t w).2)⟩
  obtain ⟨P, l, hl⟩ := FlatSectionsContinuity.pts_inv (sec 0) hinj
  have hlin : ∀ t, ∀ w w', o.act (sec t (w + w')) = o.act (sec t w) + o.act (sec t w') := fun t w w' => by
    rw [map_add]; exact (hOa o _).2.2.2.1 _ (hOc _ (hct t w).1) (hOc _ (hct t w').1)
  have hsm : ∀ t (c : ℂ) w, o.act (sec t (c • w)) = c • o.act (sec t w) := fun t c w => by
    rw [map_smul]; exact (hOa o _).2.2.1 c
  let L : ℂ → Vec d →ₗ[ℂ] Vec d := fun t => l ∘ₗ
    { toFun := fun w (x : P) => twH Hf (-t) (o.act (sec t w)) x.1
      map_add' := fun w w' => by funext x; simp only [hlin, FlatSectionsContinuity.heightTwist_add, Pi.add_apply]
      map_smul' := fun c w => by
        funext x; simp only [hsm, FlatSectionsContinuity.heightTwist_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let A : ℂ → Vec d →L[ℂ] Vec d := fun t => LinearMap.toContinuousLinearMap (L t)
  have hA : ∀ t w, sec t (A t w) = o.act (sec t w) := by
    intro t w
    obtain ⟨w', hw'⟩ := hkey t w
    have e : A t w = w' := by
      show l (fun x : P => twH Hf (-t) (o.act (sec t w)) x.1) = w'
      rw [← hw']; exact hl w'
    rw [e, hs t w', hw', FlatSectionsContinuity.heightTwist_heightTwist, add_neg_cancel, FlatSectionsContinuity.heightTwist_zero]
  refine ⟨A, FlatSectionsContinuity.diff_clm A fun j => ?_, fun t w => (hA t w).symm⟩
  letI := o.ms
  have e1 : (fun t => A t (Pi.single j 1)) = fun t => LinearMap.toContinuousLinearMap l
      (fun x : P => twH Hf (-t) (o.act (sec t (Pi.single j 1))) x.1) := rfl
  rw [e1]
  refine (LinearMap.toContinuousLinearMap l).differentiable.comp (differentiable_pi.2 fun x => ?_)
  set e : Vec d := Pi.single j 1
  set g := x.1
  have hφc : IsBorelLocallyBounded (fun y : G K (∑ i, m i) => ((∑ i, rho m i * Hf (g * y) i : ℝ) : ℂ)) :=
    hOc _ (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_apply i).comp (hH.1.comp (continuous_const_mul g)))))
  have hφf : IsBorelLocallyBounded (fun y => sec 0 e (g * y)) :=
    (hOl (sec 0 e) (sec 0 e) 0 g (hOc _ (hc0 e)) (hOc _ (hc0 e))).2.2.2
  obtain ⟨bc, hbc⟩ := hφc.2 o.C o.cpt
  obtain ⟨bf, hbf⟩ := hφf.2 o.C o.cpt
  have hint := FlatSectionsContinuity.diff_int o.ν o.a (fun z => ((∑ i, rho m i * Hf (g * o.j z) i : ℝ) : ℂ))
    (fun z => sec 0 e (g * o.j z)) o.int (hφc.1.comp o.mj).aestronglyMeasurable
    (hφf.1.comp o.mj).aestronglyMeasurable bc bf (fun z hz => ⟨hbc _ (o.supp z hz), hbf _ (o.supp z hz)⟩)
  have e2 : (fun t => twH Hf (-t) (o.act (sec t e)) g) = fun t =>
      cexp (-t * ((∑ i, rho m i * Hf g i : ℝ) : ℂ)) * ∫ z, o.a z *
        (cexp (t * ((∑ i, rho m i * Hf (g * o.j z) i : ℝ) : ℂ)) * sec 0 e (g * o.j z)) ∂o.ν := by
    funext t
    simp only [twH]
    congr 1
    simp only [Oper.act]
    congr 1
    funext z
    rw [hs t e]
    rfl
  rw [e2]
  exact (by fun_prop : Differentiable ℂ fun t : ℂ => cexp (-t * ((∑ i, rho m i * Hf g i : ℝ) : ℂ))).mul hint

end IsobaricSumTheory

end
end
