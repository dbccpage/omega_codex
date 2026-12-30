import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.WeakIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakFunctionalEquationTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.JacquetFunctionals

theorem shift_zero_smul {r : ℕ} (X : List CharacterEntry) (hX : X.length = r) (v : Fin r → ℂ) : auxiliaryItem₄ X ((0 : ℂ) • v) = X := by
  apply List.ext_getElem
  · simp [auxiliaryItem₄, hX]
  · intro i h1 h2
    simp [auxiliaryItem₄, List.getElem?_eq_getElem h2]

theorem abs_re_le_sum_abs_re (X : List CharacterEntry) : ∀ x ∈ X, |x.2.re| ≤ (X.map fun x => |x.2.re|).sum := by
  induction X with
  | nil => simp
  | cons y X ih =>
    intro x hx
    have hn : 0 ≤ (X.map fun x => |x.2.re|).sum := List.sum_nonneg (by intro a ha; obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
    rcases List.mem_cons.mp hx with rfl | hx
    · simp; exact hn
    · have := ih x hx; simp; linarith [abs_nonneg y.2.re]

theorem cone {r : ℕ} (X : List CharacterEntry) (hX : X.length = r) (z : ℂ) (hz : 2 * (X.map fun x => |x.2.re|).sum < z.re) :
    (auxiliaryItem₄ X (z • fun i : Fin r => -(i.val : ℂ))).Pairwise fun x y => y.2.re < x.2.re := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < X.length := by simpa [auxiliaryItem₄, hX] using hi
  have hj' : j < X.length := by simpa [auxiliaryItem₄, hX] using hj
  have b1 := abs_re_le_sum_abs_re X X[i] (List.getElem_mem hi')
  have b2 := abs_re_le_sum_abs_re X X[j] (List.getElem_mem hj')
  have hS : 0 ≤ (X.map fun x => |x.2.re|).sum := le_trans (abs_nonneg _) b1
  have hir : i < r := hX ▸ hi'
  have hjr : j < r := hX ▸ hj'
  simp only [auxiliaryItem₄, List.getElem_ofFn, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj', Pi.smul_apply, smul_eq_mul, add_re, mul_re, neg_re, natCast_re, neg_im, natCast_im, neg_zero, mul_zero, sub_zero]
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hz0 : 0 < z.re := by linarith
  have := abs_le.mp b1; have := abs_le.mp b2
  nlinarith

theorem main : JacquetFunctionals.St_flat → JacquetFunctionals.ExponentListShiftRules → TwistedKernelConvolution → TensorListIdentities → WeakRankinSelbergForDecreasing → WeakIdentityLeftSideInFamily → WeakIdentityRightSideInFamily → WeakRankinSelbergIdentity := by
  intro hflat _ hkcf htls hwkc hwkL hwkR 𝕜 _ _ _ μ hμ n r hr ν hν β X W hβ hX hW hG hr0 f hf k hk a
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hK : IsRapidDecayAtZeroAndInfinity (cvF μ (List.ofFn k)) := (hkcf 𝕜 μ hμ.1 r' β (fun _ => 0) k hk).1
  set v : Fin (r' + 1) → ℂ := fun i => -(i.val : ℂ) with hv
  obtain ⟨F, hF, hF0, hFm, -⟩ := hflat 𝕜 (r' + 1) X v f hf
  set K₀ := cvF μ (List.ofFn k) with hK0
  let Lf : ℂ → ℂ := fun z => UnipotentQuotientIntegral₄ μ ν fun h => archZetaIntegrand hr.le W (Wf μ (-1) (auxiliaryItem₄ X (z • v)) (F z)) 0 h * leftListKernel μ 0 K₀ (tl β (auxiliaryItem₄ X (z • v))) (a * dt h)
  let Rf : ℂ → ℂ := fun z => UnipotentQuotientIntegral₄ μ ν fun h => archDualZetaIntegrand μ W (Wf μ (-1) (auxiliaryItem₄ X (z • v)) (F z)) 0 h * rightListKernel μ 0 K₀ (tl β (auxiliaryItem₄ X (z • v))) (ArchimedeanWhittakerIntegrals.eps 𝕜 n ^ (r' + 1) * a * dt h)
  have dL : Differentiable ℂ Lf := hwkL 𝕜 μ hμ n (r' + 1) hr ν hν β X W v F K₀ a hX hW hF hFm hK
  have dR : Differentiable ℂ Rf := hwkR 𝕜 μ hμ n (r' + 1) hr ν hν β X W v F K₀ (ArchimedeanWhittakerIntegrals.eps 𝕜 n ^ (r' + 1) * a) hX hW hF hFm hK
  set e := characterSignPow 𝕜 n X with he
  have dD : Differentiable ℂ fun z => Lf z - e * Rf z := dL.sub (dR.const_mul e)
  set T : ℝ := 2 * (X.map fun x => |x.2.re|).sum with hT
  have far : ∀ z : ℂ, T < z.re → Lf z - e * Rf z = 0 := by
    intro z hz
    have hlen : (auxiliaryItem₄ X (z • v)).length = r' + 1 := by simp [auxiliaryItem₄]
    have := hwkc 𝕜 μ hμ n (r' + 1) hr ν hν β (auxiliaryItem₄ X (z • v)) W hβ hlen hW hG hr0 (cone X hX z hz) (F z) (hFm z) k hk a
    have hs : characterSignPow 𝕜 n (auxiliaryItem₄ X (z • v)) = e := (htls 𝕜 n (r' + 1) β X v z hX).2.2.2.2.1
    rw [hs] at this
    simp only [Lf, Rf]
    rw [this, sub_self]
  have hz : ∀ z, Lf z - e * Rf z = 0 := by
    have han : AnalyticOnNhd ℂ (fun z => Lf z - e * Rf z) Set.univ := fun z _ => dD.analyticAt z
    have hev : (fun z => Lf z - e * Rf z) =ᶠ[𝓝 ((T + 1 : ℝ) : ℂ)] 0 := by
      have ho : IsOpen {s : ℂ | T < s.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [ho.mem_nhds (show ((T + 1 : ℝ) : ℂ) ∈ {s : ℂ | T < s.re} by simp)] with z hz
      exact far z hz
    intro z
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ z)
  have h0 := hz 0
  simp only [Lf, Rf, shift_zero_smul X hX, hF0] at h0
  exact sub_eq_zero.mp h0

end GeneralLinearForms.Proofs₂.WeakFunctionalEquationTheorem
