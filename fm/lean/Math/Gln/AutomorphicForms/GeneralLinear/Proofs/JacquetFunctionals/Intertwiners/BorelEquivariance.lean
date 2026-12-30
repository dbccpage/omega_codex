import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootFunctional

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwinerBorelEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma getD_ofFn {m : ℕ} (f : Fin m → CharacterEntry) (i : Fin m) : (List.ofFn f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

lemma swapList_getD (p q : Fin n) (M : List CharacterEntry) (i : Fin n) : (swL n p q M).getD i 0 = M.getD (Equiv.swap p q i) 0 := by
  unfold swL; rw [getD_ofFn]

lemma differentiable_archimedeanChar_exponent (a : ℤ) (b w : ℂ) (t : 𝕜ˣ) : Differentiable ℂ fun s : ℂ => ArchimedeanWhittaker.ch (a, b + s * w) t := by
  unfold ArchimedeanWhittaker.ch
  have h1 : Differentiable ℂ fun s : ℂ => (b + s * w) * ((Real.log (md t.val) : ℝ) : ℂ) :=
    ((differentiable_const b).add (differentiable_id.mul (differentiable_const w))).mul (differentiable_const _)
  exact h1.cexp.const_mul ((cc t.val / (‖t.val‖ : ℂ)) ^ a)

theorem main : InducedSpaceStability → ExponentListShiftRules → St_flat → JacquetFunctionals.St_hs → SimpleRootFunctionalEntire → SimpleRootIntertwiningIntegral → IntertwiningIntegralBorelLaw → SimpleRootFunctionalBorelLaw := by
  intro hk1d hlst hflat hhs hellh hell1 hbt1 𝕜 _ _ _ μ n c p q ρ hSD hpq hρ L ℓ hℓ f hf y t hy
  have hne : p ≠ q := fun e => by subst e; omega
  set v : Fin n → ℂ := Pi.single p 1 with hv
  obtain ⟨F, hHS, hF0, hFII, -⟩ := hflat 𝕜 n L v f hf
  set b := y * dg t with hb
  have hHSb : HS fun s x => F s (x * b) := (hhs 𝕜 n F F (fun _ => 0) hHS hHS (differentiable_const _)).2.2.2.1 b
  have hborelTranslateMem : ∀ s, (fun x => F s (x * b)) ∈ NormalisedPrincipalSeries (n := n) (auxiliaryItem₄ L (s • v)) := fun s => (hk1d 𝕜 n _ (F s) (F s) (hFII s) (hFII s)).2.2.2.2 b
  have hget : ∀ (s : ℂ) (j : Fin n), (auxiliaryItem₄ L (s • v)).getD j 0 = ((L.getD j 0).1, (L.getD j 0).2 + s * v j) := fun s j => by
    have := (hlst n L (s • v) 0 0 0).2.1 j
    simpa using this
  set χi : ℤ := (L.getD p 0 - L.getD q 0).1 with hχi
  set χz : ℂ := (L.getD p 0 - L.getD q 0).2 with hχz
  have hχ : ∀ s : ℂ, (auxiliaryItem₄ L (s • v)).getD p 0 - (auxiliaryItem₄ L (s • v)).getD q 0 = (χi, χz + s * 1) := by
    intro s
    rw [hget, hget]
    refine Prod.ext rfl ?_
    show (L.getD p 0).2 + s * v p - ((L.getD q 0).2 + s * v q) = (L.getD p 0).2 - (L.getD q 0).2 + s * 1
    simp [hv, hne.symm]; ring
  set κ : ℂ → ℂ := fun s => ∏ i : Fin n, ArchimedeanWhittaker.ch ((swL n p q (auxiliaryItem₄ L (s • v))).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) with hκ
  have hκd : Differentiable ℂ κ := by
    simp only [hκ, swapList_getD, hget]
    exact Differentiable.fun_finsetProd fun i _ => (differentiable_archimedeanChar_exponent _ _ _ _).mul (differentiable_const _)
  set φ : ℂ → ℂ := fun s => Ell μ p q ρ (χi, χz + s * 1) (fun x => F s (x * b)) - κ s * Ell μ p q ρ (χi, χz + s * 1) (F s) with hφ
  have he := hellh 𝕜 μ n c p q ρ hSD hpq hρ L v
  have hd : Differentiable ℂ φ := (he _ hHSb hborelTranslateMem χi χz 1).sub (hκd.mul (he F hHS hFII χi χz 1))
  have hfar : ∀ s : ℂ, -χz.re < s.re → φ s = 0 := by
    intro s hs
    have hpos : 0 < ((auxiliaryItem₄ L (s • v)).getD p 0 - (auxiliaryItem₄ L (s • v)).getD q 0).2.re := by
      rw [hχ]
      show 0 < (χz + s * 1).re
      simp; linarith
    have a1 := (hell1 𝕜 μ n c p q ρ hSD hpq hρ _ hpos _ (hborelTranslateMem s)).2
    have a2 := (hell1 𝕜 μ n c p q ρ hSD hpq hρ _ hpos _ (hFII s)).2
    have a3 := hbt1 𝕜 μ n c p q hSD hpq _ hpos _ (hFII s) y t hy
    rw [hχ] at a1 a2
    simp only [hφ]
    rw [a1, a2, a3]
    simp only [hκ]
    ring
  have hA : AnalyticOnNhd ℂ φ Set.univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hA0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun _ _ => analyticAt_const
  have hev : φ =ᶠ[𝓝 ((-χz.re + 1 : ℝ) : ℂ)] fun _ => 0 := by
    have hO : IsOpen {s : ℂ | -χz.re < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (by simp : ((-χz.re + 1 : ℝ) : ℂ) ∈ {s : ℂ | -χz.re < s.re})] with s hs
    exact hfar s hs
  have h0 := hA.eqOn_of_preconnected_of_eventuallyEq hA0 isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ (0 : ℂ))
  simp only [hφ, hF0, zero_mul, add_zero] at h0
  have hκ0 : κ 0 = ∏ i : Fin n, ArchimedeanWhittaker.ch ((swL n p q L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) := by
    simp only [hκ, swapList_getD, hget, zero_mul, add_zero]
  rw [hκ0] at h0
  have e1 : (χi, χz) = L.getD p 0 - L.getD q 0 := rfl
  rw [e1] at h0
  rw [hℓ _ ((hk1d 𝕜 n L f f hf hf).2.2.2.2 b).1, hℓ f hf.1]
  exact sub_eq_zero.mp h0

end GeneralLinearForms.Proofs₂.IntertwinerBorelEquivariance
