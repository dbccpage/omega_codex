import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrderArithmetic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

theorem poly_ne_top (q : ℂ[X]) (hq : q ≠ 0) (s : ℂ) : analyticOrderAt (fun z => q.eval z) s ≠ ⊤ := by
  intro htop
  have h0 : ∀ᶠ z in 𝓝 s, q.eval z = 0 := analyticOrderAt_eq_top.1 htop
  have hfin : {w | q.eval w = 0}.Finite := by
    have := q.roots.toFinset.finite_toSet
    refine this.subset fun w hw => ?_
    simpa [Polynomial.mem_roots hq] using hw
  exact (infinite_of_mem_nhds s h0) hfin

theorem analyticOrderAt_mul_of_differentiable {F H : ℂ → ℂ} (hF : Differentiable ℂ F) (hH : Differentiable ℂ H) (s : ℂ) : analyticOrderAt (fun z => F z * H z) s = analyticOrderAt F s + analyticOrderAt H s :=
  analyticOrderAt_mul (hF.analyticAt s) (hH.analyticAt s)

theorem analyticOrderAt_eq_zero_of_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {s : ℂ} (h : F s ≠ 0) : analyticOrderAt F s = 0 := (hF.analyticAt s).analyticOrderAt_eq_zero.2 h

theorem arith (oq oq₂ x y u w : ℕ∞) (nA nC p : ℕ) (h2 : oq₂ ≠ ⊤) (E1 : oq + x + u = nA) (E2 : oq + w = nC) (E3 : oq₂ + y + w = u + oq₂) (hle : nA ≤ p + nC) : x + y ≤ p := by
  have f1 : oq + x + u ≠ ⊤ := by rw [E1]; exact ENat.coe_ne_top _
  have f2 : oq + w ≠ ⊤ := by rw [E2]; exact ENat.coe_ne_top _
  have hoq : oq ≠ ⊤ := fun h => f2 (by rw [h]; simp)
  have hw : w ≠ ⊤ := fun h => f2 (by rw [h]; simp)
  have hx : x ≠ ⊤ := fun h => f1 (by rw [h]; simp)
  have hu : u ≠ ⊤ := fun h => f1 (by rw [h]; simp)
  have hy : y ≠ ⊤ := fun h => by
    rw [h] at E3
    have : u + oq₂ ≠ ⊤ := by simp [hu, h2]
    exact this (by rw [← E3]; simp)
  lift oq to ℕ using hoq; lift oq₂ to ℕ using h2; lift x to ℕ using hx; lift y to ℕ using hy; lift u to ℕ using hu; lift w to ℕ using hw
  norm_cast at *
  omega

theorem main : ArchimedeanWhittakerIntegrals.St_red → LocalZetaFunction.EigenformClassNonempty → ArchimedeanParameters.ArchimedeanListsOfTwist → ArchimedeanConverse.St_rat → ReducedGammaFactorZeros → ArchimedeanConverse.St_two → SymmetricListPoleCountBound → OddTwistGodementJacquetOrder := by
  intro hred hcl hilW hrat hof htwo hpc k _ _ _ _ A a T η κ f g τ L L₂ q l l' q₂ l₂ l₂' hAr hO hη ef hT hL hL₂ hR hR₂ hSy hp s
  have sd := GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR
  have eg : Eigen g := hT.mono fun v ⟨a, _, h⟩ => ⟨_, h⟩
  have dl := hR.2.1.1; have dl' := hR.2.2.1.1; have dl₂ := hR₂.2.1.1; have dl₂' := hR₂.2.2.1.1
  have zf := hof k A f τ L q l l' ef hL hR
  have zg := hof k A g τ L₂ q₂ l₂ l₂' eg hL₂ hR₂
  rw [analyticOrderAt_mul_of_differentiable dl dl₂]
  rcases le_total (1 / 2) s.re with hs | hs
  · rw [analyticOrderAt_eq_zero_of_ne_zero dl (zf.1 s hs), analyticOrderAt_eq_zero_of_ne_zero dl₂ (zg.1 s hs)]; simp
  · have hTf : ∀ᶠ v in cofinite, v ∉ T := T.finite_toSet.compl_mem_cofinite
    have hL1 : IsArchimedeanParameterList volume A g fun w => (L w).map fun y => y + ((1 : ℤ), (0 : ℂ)) :=
      hilW k ℝ (k →+* ℂ) A volume f g η L (fun _ => (1, 0)) sd hL hη (by
        filter_upwards [hT, hTf] with v ⟨b, h1, h2⟩ hv
        exact ⟨b, κ v, h1, hO.1 v hv, h2⟩)
    obtain ⟨v, hv⟩ := hcl k g eg
    have hr := hrat ℝ volume sd g.n _ (jA A τ) v (L₂ τ) ((L τ).map fun y => y + ((1 : ℤ), (0 : ℂ))) hv.1.ne (hL₂.2 v hv τ).1 (hL1.2 v hv τ).1
    obtain ⟨q₁, l₁, l₁', r1, r2, r3, r4, r5⟩ := hred ℝ ((L τ : Multiset CharacterEntry).map (· + ((1 : ℤ), (0 : ℂ))))
    have hcoe : (((L τ).map fun y => y + ((1 : ℤ), (0 : ℂ)) : List CharacterEntry) : Multiset CharacterEntry) = (L τ : Multiset CharacterEntry).map (· + ((1 : ℤ), (0 : ℂ))) := (Multiset.map_coe _ _).symm
    rw [hcoe] at hr
    set L1 : Multiset CharacterEntry := (L τ : Multiset CharacterEntry).map (· + ((1 : ℤ), (0 : ℂ))) with hL1d
    have dq : Differentiable ℂ fun z => q.eval z := q.differentiable
    have dq₂ : Differentiable ℂ fun z => q₂.eval z := q₂.differentiable
    have dq₁ : Differentiable ℂ fun z => q₁.eval z := q₁.differentiable
    have eL : pL ℝ (L τ : Multiset CharacterEntry) = fun z => q.eval z * l z := funext fun z => (hR.2.2.2.1 z).1
    have eR : reducedGammaFactorProd ℝ (L τ : Multiset CharacterEntry) = fun z => q.eval z * l' z := funext fun z => (hR.2.2.2.1 z).2
    have eL₂ : pL ℝ (L₂ τ : Multiset CharacterEntry) = fun z => q₂.eval z * l₂ z := funext fun z => (hR₂.2.2.2.1 z).1
    have eR₂ : reducedGammaFactorProd ℝ (L₂ τ : Multiset CharacterEntry) = fun z => q₂.eval z * l₂' z := funext fun z => (hR₂.2.2.2.1 z).2
    have eL₁ : pL ℝ L1 = fun z => q₁.eval z * l₁ z := funext fun z => (r4 z).1
    have eR₁ : reducedGammaFactorProd ℝ L1 = fun z => q₁.eval z * l₁' z := funext fun z => (r4 z).2
    have dL : Differentiable ℂ (pL ℝ (L τ : Multiset CharacterEntry)) := eL ▸ dq.mul dl
    have dR : Differentiable ℂ (reducedGammaFactorProd ℝ (L τ : Multiset CharacterEntry)) := eR ▸ dq.mul dl'
    have dL₂ : Differentiable ℂ (pL ℝ (L₂ τ : Multiset CharacterEntry)) := eL₂ ▸ dq₂.mul dl₂
    have dR₂ : Differentiable ℂ (reducedGammaFactorProd ℝ (L₂ τ : Multiset CharacterEntry)) := eR₂ ▸ dq₂.mul dl₂'
    have dL₁ : Differentiable ℂ (pL ℝ L1) := eL₁ ▸ dq₁.mul r2.1
    have dR₁ : Differentiable ℂ (reducedGammaFactorProd ℝ L1) := eR₁ ▸ dq₁.mul r3.1
    have oL : analyticOrderAt (pL ℝ (L τ : Multiset CharacterEntry)) s = analyticOrderAt (fun z => q.eval z) s + analyticOrderAt l s := by rw [eL]; exact analyticOrderAt_mul_of_differentiable dq dl s
    have oR : analyticOrderAt (reducedGammaFactorProd ℝ (L τ : Multiset CharacterEntry)) s = analyticOrderAt (fun z => q.eval z) s := by rw [eR, analyticOrderAt_mul_of_differentiable dq dl' s, analyticOrderAt_eq_zero_of_ne_zero dl' (zf.2 s hs), add_zero]
    have oL₂ : analyticOrderAt (pL ℝ (L₂ τ : Multiset CharacterEntry)) s = analyticOrderAt (fun z => q₂.eval z) s + analyticOrderAt l₂ s := by rw [eL₂]; exact analyticOrderAt_mul_of_differentiable dq₂ dl₂ s
    have oR₂ : analyticOrderAt (reducedGammaFactorProd ℝ (L₂ τ : Multiset CharacterEntry)) s = analyticOrderAt (fun z => q₂.eval z) s := by rw [eR₂, analyticOrderAt_mul_of_differentiable dq₂ dl₂' s, analyticOrderAt_eq_zero_of_ne_zero dl₂' (zg.2 s hs), add_zero]
    have E1 := (htwo (L τ : Multiset CharacterEntry) s).1
    have E2 := (htwo (L τ : Multiset CharacterEntry) s).2
    rw [analyticOrderAt_mul_of_differentiable dL dL₁ s, oL] at E1
    rw [analyticOrderAt_mul_of_differentiable dR dR₁ s, oR] at E2
    have E3 : analyticOrderAt (fun z => pL ℝ (L₂ τ : Multiset CharacterEntry) z * reducedGammaFactorProd ℝ L1 z) s = analyticOrderAt (fun z => pL ℝ L1 z * reducedGammaFactorProd ℝ (L₂ τ : Multiset CharacterEntry) z) s := by
      congr 1; funext z; exact hr z
    rw [analyticOrderAt_mul_of_differentiable dL₂ dR₁ s, analyticOrderAt_mul_of_differentiable dL₁ dR₂ s, oL₂, oR₂] at E3
    have hle := hpc a s hSy
    rw [hp] at hle
    exact arith _ _ _ _ _ _ _ _ _ (poly_ne_top q₂ hR₂.1 s) E1 E2 E3 hle

end GeneralLinearForms.Proofs₂.PoleOrderArithmetic
