import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.CyclotomicCharacter
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.Weights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.CrossedProductReduction

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem split_hypotheses_of_cusp_section_atEveryPrime : AbsoluteGrothendieck.CrossedProductExtension.CuspSectionGivesSplitCaseAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hΓ hπ hsurj hP hMS hME hWE hNS hSp
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨G3, s0, y0, hG3, hs0c, hs0, hy1, ⟨c, t0, hyt⟩, hnorm⟩ := hSp
  let s : G3 →* E := (MulAut.conj ((t0 : E)⁻¹)).toMonoidHom.comp s0
  have hsv : ∀ σ, s σ = (t0 : E)⁻¹ * s0 σ * (t0 : E) := fun σ => by
    show (t0 : E)⁻¹ * s0 σ * ((t0 : E)⁻¹)⁻¹ = _
    rw [inv_inv]
  have hsc : Continuous s := by
    have : (s : G3 → E) = fun σ => (t0 : E)⁻¹ * s0 σ * (t0 : E) := funext hsv
    rw [this]
    exact (continuous_const.mul hs0c).mul continuous_const
  have hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ := by
    intro σ
    have ht : π (t0 : E) = 1 := t0.2
    rw [hsv, map_mul, map_mul, map_inv, ht, inv_one, one_mul, mul_one]
    exact hs0 σ
  let ρ3 : G3 →* MulAut π.ker := MulAut.conjNormal.comp s
  have hρ3 : ∀ σ (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹ :=
    fun σ v => MulAut.conjNormal_apply _ _
  let ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker := ρ3.comp (inertiaInclusion p G3)
  have hO : isInertiaSectionConjugation p π G3 ρ :=
    ⟨s.comp (inertiaInclusion p G3), hsc.comp (continuous_subgroupInclusion p G3), fun τ => hs _, fun τ v => MulAut.conjNormal_apply _ _⟩
  obtain ⟨hM, hW⟩ := inertiaSection_markedGaloisHypotheses_weights_zero_one_atEveryPrime p hp π G3 hG3 hπ hP hMS hME hWE ρ hO
  obtain ⟨u, hu, hu1, hconj⟩ := hME c
  have hsx : ∀ σ : G3, s σ * (x c : E) * (s σ)⁻¹ =
      (u (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) : E) := by
    intro σ
    obtain ⟨t1, ht1⟩ := hconj (s σ)
    rw [hs σ] at ht1
    have hw : u (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) ∈ Cyc (x c) := by
      rw [← hu1]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p u hu _
    refine conj_cusp_eq_of_normalizes_atEveryPrime p hp π hP hMS c (s σ) _ t1 ht1 hw (t0⁻¹ * y0 * t0) ?_ ?_ ?_
    · intro h
      apply hy1
      have e : y0 = t0 * (t0⁻¹ * y0 * t0) * t0⁻¹ := by group
      rw [e, h]
      group
    · exact (AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc t0 (x c) y0).1 hyt
    · obtain ⟨y', hy', hye⟩ := hnorm σ
      have hye' : (y' : E) = s0 σ * (y0 : E) * (s0 σ)⁻¹ := hye
      refine ⟨t0⁻¹ * y' * t0, ?_, ?_⟩
      · have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ t0⁻¹ hy'
        simpa using this
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [hye', hsv]
        group
  have hAt : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c) :=
    ⟨u, hu, hu1, fun τ => Subtype.ext ((hρ3 _ _).trans (hsx _))⟩
  refine ⟨G3, s, ρ3, hG3, hsc, hs, hρ3, ?_⟩
  exact AbsoluteGrothendieck.ProPCurveIsomorphisms.localTheoremPositiveCusps_holds_atEveryPrime p G3 (InertiaOfOpenSubgroup p G3) π.ker ρ3 ρ g n α β x c hM hW
    (Ext_conj_section p π G3 hG3 s hsc hs x hME)
    (HT1_conj_section p π G3 hG3 s hsc hs hWE) hAt (NS1_conj_section p π hπ G3 hG3 s hs x hNS)

theorem splitCaseReduction_holds_atEveryPrime : AbsoluteGrothendieck.CrossedProductExtension.CuspSectionReductionAtEveryPrime p := crossedProductReduction_holds_atEveryPrime p

end

end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
