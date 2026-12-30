import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricParameterUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : ShiftedImagesDivisorLemma → DivisorSupportSeparatedPoints → SymmetricRealParameterUniqueness := by
  intro hdv hdv2 a b ha hb hp hre
  have hρ : ∀ j : ℤ, j • (1 / 2 : ℂ) = 0 → j = 0 := by
    intro j hj
    rw [zsmul_eq_mul] at hj
    have : (j : ℂ) = 0 := by simpa using hj
    exact_mod_cast this
  have e1 : ∀ c : Multiset (ℤ × ℂ), c.map (fun x => x.2 + x.1 • (1 / 2 : ℂ)) = pR c := by
    intro c; unfold pR; refine Multiset.map_congr rfl fun x _ => ?_; rw [zsmul_eq_mul]; ring
  have e2 : ∀ c : Multiset (ℤ × ℂ), IsSignSymmetricList c → c.map (fun x => x.2 - x.1 • (1 / 2 : ℂ)) = pR c := by
    intro c hc
    conv_lhs => rw [← hc]
    rw [Multiset.map_map]; unfold pR; refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply, zsmul_eq_mul]; push_cast; ring
  obtain ⟨G, hG⟩ := hdv ℂ (1 / 2) a b hρ (by rw [e1, e1, hp]) (by rw [e2 a ha, e2 b hb, hp])
  have hG0 : G = 0 := by
    by_contra hne
    obtain ⟨x, y, hx, hy, hxy⟩ := hdv2 ℂ (1 / 2) Complex.reAddGroupHom G (by show (1 / 2 : ℂ).re = 1 / 2; norm_num) hne
    have mem : ∀ z, bx (1 / 2 : ℂ) G z ≠ 0 → z ∈ a + b := by
      intro z hz
      rw [← hG z] at hz
      by_contra hn
      rw [Multiset.mem_add, not_or] at hn
      rw [Multiset.count_eq_zero.2 hn.1, Multiset.count_eq_zero.2 hn.2] at hz
      simp at hz
    have h1 := hre x (mem x hx)
    have h2 := hre y (mem y hy)
    have hxy' : y.2.re + 1 ≤ x.2.re := hxy
    rw [abs_lt] at h1 h2
    linarith [h1.2, h2.1]
  ext z
  have := hG z
  rw [hG0] at this
  simp [bx] at this
  omega

end GeneralLinearForms.Proofs₂.SymmetricParameterUniqueness
