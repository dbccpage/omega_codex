import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.InvolutionStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CommutingAutomorphism

theorem fnγ (hGv : GenericValuesStatement) (hInv : CurveInvolutionConjugation.InvolutionOfConstantSum) : AntiInvariantClasses.FNγ := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ h1 h2 N hLv hDp 𝓕 h𝓕 n hn c hc
  have hp : p.Prime := Fact.out
  obtain ⟨-, hJd, -, hT, -, -, hPw, -, -, -, -, -, -, -, hZm, hMor, hI1, hγcl, -⟩ := id h𝓕
  have hM : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  obtain ⟨c'', hc''⟩ : ∃ c'' : ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T, ∀ V, ∃ V', n.natAbs • (𝓕.π' V + 𝓕.π' V') = c'' := by
    rcases Int.natAbs_eq n with h | h
    · exact ⟨c, fun V => by
        obtain ⟨V', hV'⟩ := hc V
        exact ⟨V', by rw [← natCast_zsmul, ← h]; exact hV'⟩⟩
    · exact ⟨-c, fun V => by
        obtain ⟨V', hV'⟩ := hc V
        refine ⟨V', ?_⟩
        rw [← hV']
        conv_rhs => rw [h]
        rw [neg_smul, natCast_zsmul, neg_neg]⟩
  obtain ⟨γ, hγA, hγc⟩ := hInv p k Ω hp h2 𝓕.Zm.C hZm.2.1.1 hZm.2.1 _ 𝓕.T hT 𝓕.π' hMor hI1
    n.natAbs c'' hM hc''
  refine ⟨γ, hγA, c'', hγc, ?_⟩
  intro g hg z z₁ w w₁ hz hw hw₁
  obtain ⟨γg, -, γ'g, hγ'g, -, hzcl, hπcl⟩ := hγcl g hg
  have hH : ∀ (t : Fin (𝓕.r + 1)) (V V' : 𝓕.Zm.C.CurvePlace₂) (X : 𝓕.T₀.M),
      𝓕.pr t (𝓕.π' V - 𝓕.π' V') = ZarhinThetaJacobians.cl 𝓕.T₀ X →
      𝓕.pr t (𝓕.π' (B.HPlace.push (ka γ'g) V) - 𝓕.π' (B.HPlace.push (ka γ'g) V')) =
        JacobianPushHom hJd (ka γg) (ZarhinThetaJacobians.cl 𝓕.T₀ X) := fun t V V' X h =>
    (hπcl t V V' X _ h (degreeZeroDivisorPushHom_spec 𝓕.i (ka γg) X)).trans
      (jacobianPushHom_cl hJd (ka γg) X).symm
  obtain ⟨c₃, hc₃⟩ := CurveInvolutionConjugation.conj 𝓕.pr 𝓕.ι hPw.2.2 𝓕.π' _ γ'g hH γ n.natAbs c'' hγc
  have hδA : γ'g * γ * γ'g⁻¹ ∈ RationalAutomorphisms k 𝓕.Zm.C :=
    CurveAutomorphismUniqueness.mul_mem_rationalAutomorphisms (CurveAutomorphismUniqueness.mul_mem_rationalAutomorphisms hγ'g hγA) (CurveAutomorphismUniqueness.inv_mem_au hγ'g)
  have heq := CurveAutomorphismUniqueness.aut_eq_of_nsmul_sum_const hGv hp h2 hZm.2.1.1 hI1 hδA hγA hM hc₃ hγc
  have hcomm : γ'g * γ = γ * γ'g := by
    have := congrArg (· * γ'g) heq
    simpa [mul_assoc] using this
  obtain ⟨z₂, hz₂, hj2⟩ := hzcl z
  have hz12 : z₂ = z₁ := Subtype.ext (hz₂.trans hz.symm)
  obtain ⟨w₂, hw₂, hjw⟩ := hzcl w
  have hww : w₁ = w₂ := by
    apply 𝓕.Zm.j.injective
    rw [hw₁, ← hz12, ← hj2, ← hjw, hw]
    have := congrArg (fun σ : 𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F => σ (𝓕.Zm.j z)) hcomm
    exact this.symm
  rw [hww, hw₂]

end CommutingAutomorphism

end PadicSections.G.Mv
