import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (Semi Ind KernelFixedField₃ Acts)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem z0_fin {F F' M M' K K' : Type} [Group F] [Group F'] [Field M] [Field M'] [Algebra (Qb p) M]
    [Algebra (Qb p) M'] [CharZero M] [CharZero M'] [Field K] [Field K'] [Algebra (Qb p) K] [Algebra (Qb p) K']
    {π : GaM M →* F} {π' : GaM M' →* F'} {σ : padicAbsGaloisGroup p} {φ : F ≃* F'} {ac : F →* RingAut (KernelFixedField₃ π)}
    {ac' : F' →* RingAut (KernelFixedField₃ π')} (hac : Acts π ac) (hac' : Acts π' ac') (hs : Function.Surjective π)
    (hi : Function.Injective ac') (hf : ∀ z : KernelFixedField₃ π, (∀ d : F, ac d z = z) ↔ ∃ m : M, algebraMap M (KernelFixedField₃ π) m = z)
    (hf' : ∀ z : KernelFixedField₃ π', (∀ d : F', ac' d z = z) ↔ ∃ m : M', algebraMap M' (KernelFixedField₃ π') m = z)
    (t : F → K → K) (t' : F' → K' → K') (j : K ≃ₐ[Qb p] KernelFixedField₃ π) (j' : K' ≃ₐ[Qb p] KernelFixedField₃ π')
    (hj : ∀ (d : F) (z : K), j (t d z) = ac d (j z)) (hj' : ∀ (d : F') (z : K'), j' (t' d z) = ac' d (j' z))
    (gg : K ≃+* K') (g1 : Semi p σ gg) (g2 : ∀ (d : F) (z : K), gg (t d z) = t' (φ d) (gg z))
    (g3 : ∀ g' : K ≃+* K', Semi p σ g' → (∀ (d : F) (z : K), g' (t d z) = t' (φ d) (g' z)) → g' = gg) :
    (∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ ∧ Ind π π' ψ Ψ φ) ∧
    ∀ (ψ ψ1 : M ≃+* M') (Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ → Ind π π' ψ Ψ φ →
      Semi p σ ψ1 → Ind π π' ψ1 Ψ1 φ → ∀ z : KernelFixedField₃ π, Ψ z = Ψ1 z := by
  constructor
  · obtain ⟨ψ, Ψ, k1, k2⟩ := exists_induces_extending_kernelField_equiv hac hac' hi hf hf'
      ((j.symm.toRingEquiv.trans gg).trans j'.toRingEquiv) (φ := φ) fun d z => by
        obtain ⟨z, rfl⟩ := j.surjective z
        show j' (gg (j.symm _)) = ac' _ (j' (gg (j.symm _)))
        rw [← hj, j.symm_apply_apply, j.symm_apply_apply, g2, hj']
    exact ⟨ψ, Ψ, (semi_KF k1 k2 σ).1 (semilinear_conj_algEquiv j j' g1), k1⟩
  · have key : ∀ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ → Ind π π' ψ Ψ φ →
        ∀ z : K, Ψ (j z : KernelFixedField₃ π) = (j' (gg z) : KernelFixedField₃ π') := by
      intro ψ Ψ k1 k2 z
      obtain ⟨G, hG⟩ := exists_kernelField_equiv_of_induces k2
      have := g3 _ (semilinear_conj_algEquiv j.symm j'.symm ((semi_KF k2 hG σ).2 k1)) fun d z => by
        show j'.symm (G (j _)) = t' _ (j'.symm (G (j _)))
        rw [j'.symm_apply_eq, hj', hj, j'.apply_symm_apply, kernelField_equiv_apply_action k2 hs hac hac' hG]
      rw [← this, ← hG]
      show _ = ((j' (j'.symm (G (j z))) : KernelFixedField₃ π') : AlgebraicClosure M')
      rw [j'.apply_symm_apply]
    intro ψ ψ1 Ψ Ψ1 k1 k2 k3 k4 z
    obtain ⟨z, rfl⟩ := j.surjective z
    rw [key ψ Ψ k1 k2, key ψ1 Ψ1 k3 k4]

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
