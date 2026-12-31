import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.IsomorphismExtension

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW IsOpenOuterEquivariant Semi Ind KernelFixedField₃)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F1 M M1 : Type} [Group F] [Group F1] [Field M] [Algebra (Qb p) M] [Field M1] [Algebra (Qb p) M1]
variable (p) in
structure identifiesOpenSubgroupField (π : GaM M →* F) (U : Subgroup F) (q : U →* F1) (π1 : GaM M1 →* F1)
    (i : AlgebraicClosure M1 ≃+* AlgebraicClosure M) : Prop where
  cs : ∀ s : Qb p, i (algebraMap M1 (AlgebraicClosure M1) (algebraMap (Qb p) M1 s)) =
    algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M s)
  fx : ∀ z : AlgebraicClosure M, (∃ m : M1, i (algebraMap M1 (AlgebraicClosure M1) m) = z) ↔
    ∀ γ : GaM M, π γ ∈ U → γ z = z
  up : ∀ γ1 : GaM M1, ∃ γ : GaM M, π γ ∈ U ∧ ∀ z : AlgebraicClosure M1, γ (i z) = i (γ1 z)
  qq : ∀ (γ1 : GaM M1) (γ : GaM M) (u : U), (∀ z : AlgebraicClosure M1, γ (i z) = i (γ1 z)) → π γ = u →
    π1 γ1 = q u

variable {π : GaM M →* F} {U : Subgroup F} {q : U →* F1} {π1 : GaM M1 →* F1}
  {i : AlgebraicClosure M1 ≃+* AlgebraicClosure M}

theorem exists_galois_descent_of_mem_openSubgroup (h : identifiesOpenSubgroupField p π U q π1 i) (γ : GaM M) (hγ : π γ ∈ U) :
    ∃ γ1 : GaM M1, ∀ z : AlgebraicClosure M1, γ (i z) = i (γ1 z) := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (i.trans γ.toRingEquiv).trans i.symm) fun m => ?_, fun z => by simp⟩
  have := (h.fx _).1 ⟨m, rfl⟩ γ hγ
  simp [this]

variable {F' M' M1' : Type} [Group F'] [TopologicalSpace F'] [Field M'] [Algebra (Qb p) M'] [Field M1']
  [Algebra (Qb p) M1'] {π' : GaM M' →* F'} {U' : Subgroup F'} {q' : U' →* F1} {π1' : GaM M1' →* F1}
  {i' : AlgebraicClosure M1' ≃+* AlgebraicClosure M'} {σ : padicAbsGaloisGroup p} {φ : F ≃* F'}

theorem levelInducing_of_semilinear_inducing (h : identifiesOpenSubgroupField p π U q π1 i) (h' : identifiesOpenSubgroupField p π' U' q' π1' i') (hU : ∀ d : F, d ∈ U ↔ φ d ∈ U')
    (hq : ∀ (u : U) (u' : U'), (u' : F') = φ u → q u = q' u') (hk : ∀ u' : U', q' u' = 1 ↔ InO p U' u')
    {ψ : M1 ≃+* M1'} {Ψ : AlgebraicClosure M1 ≃+* AlgebraicClosure M1'} (hs : Semi p σ ψ)
    (hi : Ind π1 π1' ψ Ψ (MulEquiv.refl F1)) : LvI p π π' σ φ U' ((i.symm.trans Ψ).trans i') := by
  refine ⟨fun s => ?_, fun γ hγ => ?_, fun γ' hγ' => ?_⟩
  · rw [← h.cs, ← h'.cs]
    simp [hi.1, hs s]
  · obtain ⟨γ1, h1⟩ := exists_galois_descent_of_mem_openSubgroup h γ ((hU _).2 hγ)
    obtain ⟨γ1', h2⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv ψ Ψ hi.1 γ1
    obtain ⟨γ', h3, h4⟩ := h'.up γ1'
    refine ⟨γ', fun z => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := i.surjective z
      simp [h1, h2, h4]
    · refine (hk ((⟨_, h3⟩ : U')⁻¹ * ⟨_, hγ⟩)).1 ?_
      rw [map_mul, map_inv, ← h'.qq γ1' γ' ⟨_, h3⟩ h4 rfl, hi.2 γ1 γ1' h2, ← hq ⟨_, (hU _).2 hγ⟩ ⟨_, hγ⟩ rfl,
        ← h.qq γ1 γ ⟨_, (hU _).2 hγ⟩ h1 rfl]
      simp
  · obtain ⟨γ1', h1⟩ := exists_galois_descent_of_mem_openSubgroup h' γ' hγ'
    obtain ⟨γ1, h2⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv ψ.symm Ψ.symm (ProPCurveIsomorphisms.ProPIsomorphismAssembly.symm_algebraMap_of_extends hi.1) γ1'
    obtain ⟨γ, h3, h4⟩ := h.up γ1
    refine ⟨γ, (hU _).1 h3, fun z => ?_⟩
    obtain ⟨z, rfl⟩ := i.surjective z
    obtain ⟨z, rfl⟩ := Ψ.symm.surjective z
    simp [h1, h2, h4]

theorem symm_mem_kernelFixedField (h : identifiesOpenSubgroupField p π U q π1 i) (hU : ∀ d : F, d ∈ U ↔ φ d ∈ U')
    (hq : ∀ (u : U) (u' : U'), (u' : F') = φ u → q u = q' u') (hk : ∀ u' : U', q' u' = 1 ↔ InO p U' u')
    {z : AlgebraicClosure M} (hz : ∀ γ : GaM M, InO p U' (φ (π γ)) → γ z = z) : i.symm z ∈ KernelFixedField₃ π1 := by
  rw [IntermediateField.mem_fixedField_iff]
  intro γ1 h1
  obtain ⟨γ, h3, h4⟩ := h.up γ1
  have h5 := h.qq γ1 γ ⟨_, h3⟩ h4 rfl
  rw [MonoidHom.mem_ker.1 h1, hq ⟨_, h3⟩ ⟨_, (hU _).1 h3⟩ rfl] at h5
  apply i.injective
  rw [← h4, i.apply_symm_apply]
  exact hz γ ((hk _).1 h5.symm)
end

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
