import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.PlaceTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {M : Type} [Field M]

theorem tr_res {G : Type} [Group G] (s : G →* RingAut (AlgebraicClosure M))
    (h : ∀ (σ : G) (z : M), ∃ z' : M, s σ (algebraMap M _ z) = algebraMap M _ z') :
    ∃ a : G →* RingAut M, ∀ (σ : G) (z : M), s σ (algebraMap M _ z) = algebraMap M _ (a σ z) := by
  choose f hf using h
  have inj := (algebraMap M (AlgebraicClosure M)).injective
  have hinv : ∀ (σ : G) (z : M), f σ⁻¹ (f σ z) = z := fun σ z => inj (by
    rw [← hf, ← hf]
    change (s σ⁻¹ * s σ) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl)
  let e : G → RingAut M := fun σ =>
    { toFun := f σ
      invFun := f σ⁻¹
      left_inv := hinv σ
      right_inv := fun z => by
        have := hinv σ⁻¹ z
        rwa [inv_inv] at this
      map_mul' := fun u v => inj (by rw [← hf]; simp only [map_mul, hf])
      map_add' := fun u v => inj (by rw [← hf]; simp only [map_add, hf]) }
  refine ⟨{ toFun := e, map_one' := RingEquiv.ext fun z => inj ?_, map_mul' := fun σ τ => RingEquiv.ext fun z => inj ?_ },
    fun σ z => hf σ z⟩
  · show algebraMap M _ (f 1 z) = algebraMap M _ z
    rw [← hf, map_one]
    rfl
  · show algebraMap M _ (f (σ * τ) z) = algebraMap M _ (f σ (f τ z))
    rw [← hf, ← hf, ← hf, map_mul]
    rfl

variable {p : ℕ} [Fact p.Prime] {G1 : Subgroup (padicAbsGaloisGroup p)} {F1 : Type} [Group F1] {ρ : GaM M →* F1}
  {s : G1 →* RingAut (AlgebraicClosure M)} {a : G1 →* RingAut M} {ρ1 : G1 →* MulAut F1}

theorem section_mem_kernelFixedField (hf : ∀ (σ : G1) (z : M), s σ (algebraMap M _ z) = algebraMap M _ (a σ z))
    (hCj : CurveSurfaceGroup.IsConjugationAction₂ p s ρ ρ1) (σ : G1) {z : AlgebraicClosure M} (hz : z ∈ ProPCurveIsomorphisms.KernelFixedField₃ ρ) : s σ z ∈ ProPCurveIsomorphisms.KernelFixedField₃ ρ := by
  rw [IntermediateField.mem_fixedField_iff] at hz ⊢
  intro γ hγ
  obtain ⟨γ2, h2⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv (a σ).symm (s σ).symm (ProPCurveIsomorphisms.ProPIsomorphismAssembly.symm_algebraMap_of_extends (hf σ)) γ
  have e : ∀ w, γ (s σ w) = s σ (γ2 w) := fun w => by
    have := h2 (s σ w)
    rw [RingEquiv.symm_apply_apply] at this
    rw [this, RingEquiv.apply_symm_apply]
  have k := hCj σ γ2 γ e
  rw [MonoidHom.mem_ker.1 hγ, eq_comm, MulEquiv.map_eq_one_iff] at k
  rw [e, hz γ2 (MonoidHom.mem_ker.2 k)]

theorem section_action_semiconj (hf : ∀ (σ : G1) (z : M), s σ (algebraMap M _ z) = algebraMap M _ (a σ z))
    (hCj : CurveSurfaceGroup.IsConjugationAction₂ p s ρ ρ1) (hs : Function.Surjective ρ) {ac : F1 →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ ρ)} (ha : ProPCurveIsomorphisms.Acts ρ ac)
    (σ : G1) (g : F1) (w : ProPCurveIsomorphisms.KernelFixedField₃ ρ) :
    s σ (ac g w : AlgebraicClosure M) = (ac (ρ1 σ g) ⟨s σ w, section_mem_kernelFixedField hf hCj σ w.2⟩ : AlgebraicClosure M) := by
  obtain ⟨γ, rfl⟩ := hs g
  obtain ⟨γ', hγ'⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv (a σ) (s σ) (hf σ) γ
  rw [← hCj σ γ γ' hγ', ha, ha]
  exact (hγ' w).symm

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
