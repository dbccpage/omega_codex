import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.CanonicalGeneratorImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {M M' Ω Ω' : Type} [Field M] [Field M'] [Field Ω] [Field Ω'] [Algebra M Ω] [Algebra M' Ω']
  {ψ : M ≃+* M'} {Ψ : Ω ≃+* Ω'}

theorem symm_algebraMap_of_algebraMap (h : ∀ z : M, Ψ (algebraMap M Ω z) = algebraMap M' Ω' (ψ z)) (z : M') :
    Ψ.symm (algebraMap M' Ω' z) = algebraMap M Ω (ψ.symm z) := by
  rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]

theorem exists_algEquiv_conj (h : ∀ z : M, Ψ (algebraMap M Ω z) = algebraMap M' Ω' (ψ z)) (γ : Ω ≃ₐ[M] Ω) :
    ∃ γ' : Ω' ≃ₐ[M'] Ω', ∀ z : Ω, γ' (Ψ z) = Ψ (γ z) := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (Ψ.symm.trans γ.toRingEquiv).trans Ψ) fun z => ?_, fun z => ?_⟩
  · show Ψ (γ (Ψ.symm (algebraMap M' Ω' z))) = algebraMap M' Ω' z
    rw [symm_algebraMap_of_algebraMap h, γ.commutes, h, RingEquiv.apply_symm_apply]
  · show Ψ (γ (Ψ.symm (Ψ z))) = Ψ (γ z)
    rw [RingEquiv.symm_apply_apply]

theorem exists_algEquiv_conj_inv (h : ∀ z : M, Ψ (algebraMap M Ω z) = algebraMap M' Ω' (ψ z)) (γ' : Ω' ≃ₐ[M'] Ω') :
    ∃ γ : Ω ≃ₐ[M] Ω, ∀ z : Ω, γ' (Ψ z) = Ψ (γ z) := by
  obtain ⟨γ, hγ⟩ := exists_algEquiv_conj (symm_algebraMap_of_algebraMap h) γ'
  refine ⟨γ, fun z => ?_⟩
  have := hγ (Ψ z)
  rw [RingEquiv.symm_apply_apply] at this
  rw [this, RingEquiv.apply_symm_apply]

theorem canonical_generator_transport {k : Type} [Field k] [Algebra k M] [Algebra k M'] {ε : ℕ → k} {V : Place k M} {V' : Place k M'}
    (h : ∀ z : M, Ψ (algebraMap M Ω z) = algebraMap M' Ω' (ψ z))
    (hk : ∀ s : k, ψ (algebraMap k M s) = algebraMap k M' s) (hV : ∀ z : M, z ∈ V.1 ↔ ψ z ∈ V'.1)
    {γ : Ω ≃ₐ[M] Ω} {γ' : Ω' ≃ₐ[M'] Ω'} (hγ : ∀ z : Ω, γ' (Ψ z) = Ψ (γ z)) (hν : CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V γ) :
    CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V' γ' := by
  obtain ⟨O, hO⟩ := hν
  obtain ⟨O', hT⟩ : ∃ O' : ValuationSubring Ω', ∀ z : Ω, z ∈ O ↔ Ψ z ∈ O' :=
    ⟨O.comap (Ψ.symm : Ω' →+* Ω), fun z => by simp⟩
  have hV' : ∀ z : M', z ∈ V'.1 ↔ ψ.symm z ∈ V.1 := fun z => by rw [hV, RingEquiv.apply_symm_apply]
  refine ⟨O', ⟨?_, fun z => ?_⟩, fun t e r ht hr => ?_⟩
  · ext m
    obtain ⟨m, rfl⟩ := ψ.surjective m
    rw [ValuationSubring.mem_comap, ← h, ← hT, ← hV, ← hO.1.1, ValuationSubring.mem_comap]
  · obtain ⟨z, rfl⟩ := Ψ.surjective z
    rw [hγ, ← hT, ← hT, ← hO.1.2]
  · obtain ⟨r, rfl⟩ := Ψ.surjective r
    have h1 : r ^ p ^ e = algebraMap M Ω (ψ.symm t) := by
      rw [← symm_algebraMap_of_algebraMap h, ← hr, ← map_pow, RingEquiv.symm_apply_apply]
    rw [hγ, hO.2 _ e r (as_unif ψ.symm hV' ht) h1, map_mul, h, hk]
end

section
variable {M M' F F' : Type} [Field M] [Field M'] [Group F] [Group F'] {π : GaM M →* F} {π' : GaM M' →* F'}
  {ψ : M ≃+* M'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {φ : F ≃* F'}

theorem mem_fixedField_iff_of_induced (h : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) (z : AlgebraicClosure M) : z ∈ Fx π ↔ Ψ z ∈ Fx π' := by
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hz γ' hγ'
    obtain ⟨γ, hγ⟩ := exists_algEquiv_conj_inv h.1 γ'
    have h1 := h.2 γ γ' hγ
    rw [MonoidHom.mem_ker.1 hγ', eq_comm, map_eq_one_iff φ φ.injective] at h1
    rw [hγ, hz γ h1]
  · intro hz γ hγ
    obtain ⟨γ', hγ'⟩ := exists_algEquiv_conj h.1 γ
    have h1 := h.2 γ γ' hγ'
    rw [MonoidHom.mem_ker.1 hγ, map_one] at h1
    exact Ψ.injective ((hγ' z).symm.trans (hz γ' h1))

theorem exists_tower_ringEquiv_of_induced (h : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) :
    ∃ T : Fx π ≃+* Fx π', ∀ z : Fx π, ((T z : Fx π') : AlgebraicClosure M') = Ψ z :=
  ⟨{ toFun := fun z => ⟨Ψ z, (mem_fixedField_iff_of_induced h z).1 z.2⟩
     invFun := fun z => ⟨Ψ.symm z, (mem_fixedField_iff_of_induced h _).2 (by rw [RingEquiv.apply_symm_apply]; exact z.2)⟩
     left_inv := fun z => Subtype.ext (Ψ.symm_apply_apply z)
     right_inv := fun z => Subtype.ext (Ψ.apply_symm_apply z)
     map_mul' := fun a b => Subtype.ext (map_mul Ψ (a : AlgebraicClosure M) b)
     map_add' := fun a b => Subtype.ext (map_add Ψ (a : AlgebraicClosure M) b) }, fun _ => rfl⟩
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
