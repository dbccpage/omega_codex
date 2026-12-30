import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsModels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def cj {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] (T : Ω ≃+* Ω) (a : RingAut M)
    (hT : ∀ z : M, T (algebraMap M Ω z) = algebraMap M Ω (a z)) (γ : Ω ≃ₐ[M] Ω) : Ω ≃ₐ[M] Ω :=
  { (T.symm.trans γ.toRingEquiv).trans T with
    commutes' := fun z => by
      obtain ⟨z, rfl⟩ := a.surjective z
      show T (γ (T.symm _)) = _
      rw [← hT, T.symm_apply_apply, AlgEquiv.commutes] }

theorem branchCycleArgument_statement (p : ℕ) [Fact p.Prime] : BranchCycleArgument p := by
  intro Γ E _ _ _ _ _ _ π M _ _ _ _ _ g n x b S ρ a ε Φ hW e c
  obtain ⟨-, -, -, q4, q5, -, q7, q8, -, q10, q11, -, q13, q14⟩ := hW
  obtain ⟨γ, ⟨O, g1, g2⟩, g3⟩ := q14 c
  obtain ⟨s, hs⟩ := isConj_iff.1 g3
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  have : CompactSpace π.ker := q5.compactSpace q4
  have : IsAlgClosure (CrossedProductExtension.Fx ρ) (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  let T : AlgebraicClosure M ≃+* AlgebraicClosure M := IsAlgClosure.equivOfEquiv _ _ (Φ e : CrossedProductExtension.Fx ρ ≃+* CrossedProductExtension.Fx ρ)
  have hT0 : ∀ z : CrossedProductExtension.Fx ρ, T z = (Φ e z : CrossedProductExtension.Fx ρ) := fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ _ z
  have hT : ∀ z : M, T (algebraMap M _ z) = algebraMap M _ (a (π e) z) := fun z =>
    (hT0 (algebraMap M _ z)).trans (congrArg Subtype.val (q11 e z))
  let γ' : GaM M := cj T (a (π e)) hT γ
  have hT' : ∀ z, γ' (T z) = T (γ z) := fun z => congrArg T (congrArg γ (T.symm_apply_apply z))
  have hρ : ρ γ' = MulAut.conjNormal e (ρ γ) := by
    refine Subtype.ext (q8 ?_)
    rw [MulAut.conjNormal_apply, map_mul, map_mul, eq_comm, map_inv, mul_inv_eq_iff_eq_mul]
    refine RingEquiv.ext fun z => Subtype.ext ?_
    show ((Φ e (Φ (π.ker.subtype (ρ γ)) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) =
      (Φ (π.ker.subtype (ρ γ')) (Φ e z) : CrossedProductExtension.Fx ρ)
    rw [q10, ← hT0, ← hT0, q10, hT']
  have hV := (q7 (π e)).2 c
  have haS : ∀ z : M, z ∈ (b c).1 ↔ (a (π e)).symm z ∈ (b c).1 := fun z => by
    rw [hV ((a (π e)).symm z), RingEquiv.apply_symm_apply]
  have hTs : ∀ z : M, T.symm (algebraMap M _ z) = algebraMap M _ ((a (π e)).symm z) := fun z => by
    rw [RingEquiv.symm_apply_eq, hT, RingEquiv.apply_symm_apply]
  let O' : ValuationSubring (AlgebraicClosure M) := O.comap T.symm.toRingHom
  have hm : ∀ z, z ∈ O' ↔ T.symm z ∈ O := fun z => Iff.rfl
  have hO' : O'.comap (algebraMap M _) = (b c).1 := by
    ext z
    have h1 : algebraMap M _ ((a (π e)).symm z) ∈ O ↔ (a (π e)).symm z ∈ (b c).1 := by rw [← g1.1]; rfl
    show T.symm (algebraMap M _ z) ∈ O ↔ z ∈ (b c).1
    rw [hTs, h1, ← haS]
  have hI' : CurveSurfaceGroup.Ine (b c) O' γ' := ⟨hO', fun z => by
    obtain ⟨z, rfl⟩ := T.surjective z
    rw [hT', hm, hm, T.symm_apply_apply, T.symm_apply_apply]
    exact g1.2 z⟩
  obtain ⟨u, hu⟩ := as_conj hO' g1.1
  have hI := inertia_conj_of_valuationSubring_iff hI' g1.1 hu
  refine ⟨s * ρ u * (MulAut.conjNormal e s)⁻¹, fun N _ hN i hi => ?_⟩
  have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hN
  have : DiscreteTopology (π.ker ⧸ N) := QuotientGroup.discreteTopology hN
  let m : ℕ+ := ⟨N.index, Nat.card_pos⟩
  obtain ⟨t, ht⟩ := exists_isUnif_thm (b c)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) m.pos
  let q := QuotientGroup.mk' N
  have key := as_pow q13 g1 g2 hI (q.comp ρ)
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp q4)) m i pow_card_eq_one' ht hr (by
      obtain ⟨r, rfl⟩ := u.surjective r
      obtain ⟨r, rfl⟩ := T.surjective r
      have h1 : r ^ (m : ℕ) = algebraMap M _ ((a (π e)).symm t) := by
        apply T.injective; apply u.injective
        rw [map_pow, map_pow, hr, hT, RingEquiv.apply_symm_apply, AlgEquiv.commutes]
      show u (γ' (u.symm (u (T r)))) = _
      rw [u.symm_apply_apply, hT', g2 _ m r (fr_unif _ (a (π e)).symm haS ht) h1, map_mul, hT, (q7 _).1,
        hi _ (q13.1 m).pow_eq_one, map_mul, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply])
  rw [← QuotientGroup.eq_one_iff]
  show q _ = 1
  simp only [MonoidHom.comp_apply, map_mul, map_inv, hρ] at key
  rw [← hs]
  simp only [map_mul, map_inv, map_pow, conj_pow, ← key]
  group

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
