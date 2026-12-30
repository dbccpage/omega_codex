import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.IsomorphismLifting.AlgebraicClosureIsomorphisms

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section

section
variable {k : Type} [Field k] {ε ε' : ℕ+ → k}

theorem exists_rootsOfUnity_eq_pow (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hε' : IsCompatiblePrimitiveRootSystem₃ ε') : ∃ a : ProfiniteInt₂, ∀ m : ℕ+, ε' m = ε m ^ ex a m := by
  have h1 : ∀ m : ℕ+, ∃ c : ℕ, ε m ^ c = ε' m := fun m => by
    obtain ⟨c, -, hc⟩ := (hε.1 m).eq_pow_of_pow_eq_one (hε'.1 m).pow_eq_one
    exact ⟨c, hc⟩
  choose c hc using h1
  obtain ⟨a, ha⟩ := exists_profiniteInt_residue_modEq c fun m m' hd => by
    obtain ⟨d, rfl⟩ := PNat.dvd_iff.2 hd
    refine modEq_of_isPrimitiveRoot_pow_eq (hε.1 m) ?_
    rw [hc m, ← hε'.2 m d, ← hc (m * d), ← pow_mul, mul_comm (c (m * d)), pow_mul, hε.2]
  exact ⟨a, fun m => (hc m).symm.trans (pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (ha m).symm)⟩

theorem rootSystem_pow_ex_pow_ex (hε : IsCompatiblePrimitiveRootSystem₃ ε) (a b : ProfiniteInt₂) (m : ℕ+) : (ε m ^ ex a m) ^ ex b m = ε m ^ ex (a * b) m := by
  rw [← pow_mul, pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (profiniteInt_residue_mul_modEq a b m)]

theorem rootsOfUnity_pow_exponent_one (hε : IsCompatiblePrimitiveRootSystem₃ ε) (m : ℕ+) : ε m ^ ex 1 m = ε m := by
  rw [pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (profiniteInt_residue_one_modEq m), pow_one]

theorem exists_unit_rootsOfUnity_eq_pow (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hε' : IsCompatiblePrimitiveRootSystem₃ ε') : ∃ a : ProfiniteInt₂ˣ, ∀ m : ℕ+, ε' m = ε m ^ ex a m := by
  obtain ⟨a, ha⟩ := exists_rootsOfUnity_eq_pow hε hε'
  obtain ⟨b, hb⟩ := exists_rootsOfUnity_eq_pow hε' hε
  refine ⟨Units.mkOfMulEqOne a b (eq_of_rootSystem_pow_ex_eq hε fun m => ?_), ha⟩
  rw [← rootSystem_pow_ex_pow_ex hε, ← ha, ← hb, rootsOfUnity_pow_exponent_one hε]

theorem rootsOfUnity_system_pow_unit (hε : IsCompatiblePrimitiveRootSystem₃ ε) (a : ProfiniteInt₂ˣ) : IsCompatiblePrimitiveRootSystem₃ fun m : ℕ+ => ε m ^ ex a m := by
  refine ⟨fun m => (hε.1 m).pow_of_coprime _ ?_, fun m m' => ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ex_cast]
    exact a.isUnit.map (profiniteIntToZMod m)
  · show (ε (m * m') ^ ex a (m * m')) ^ (m' : ℕ) = ε m ^ ex a m
    rw [← pow_mul, mul_comm (ex _ _), pow_mul, hε.2]
    exact pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (profiniteInt_residue_modEq_of_dvd _ ⟨m', PNat.mul_coe m m'⟩)
end

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {π : GaM M →* F}

theorem canonicalGenerator_change_rootsOfUnity (hc : Continuous π) {ε ε0 : ℕ+ → k} (hε : IsCompatiblePrimitiveRootSystem₃ ε) {b : ProfiniteInt₂}
    (hb : ∀ m : ℕ+, ε0 m = ε m ^ ex b m) {V : Place k M} {γ γ0 : GaM M} (h : NuA ε V γ) (h0 : NuA ε0 V γ0) :
    ∃ g : F, PwA (g * π γ * g⁻¹) b (π γ0) := by
  obtain ⟨O, h1, h2⟩ := h
  obtain ⟨O', h3, h4⟩ := h0
  obtain ⟨g, hg⟩ := CurveGroupType.SurfaceGroupStructure.as_conj h1.1 h3.1
  refine ⟨π g, profinitePow_iff_isLevelwisePow.2 fun N m hN ho hm => ?_⟩
  have : DiscreteTopology (F ⧸ N) := QuotientGroup.discreteTopology ho
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) m.pos
  rw [← map_inv, ← map_mul, ← map_mul] at hm ⊢
  have key := CurveGroupType.SurfaceGroupStructure.as_pow hε (CurveGroupType.SurfaceGroupStructure.inertia_conj_of_valuationSubring_iff h1 h3.1 hg) (fun t m r ht hr => by
      obtain ⟨r, rfl⟩ := g.surjective r
      show g (γ (g.symm (g r))) = _
      rw [g.symm_apply_apply, h2 t m r ht (g.injective (by rw [map_pow, hr, AlgEquiv.commutes])), map_mul,
        AlgEquiv.commutes]) h3 ((QuotientGroup.mk' N).comp π)
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hc)) m (ex b m)
    (by rw [MonoidHom.comp_apply, ← map_pow]; exact (QuotientGroup.eq_one_iff _).2 hm) ht hr
    (by rw [h4 t m r ht hr, hb, ← IsScalarTower.algebraMap_apply])
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_pow] at key
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.1 key
end

theorem canonicalGenerator_transport {k M M' : Type} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] {ψ : M ≃+* M'}
    {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {ε : ℕ+ → k} {V : Place k M} {V' : Place k M'} {σ : k → k}
    (h : ∀ z : M, Ψ (algebraMap M _ z) = algebraMap M' _ (ψ z))
    (hk : ∀ s : k, ψ (algebraMap k M s) = algebraMap k M' (σ s)) (hV : ∀ z : M, z ∈ V.1 ↔ ψ z ∈ V'.1)
    {γ : GaM M} {γ' : GaM M'} (hγ : ∀ z : AlgebraicClosure M, γ' (Ψ z) = Ψ (γ z)) (hν : NuA ε V γ) :
    NuA (fun m : ℕ+ => σ (ε m)) V' γ' := by
  obtain ⟨O, hO⟩ := hν
  obtain ⟨O', hT⟩ : ∃ O' : ValuationSubring (AlgebraicClosure M'), ∀ z : AlgebraicClosure M, z ∈ O ↔ Ψ z ∈ O' :=
    ⟨O.comap (Ψ.symm : AlgebraicClosure M' →+* AlgebraicClosure M), fun z => by simp⟩
  have hV' : ∀ z : M', z ∈ V'.1 ↔ ψ.symm z ∈ V.1 := fun z => by rw [hV, RingEquiv.apply_symm_apply]
  refine ⟨O', ⟨?_, fun z => ?_⟩, fun t e r ht hr => ?_⟩
  · ext m
    obtain ⟨m, rfl⟩ := ψ.surjective m
    rw [ValuationSubring.mem_comap, ← h, ← hT, ← hV, ← hO.1.1, ValuationSubring.mem_comap]
  · obtain ⟨z, rfl⟩ := Ψ.surjective z
    rw [hγ, ← hT, ← hT, ← hO.1.2]
  · obtain ⟨r, rfl⟩ := Ψ.surjective r
    have h1 : r ^ (e : ℕ) = algebraMap M _ (ψ.symm t) := by
      rw [← MarkedGraphOfGroups.symm_algebraMap_of_algebraMap h, ← hr, ← map_pow, RingEquiv.symm_apply_apply]
    rw [hγ, hO.2 _ e r (MarkedGraphOfGroups.as_unif ψ.symm hV' ht) h1, map_mul, h, hk]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
