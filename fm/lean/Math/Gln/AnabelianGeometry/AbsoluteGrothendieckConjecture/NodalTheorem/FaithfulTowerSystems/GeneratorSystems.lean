import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.FaithfulTowerSystems
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem mem_procyclic_conj_iff₃ {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    (t y f : D) : f ∈ Cyc (t * y * t⁻¹) ↔ t⁻¹ * f * t ∈ Cyc y := by
  have h := CuspGroups₂.grp_cyc_map ((MulAut.conj t : MulAut D) : D →* D) (UniformWeights₂.continuous_mulAut_conj₃ t) y
  have h1 : ((MulAut.conj t : MulAut D) : D →* D) y = t * y * t⁻¹ := rfl
  rw [← h1, h]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h2 : ((MulAut.conj t : MulAut D) : D →* D) a = t * a * t⁻¹ := rfl
    rw [h2, show t⁻¹ * (t * a * t⁻¹) * t = a by group]
    exact ha
  · intro hf
    refine ⟨_, hf, ?_⟩
    show t * (t⁻¹ * f * t) * t⁻¹ = f
    group

theorem inertia_conj_of_valuation_transport {k M : Type} [Field k] [Field M] [Algebra k M] {V : Place k M}
    {O O' : ValuationSubring (AlgebraicClosure M)} (hO' : O'.comap (algebraMap M (AlgebraicClosure M)) = V.1)
    {δ γ : GaM M} (h : ∀ z : AlgebraicClosure M, z ∈ O ↔ δ z ∈ O') (hγ : CurveSurfaceGroup.Ine V O γ) :
    CurveSurfaceGroup.Ine V O' (δ * γ * δ⁻¹) := by
  refine ⟨hO', fun z => ?_⟩
  have h1 : (δ * γ * δ⁻¹) z = δ (γ (δ.symm z)) := rfl
  rw [h1, ← h, ← hγ.2, h, AlgEquiv.apply_symm_apply]

theorem conjProcyclic_of_inertia_eq {k M : Type} [Field k] [Field M] [CharZero M] [Algebra k M] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [T2Space D] (V : Place k M) (ρ : GaM M →* D) (y z : D)
    (hy : ∃ O : ValuationSubring (AlgebraicClosure M), O.comap (algebraMap M (AlgebraicClosure M)) = V.1 ∧
      ∀ f : D, (∃ γ : GaM M, CurveSurfaceGroup.Ine V O γ ∧ ρ γ = f) ↔ f ∈ Cyc y)
    (hz : ∃ O : ValuationSubring (AlgebraicClosure M), O.comap (algebraMap M (AlgebraicClosure M)) = V.1 ∧
      ∀ f : D, (∃ γ : GaM M, CurveSurfaceGroup.Ine V O γ ∧ ρ γ = f) ↔ f ∈ Cyc z) : ConjCyc y z := by
  obtain ⟨O, hO, hy⟩ := hy
  obtain ⟨O', hO', hz⟩ := hz
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := M) O O' fun m => SetLike.ext_iff.1 (hO.trans hO'.symm) m
  have hδ' : ∀ w : AlgebraicClosure M, w ∈ O' ↔ δ⁻¹ w ∈ O := fun w => by
    rw [hδ, show δ (δ⁻¹ w) = w from δ.apply_symm_apply w]
  refine ⟨ρ δ, Subgroup.ext fun f => ?_⟩
  rw [mem_procyclic_conj_iff₃, ← hy, ← hz]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, inertia_conj_of_valuation_transport hO hδ' hγ, by rw [map_mul, map_mul, inv_inv, map_inv]⟩
  · rintro ⟨γ, hγ, e⟩
    refine ⟨_, inertia_conj_of_valuation_transport hO' hδ hγ, ?_⟩
    rw [map_mul, map_mul, map_inv, e]
    group

variable (p : ℕ) [Fact p.Prime]

theorem generatorSystem_of_faithfulTower (hC : ProfiniteSurfaceGroupLocal.Cur_Cut) (hT : TypeTheorem p) (D : Type) [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] (g m : ℕ) (y : Fin m → D)
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (af : D →* RingAut KK) (h1 : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g) (h2 : Mal ⊥ y)
    (hm : 1 ≤ m) : Sys g y := by
  obtain ⟨M, _, _, _, _, _, j, O, b, S, ρ, θ, -, -, -, hg, hb, hS, hρ, hs, hI, -, -, -, hy⟩ :=
    hC (Qb p) D g m y KK af h1 h2
  subst hg
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨α, β, z, hG, hz⟩ := hT M D m b S ρ hm hb hS hρ hs hI
  exact ⟨α, β, z, hG, fun c => conjProcyclic_of_inertia_eq (b c) ρ _ _ (hy c) (hz c)⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.FaithfulTowerSystems
