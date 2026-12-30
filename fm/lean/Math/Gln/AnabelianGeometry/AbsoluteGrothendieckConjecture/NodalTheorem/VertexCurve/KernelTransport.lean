import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexCurve.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.TowerTransport

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsQuotW PreservesCuspClasses₂ IsSemilinearTowerAction₂)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_map_of_continuous)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F']

theorem preAll_map_symm (κ : F ≃* F') (h1 : Continuous κ) (h2 : Continuous κ.symm) {g n : ℕ} {α β : Fin g → F'}
    {x : Fin n → F'} (h : PreAll α β x) :
    PreAll (fun i => κ.symm (α i)) (fun i => κ.symm (β i)) (fun c => κ.symm (x c)) := by
  refine ⟨?_, fun P _ _ a b ξ hr => ?_⟩
  · have := congrArg κ.symm.toMonoidHom h.1
    simpa only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, map_one,
      MulEquiv.coe_toMonoidHom] using this
  · obtain ⟨t, ⟨t1, t2, t3, t4⟩, hu⟩ := h.2 P a b ξ hr
    refine ⟨t.comp κ.toMonoidHom, ⟨t1.comp_continuous h1, by simpa using t2, by simpa using t3, by simpa using t4⟩,
      fun s ⟨s1, s2, s3, s4⟩ => ?_⟩
    rw [← hu (s.comp κ.symm.toMonoidHom) ⟨s1.comp_continuous h2, s2, s3, s4⟩]
    ext f
    simp

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E]

theorem exists_curveQuotient_transport_along_kernelIso {ι : F →* E} {ι' : F' →* E} {pr : E →* Γ} (κ : F →* F') (hκ : Continuous κ)
    (hb : Function.Bijective κ) (hι : ∀ f : F, ι' (κ f) = ι f) {n g : ℕ} {x : Fin n → F} {y : Fin n → F'}
    {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → Place (Qb p) M}
    {S : Finset (Place (Qb p) M)} {ρ : GaM M →* F} {a : Γ →* RingAut M} {ε ε' : ℕ+ → Qb p}
    {Φ : E →* RingAut (CrossedProductExtension.Fx ρ)} (h : IsQuotW p ι pr x g M b S ρ a ε Φ) (hε : IsCompatiblePrimitiveRootSystem₃ ε')
    (hy : ∀ c : Fin n, ∃ γ : GaM M, NuA ε' (b c) γ ∧ IsConj (κ.comp ρ γ) (y c)) :
    ∃ Φ' : E →* RingAut (CrossedProductExtension.Fx (κ.comp ρ)), IsQuotW p ι' pr y g M b S (κ.comp ρ) a ε' Φ' := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, -⟩ := h
  have key : ∀ K : IntermediateField M (AlgebraicClosure M), K = CrossedProductExtension.Fx ρ → ∃ Φ' : E →* RingAut K,
      Function.Injective Φ' ∧ (∀ z : K, IsOpen {e : E | Φ' e z = z}) ∧
      (∀ (γ : GaM M) (z : K), ((Φ' (ι (ρ γ)) z : K) : AlgebraicClosure M) = γ z) ∧
      (∀ (e : E) (z : M), Φ' e (algebraMap M K z) = algebraMap M K (a (pr e) z)) ∧
      ∀ T : RingAut K, (∀ z : M, (∀ σ : Γ, a σ z = z) → T (algebraMap M K z) = algebraMap M K z) →
        ∃ e : E, Φ' e = T := by
    rintro _ rfl
    exact ⟨Φ, q8, q9, q10, q11, q12⟩
  obtain ⟨Φ', r1, r2, r3, r4, r5⟩ := key (CrossedProductExtension.Fx (κ.comp ρ))
    (congrArg IntermediateField.fixedField (MonoidHom.ker_comp_of_injective ρ κ hb.1))
  exact ⟨Φ', q1, q2, q3, hκ.comp q4, hb.2.comp q5, fun γ hγ => by rw [MonoidHom.comp_apply, q6 γ hγ, map_one], q7,
    r1, r2, fun γ z => by rw [MonoidHom.comp_apply, hι]; exact r3 γ z, r4, r5, hε, hy⟩
end

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
