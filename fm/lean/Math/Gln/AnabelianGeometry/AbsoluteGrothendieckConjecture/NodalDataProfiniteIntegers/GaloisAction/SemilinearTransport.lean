import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.KummerCocycleTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.FlagGroups

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (towerIsoInducesGroupIsos as_lt tower_semilinear_of_semilinear_of_over as_cyc_iff as_tau as_res as_res_val as_flip ac_Mu conjNormal_coe_ker_apply₂ ac_inc ac_D_mul ac_pi_mul ac_mu_mv ac_NE cj_trans_of_conj ac_g_eq)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ad_eps {ε : ℕ+ → Qb p} (hε : IsCompatiblePrimitiveRootSystem₃ ε) (σ : padicAbsGaloisGroup p) (m : ℕ+) (a : ProfiniteInt₂) :
    σ (ε m ^ ex a m) = ε m ^ ex (chA p σ * a) m := by
  rw [map_pow, rootSystem_map_eq_pow_profiniteCyclotomicChar hε, ← pow_mul, pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (profiniteInt_residue_mul_modEq _ _ m)]

variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'}
  {ι : F →* E} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π} {Θ : E ≃* E'} {φ : F ≃* F'}
  {ε : ℕ+ → Qb p} {σ : padicAbsGaloisGroup p}

theorem ad_tr (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hψ : ProPCurveIsomorphisms.Semi p σ ψ) (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) {c : J} {c' : J'}
    (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1) {w : F} {w' : F'}
    (hw : ∀ d : F, d ∈ Cyc w ↔ φ d ∈ Cyc w') {O : ValuationSubring (Fx C.π)} (hO : C.IsPlaceWithCyclicStabiliser ι c w O) :
    ∃ O' : ValuationSubring (Fx C'.π), C'.IsPlaceWithCyclicStabiliser ι' c' w' O' ∧ ∀ (s : C.M) (κ : E → ProfiniteInt₂), IsKummerCocycleAt C ε O s κ →
      IsKummerCocycleAt C' ε O' (ψ s) fun e' : E' => chA p σ * κ (Θ.symm e') := by
  obtain ⟨O', hT⟩ : ∃ O' : ValuationSubring (Fx C'.π), ∀ z : Fx C.π, z ∈ O ↔ T z ∈ O' :=
    ⟨O.comap (T.symm : Fx C'.π →+* Fx C.π), fun z => by simp⟩
  have hK : ∀ e : E, C.KeepsValuationSubring O e ↔ C'.KeepsValuationSubring O' (Θ e) := fun e => by
    unfold Cv.KeepsValuationSubring
    rw [T.surjective.forall]
    refine forall_congr' fun z => ?_
    rw [← hL.2.1 e z, ← hT, ← hT]
  refine ⟨O', ⟨?_, fun d => ?_⟩, fun s κ ⟨r, h1, h2⟩ => ⟨fun m => T (r m), fun m => ⟨?_, ?_, fun m' => ?_⟩, fun e he m => ?_⟩⟩
  · ext z
    obtain ⟨z, rfl⟩ := ψ.surjective z
    rw [← hb, ← hO.1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hL.1 z, ← hT]
  · obtain ⟨d, rfl⟩ := φ.surjective d
    rw [← hL.2.2, ← hK, hO.2, hw]
  · exact (map_ne_zero_iff T T.injective).2 (h1 m).1
  · have := (as_lt T hT _).1 (h1 m).2.1
    rwa [map_sub, map_div₀, map_pow, map_one, hL.1 s] at this
  · have := (as_lt T hT _).1 ((h1 m).2.2 m')
    rwa [map_sub, map_div₀, map_pow, map_one] at this
  · obtain ⟨e, rfl⟩ := Θ.surjective e
    have := (as_lt T hT _).1 (h2 e ((hK e).2 he) m)
    rw [map_sub, map_div₀, hL.2.1 e, tower_semilinear_of_semilinear_of_over hψ hL.1, ad_eps hε] at this
    simp only [MulEquiv.symm_apply_apply]
    exact this

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace E] in
theorem ad_g_over {pr' : E' →* padicAbsGaloisGroup p} {y' : J' → F'} {h' : ProfiniteInt₂} {g' : ℕ} (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g')
    (d : F') (o : C.OverT C' ψ T) : C.OverT C' ψ (T.trans (C'.Φ (ι' d))) := fun z => by
  rw [RingEquiv.trans_apply, o z, geometric_tower_act_algebraMap hC']

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace E] in
theorem ad_g_semi {pr' : E' →* padicAbsGaloisGroup p} {y' : J' → F'} {h' : ProfiniteInt₂} {g' : ℕ} (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g')
    (d : F') {σ' : padicAbsGaloisGroup p} (e : σ' = σ) (o : C.SemiT C' σ T) : C.SemiT C' σ' (T.trans (C'.Φ (ι' d))) := fun s => by
  rw [RingEquiv.trans_apply, o s, e]
  exact geometric_tower_act_algebraMap hC' _ _

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
