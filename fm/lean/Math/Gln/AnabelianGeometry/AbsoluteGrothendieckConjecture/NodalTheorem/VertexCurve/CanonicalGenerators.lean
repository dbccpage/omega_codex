import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.ProcyclicGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RootsOfUnityAtCusps.InertiaGenerators

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps (nu_ne)

theorem exists_canonicalGenerators_of_generator_change (hL : Lift_Cut) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {n : ℕ} (h1 : 1 ≤ n) {b : Fin n → Place k M} {ρ : GaM M →* F} (hc : Continuous ρ)
    {x y : Fin n → F} (hxy : Cyc y = Cyc x) {ε : ℕ+ → k} (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    (h : ∀ c : Fin n, ∃ γ : GaM M, NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)) :
    ∃ ε' : ℕ+ → k, IsCompatiblePrimitiveRootSystem₃ ε' ∧ ∀ c : Fin n, ∃ γ : GaM M, NuA ε' (b c) γ ∧ IsConj (ρ γ) (y c) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  choose γ hγ hu using h
  choose O hO hact using hγ
  choose u hu using fun c : Fin n => isConj_iff.1 (hu c).symm
  have e1 : ρ.compLeft (Fin n) γ = u * x * u⁻¹ := funext fun c => (hu c).symm
  obtain ⟨δ, hδ, hw⟩ := hL (Fin n → GaM M) (Fin n → F) (ρ.compLeft (Fin n)) γ (u * y * u⁻¹)
    (continuous_pi fun c => hc.comp (continuous_apply c))
    (Subgroup.ext fun z => by rw [e1, mem_cyc_conj_iff_conj_mem_cyc, mem_cyc_conj_iff_conj_mem_cyc, hxy])
  choose a ha1 ha2 using fun m : ℕ+ => VertexGroupPresentation₂.procyclicGeneratorExponent_holds (Fin n → GaM M) γ δ m m.pos hδ
  have hev : ∀ (c : Fin n) {u w : Fin n → GaM M}, u ∈ Cyc w → u c ∈ Cyc (w c) := fun c _ _ h =>
    CuspGroups₂.grp_map_mem (Pi.evalMonoidHom (fun _ : Fin n => GaM M) c) (continuous_apply c) h
  have hv : ∀ (c : Fin n) (t : M) (m : ℕ+) (r : AlgebraicClosure M), IsUnif (b c) t →
      r ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t →
      δ c r = algebraMap k (AlgebraicClosure M) (ε m ^ a m) * r := fun c t m r ht hr => by
    have h2 := hact c t m r ht hr
    rw [← IsScalarTower.algebraMap_apply] at h2
    have h0 : IsClosed (MulAction.stabilizer (GaM M) r : Set (GaM M)) := isClosed_setOf_algEquiv_apply (F := M) r fun w => w = r
    have h6 := hev c (ha2 m)
    rw [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, Pi.pow_apply] at h6
    have h3 := procyclic_le_of_isClosed₄ h0 (a := γ c ^ (m : ℕ)) (by
      show (γ c ^ (m : ℕ)) r = r
      rw [pow_apply_eq_algebraMap_pow_mul h2, (hε.1 m).pow_eq_one, map_one, one_mul]) h6
    have h4 : (δ c * (γ c ^ a m)⁻¹) r = r := h3
    have h5 : δ c = δ c * (γ c ^ a m)⁻¹ * γ c ^ a m := by group
    rw [h5, AlgEquiv.mul_apply, pow_apply_eq_algebraMap_pow_mul h2, map_mul, algEquiv_fixes_constant, h4]
  refine ⟨fun m => ε m ^ a m, ⟨fun m => (hε.1 m).pow_of_coprime _ (ha1 m), fun m m' => ?_⟩,
    fun c => ⟨δ c, ⟨O c, ⟨(hO c).1, ?_⟩, fun t m r ht hr => ?_⟩, ?_⟩⟩
  · let c0 : Fin n := ⟨0, h1⟩
    obtain ⟨t, ht⟩ := exists_isUnif_thm (b c0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) (m * m').pos
    have hr' : (r ^ (m' : ℕ)) ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t := by
      rw [← pow_mul, mul_comm, ← PNat.mul_coe, hr]
    refine eq_of_algebraMap_mul_eq (nu_ne m.pos ht.1 hr') ?_
    rw [← hv c0 t m _ ht hr', map_pow (δ c0), hv c0 t _ r ht hr, mul_pow, map_pow]
  · have h0 : IsClosed (valuationRingStabiliser (F := M) (O c) : Set (GaM M)) := isClosed_stabilisesValuationRing (O c)
    exact procyclic_le_of_isClosed₄ h0 (hO c).2 (hev c (hδ ▸ self_mem_procyclic δ : δ ∈ Cyc γ))
  · rw [hv c t m r ht hr, IsScalarTower.algebraMap_apply k M (AlgebraicClosure M)]
  · exact (isConj_iff.2 ⟨u c, (congrFun hw c).symm⟩).symm

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂
