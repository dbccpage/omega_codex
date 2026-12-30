import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.RestrictionField.PlaceStabilizerGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {V : Place k M} {O O' : ValuationSubring (AlgebraicClosure M)}

theorem as_conj (h : O.comap (algebraMap M (AlgebraicClosure M)) = V.1)
    (h' : O'.comap (algebraMap M (AlgebraicClosure M)) = V.1) :
    ∃ g : GaM M, ∀ z : AlgebraicClosure M, z ∈ O ↔ g z ∈ O' := by
  obtain ⟨ε, hε⟩ := exists_compatible_primitiveRoots 2 k
  exact (inertia_image_finite_pGroup 2 k M (AlgebraicClosure M) ε V hε).2.1 O O' h h'

theorem inertia_conj_of_valuationSubring_iff {γ g : GaM M} (h : CurveSurfaceGroup.Ine V O γ) (h' : O'.comap (algebraMap M (AlgebraicClosure M)) = V.1)
    (hg : ∀ z : AlgebraicClosure M, z ∈ O ↔ g z ∈ O') : CurveSurfaceGroup.Ine V O' (g * γ * g⁻¹) := ⟨h', fun z => by
  obtain ⟨z, rfl⟩ := g.surjective z
  show _ ↔ g (γ (g.symm (g z))) ∈ O'
  rw [g.symm_apply_apply, ← hg, ← hg]
  exact h.2 z⟩

theorem conjProcyclic_of_canonicalGenerators {ε ε' : ℕ+ → k} (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hε' : IsCompatiblePrimitiveRootSystem₃ ε') {γ γ' : GaM M} (h : NuA ε V γ) (h' : NuA ε' V γ') :
    ConjCyc γ γ' := by
  obtain ⟨O, h1, h2⟩ := h
  obtain ⟨O', h3, h4⟩ := h'
  obtain ⟨g, hg⟩ := as_conj h1.1 h3.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  have cl : ∀ a : GaM M, IsClosed (Cyc a : Set (GaM M)) := fun a => Subgroup.isClosed_topologicalClosure _
  refine ⟨g, le_antisymm (Malnormality.procyclic_le_of_isClosed₄ (cl _) ?_) (Malnormality.procyclic_le_of_isClosed₄ (cl _) (ProLQuotientsDensityOne.RestrictionField.qc_gen hε' h3 h4 (inertia_conj_of_valuationSubring_iff h1 h3.1 hg).2))⟩
  rw [CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc]
  have := inertia_conj_of_valuationSubring_iff (g := g⁻¹) h3 h1.1 fun z => by
    obtain ⟨z, rfl⟩ := g.surjective z
    show _ ↔ g.symm (g z) ∈ O
    rw [g.symm_apply_apply, hg]
  simpa using ProLQuotientsDensityOne.RestrictionField.qc_gen hε h1 h2 this.2

theorem as_pow {ε : ℕ+ → k} (hε : IsCompatiblePrimitiveRootSystem₃ ε) {γ δ : GaM M} (hγ : CurveSurfaceGroup.Ine V O γ)
    (hn : ∀ (t : M) (m : ℕ+) (r : AlgebraicClosure M), IsUnif V t →
      r ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t →
      γ r = algebraMap M (AlgebraicClosure M) (algebraMap k M (ε m)) * r)
    (hδ : CurveSurfaceGroup.Ine V O δ) {P : Type} [Group P] (φ : GaM M →* P) (hφ : IsLocallyConstant φ) (m : ℕ+) (a : ℕ)
    (hm : φ γ ^ (m : ℕ) = 1) {t : M} (ht : IsUnif V t) {r : AlgebraicClosure M}
    (hr : r ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t)
    (hd : δ r = algebraMap k (AlgebraicClosure M) (ε m ^ a) * r) : φ δ = φ γ ^ a := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow m.pos.ne'] at hr
    exact ht.1 ((algebraMap M (AlgebraicClosure M)).injective (by rw [← hr, map_zero]))
  have h1 : IsOpen {v : GaM M | v r = r} := stabilizer_isOpen_of_isIntegral (K := M) r
  have h2 : IsOpen {v : GaM M | φ v = φ δ ∧ (δ⁻¹ * v) r = r} :=
    (hφ.isOpen_fiber _).inter (h1.preimage (continuous_const.mul continuous_id))
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  have h3 : δ ∈ closure (Submonoid.powers γ : Set (GaM M)) := by
    have := ProLQuotientsDensityOne.RestrictionField.qc_gen hε hγ hn hδ.2
    rw [Submonoid.coe_powers, ← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers]
    exact this
  obtain ⟨_, ⟨v1, v2⟩, i, rfl⟩ := mem_closure_iff.1 h3 _ h2 ⟨rfl, by simp⟩
  have v3 : (γ ^ i) r = δ r := by
    conv_rhs => rw [← v2, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
  have v4 := hn t m r ht hr
  rw [← IsScalarTower.algebraMap_apply] at v4
  rw [pow_apply_eq_algebraMap_pow_mul v4, hd] at v3
  have v5 : i ≡ a [MOD m] := by
    have := eq_of_algebraMap_mul_eq hr0 v3
    rwa [(hε.1 m).isOfFinOrder m.pos.ne' |>.pow_eq_pow_iff_modEq, ← (hε.1 m).eq_orderOf] at this
  rw [← v1, map_pow, pow_eq_pow_mod i hm, pow_eq_pow_mod a hm, v5]
end

theorem as_mod (p : ℕ) [Fact p.Prime] : Mod_Cut p := by
  classical
  refine ⟨fun M _ _ _ _ _ n b => ?_, fun g n => ?_⟩
  · have := infinite_places (k := Qb p) (F := M)
    obtain ⟨V⟩ : Nonempty (Place (Qb p) M) := inferInstance
    obtain ⟨O, hO⟩ := CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := AlgebraicClosure M) V.1
    obtain ⟨G1, s, h1, -, h2, h3, -⟩ := w86_Sec p M (AlgebraicClosure M) (Finset.univ.image b) ∅ V O ⊤ hO isOpen_univ
    obtain ⟨a, ha⟩ := as_restr s h2.2.1
    have hi := (algebraMap M (AlgebraicClosure M)).injective
    refine ⟨G1, a, h1, fun σ => ⟨fun c => hi (by rw [← ha, h2.1]), fun c z => h3 (b c) (by simp) σ z _ (ha σ z)⟩,
      fun z => ?_⟩
    obtain ⟨U, u1, u2⟩ := h2.2.2 (algebraMap M _ z)
    let St : Subgroup G1 := (MulAction.stabilizer (RingAut M) z).comap a
    have : U.subgroupOf G1 ≤ St := fun σ hσ => hi (by
      show algebraMap M _ (a σ z) = _
      rw [← ha, u2 σ hσ])
    exact Subgroup.isOpen_mono this (u1.preimage continuous_subtype_val)
  · obtain ⟨M, _, _, _, _, _, rfl⟩ := instEx (k := Qb p) g
    have := infinite_places (k := Qb p) (F := M)
    exact ⟨M, _, _, inferInstance, _, inferInstance, fun c => Infinite.natEmbedding (Place (Qb p) M) c, rfl,
      fun c c' h => Fin.ext ((Infinite.natEmbedding _).injective h)⟩

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
