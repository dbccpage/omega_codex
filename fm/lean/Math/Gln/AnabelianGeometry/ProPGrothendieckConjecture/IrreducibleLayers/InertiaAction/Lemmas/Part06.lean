import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.OpenPartToFrame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.DeepPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.FiniteOrbitOfLines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.WeightFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.TopRankClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.Main

noncomputable section
namespace ProPGrothendieck.IR.J2
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.CuspidalExtension (KernelConj j_kernelConj)
section
variable {V W R : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [CommRing R] [TopologicalSpace R] {ψ : V →* R} {ψ' : W →* R}
theorem comp_hom_mem_Zc (σ : W →* V) (hσ : Continuous σ) (e : ∀ y, ψ' y = ψ (σ y)) {c} (h : c ∈ ContinuousTwistedCocycles ψ) : c ∘ σ ∈ ContinuousTwistedCocycles ψ' :=
  (Submodule.span_le (p := (ContinuousTwistedCocycles ψ').comap (LinearMap.funLeft R R σ))).2 (fun c m => Submodule.subset_span ⟨m.1.comp hσ, fun u v => by
    simp only [LinearMap.funLeft_apply, map_mul, e, m.2]⟩) h
omit [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace R] in
theorem comp_hom_mem_Bc (σ : W →* V) (e : ∀ y, ψ' y = ψ (σ y)) {c} (h : c ∈ TwistedCoboundaries ψ) : c ∘ σ ∈ TwistedCoboundaries ψ' :=
  (Submodule.span_le (p := (TwistedCoboundaries ψ').comap (LinearMap.funLeft R R σ))).2 (fun c m => Submodule.subset_span (by
    obtain rfl : c = _ := m
    exact funext fun u => by simp only [LinearMap.funLeft_apply, e])) h
end
section
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] {G : Set (Q → Q)} {G' : Set (Q' → Q')} {O : Subgroup Q} {O' : Subgroup Q'}
  (ε : O' ≃* O) (h1 : Continuous ε) (h2 : Continuous ε.symm) (T : ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ε.symm ∘ k ∘ ε ∈ HomologyTrivialStabilizer₂ p G' O')
include h1 h2 T
theorem Ir_transfer : ActsIrreduciblyOnLayer p G O → ActsIrreduciblyOnLayer p G' O' := by
  rintro ⟨ψ, c, n, H⟩
  have e' : ∀ y, ψ y = ψ.comp ε.toMonoidHom (ε.symm.toMonoidHom y) := fun y => by simp
  have s : ∀ c : O' → ℂ_[p], (c ∘ ε.symm.toMonoidHom) ∘ ε.toMonoidHom = c := fun c => funext fun y => by simp
  refine ⟨ψ.comp ε.toMonoidHom, c.comp h1, fun h => n (MonoidHom.ext fun y => by rw [e', h]; rfl), fun W a b d => ?_⟩
  refine (H (W.comap (LinearMap.funLeft _ _ ε.toMonoidHom)) (fun c m => a (comp_hom_mem_Bc ε.toMonoidHom (fun _ => rfl) m)) (fun c m => ?_) fun k m c x => ?_).imp
    (fun h => le_antisymm (fun c m => ?_) a) fun h => le_antisymm b fun c m => ?_
  · convert comp_hom_mem_Zc ε.symm.toMonoidHom h2 e' (b m)
    exact funext fun y => by simp
  · have j : (c ∘ k) ∘ ε = (c ∘ ε) ∘ ε.symm ∘ k ∘ ε := funext fun y => by simp
    exact (j ▸ d _ (T k m) _ x : (c ∘ k) ∘ ε ∈ W)
  · rw [← s c]
    refine comp_hom_mem_Bc ε.toMonoidHom (fun _ => rfl) (h.le ?_)
    rwa [← s c] at m
  · rw [← s c]
    exact h.ge (comp_hom_mem_Zc ε.symm.toMonoidHom h2 e' m)
end
variable {p : ℕ} [Fact p.Prime]
theorem irreducibleOnCofinalLayers_of_semiconj {Q Q' : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] (φ : Q ≃ₜ* Q') {G : Set (Q → Q)} {G' : Set (Q' → Q')}
    (h : ∀ c ∈ G, ∃ c' ∈ G', ∀ y, c' (φ y) = φ (c y)) (gl : IrreducibleOnCofinalLayers p G) : IrreducibleOnCofinalLayers p G' := fun U => by
  obtain ⟨O, le, ch, ir⟩ := gl (U.comap φ.toMulEquiv.toMonoidHom φ.continuous)
  let O' := O.comap φ.symm.toMulEquiv.toMonoidHom φ.symm.continuous
  let ε : O'.toSubgroup ≃* O.toSubgroup :=
    { toFun y := ⟨φ.symm y, y.2⟩
      invFun y := ⟨φ y, show φ.symm (φ y) ∈ O by simpa using y.2⟩
      left_inv y := Subtype.ext (φ.apply_symm_apply _)
      right_inv y := Subtype.ext (φ.symm_apply_apply _)
      map_mul' a b := Subtype.ext (map_mul φ.symm _ _) }
  have c1 : Continuous ε := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have c2 : Continuous ε.symm := (φ.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨O', fun y m => ?_, fun k c y m => ?_, Ir_transfer ε c1 c2 ?_ ir⟩
  · have : φ (φ.symm y) ∈ U := le m
    simpa using this
  · have : φ.symm (k (φ (φ.symm y))) ∈ O := ch ((φ.toMulEquiv.trans k).trans φ.symm.toMulEquiv) (φ.symm.continuous.comp (c.comp φ.continuous)) _ m
    rwa [φ.apply_symm_apply] at this
  · rintro k ⟨⟨c, m, e⟩, f⟩
    obtain ⟨c', m', e'⟩ := h c m
    refine ⟨⟨c', m', fun y => ?_⟩, fun l cl y => (f (l.comp ε.symm.toMonoidHom) (cl.comp c2) (ε y)).trans (congrArg l (ε.symm_apply_apply y))⟩
    show φ (k (ε y)).1 = _
    rw [e, ← e']
    exact congrArg c' (φ.apply_symm_apply _)
theorem finiteIndex_and_noCyclicClassFixedByOpen : IR.IrreducibleLayersFiniteIndex ∧ IR.NoCyclicClassFixedByOpen :=
  have jm := IR.foxMatrixStatement_of_foxVector IR.foxVectorStatement_holds
  have gi := IR.gi_of IR.foxVectorStatement_holds jm IR.seriesVanishingAtTorsionPoints_holds
  have kl := IR.kl_of IR.foxVectorStatement_holds jm IR.seriesVanishingAtTorsionPoints_holds
  ⟨IR.irreducibleLayersFiniteIndex_of_gram IR.universalStatement_holds IR.foxVectorStatement_holds jm gi, IR.nf_of (IR.go_of IR.universalStatement_holds kl (IR.tt_of IR.universalStatement_holds IR.foxVectorStatement_holds jm gi kl IR.equalTracesIntertwiner_holds IR.powerSeriesNotNorm_holds) IR.layerProjectionFormula_holds (IR.fixedClassGivesDirection_of IR.foxVectorStatement_holds jm IR.abelianTowerOverLayer_holds (IR.dp_of IR.abelianTowerOverLayer_holds)))⟩
theorem exists_mem_openSubgroup_moving_conjClass {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (χ : Z.E →* ℤ_[p]ˣ) (cχ : Continuous χ) (hχ : ∀ e (u : ℤ_[p]ˣ), NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) u ↔ χ e = u) (χj : ∀ q, χ (Z.j q) = 1)
    (gz : GeometricKernelIrreducibleLayers Z) (x : Y.Q) (n : x ≠ 1) (U : OpenSubgroup Z.E) : ∃ e ∈ U, Z.pr e = 1 ∧ χ e = 1 ∧ ∀ q, Z.κ e x ≠ q * x * q⁻¹ := by
  obtain ⟨X, φ, hφ, R, pr, G, -, -, a, -, b, -, g0, g1, g2, g3, g4⟩ := exists_open_map_to_frame_irreducible IR.g0_holds IR.universalFrameExists_holds finiteIndex_and_noCyclicClassFixedByOpen.1 Z χ cχ hχ gz U
  obtain ⟨_, m, -, k⟩ := finiteIndex_and_noCyclicClassFixedByOpen.2 p _ G g1 g2 g3 g4 x n ⊤
  obtain ⟨e, rfl, o⟩ := g0 _ m
  obtain ⟨q, u, w, z⟩ := a e e.2
  have c : χ e = 1 := (b e).2.2.symm.trans (g3 m)
  rw [(b e).2.1, z, map_mul, kappa_j_eq_conj] at k
  refine ⟨u, w, by simpa [z, (Z.inn 1 q).2] using o, by simpa [z, χj] using c, fun y h => k (q * y) ?_⟩
  rw [MulAut.mul_apply, h, MulAut.conj_apply, show q * (y * x * y⁻¹) * q⁻¹ = q * y * x * (q * y)⁻¹ by group]
  exact self_mem_cyc₇ _
theorem faithfulQuotientNoFiniteOrbit_of : ProPGrothendieck.IR.J2.FaithfulQuotientNoFiniteOrbit := by
  rintro p _ Y Z W X m ⟨cm, -, -, ⟨φ, hφ⟩, hb⟩ gz -
  obtain ⟨χ, cχ, hχ⟩ := MarkedSurfaceGroups.hi_z Z
  obtain ⟨cj, ij, cp⟩ := Z.con
  have i1 := fun e q => (Z.inn e q).1
  have ck : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have eχ : ∀ e, χ e = X.χ (X.M.π (m e)) := fun e => by
    obtain ⟨c, c1, c2⟩ := hb e
    obtain rfl : c = Z.κ e := funext fun y => ij (by rw [c1, i1])
    exact (hχ e _).1 ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 c2)
  have k : ∀ e y, X.M.j (φ (Z.κ e y)) = m e * X.M.j (φ y) * (m e)⁻¹ := fun e y => by rw [← hφ, ← hφ, i1, map_mul, map_mul, map_inv]
  have d : ∀ e ∈ Z.pr.ker ⊓ χ.ker, m e ∈ GeometricImageCharacterKernel Z X m := fun e h => ⟨⟨e, h.1, rfl⟩, (eχ e).symm.trans h.2⟩
  refine ⟨fun q H ix h => .inl ?_, irreducibleOnCofinalLayers_of_semiconj φ ?_ (IR.g0_holds p Y (Z.κ '' (Z.pr.ker : Set Z.E)) (by rintro _ ⟨e, -, rfl⟩; exact ck.comp (.prodMk_right e)) (by rw [Set.image_image]; exact gz))⟩
  · obtain ⟨x, rfl⟩ := φ.surjective q
    by_contra n
    let S : Subgroup Z.E :=
      { carrier := {e | IsConj x (Z.κ e x)}
        one_mem' := show IsConj x _ by rw [map_one]; exact IsConj.refl x
        mul_mem' := fun {a b} u v => by
          show IsConj x _
          rw [map_mul]
          exact IsConj.trans u ((Z.κ a).toMonoidHom.map_isConj v)
        inv_mem' := fun {a} u => by
          have := (Z.κ a⁻¹).toMonoidHom.map_isConj u
          show IsConj x _
          refine IsConj.symm ?_
          simpa only [MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] using this }
    have cl : IsClosed (S : Set Z.E) := by
      have := (isCompact_range (f := fun y : Y.Q => y * x * y⁻¹) (by fun_prop)).isClosed.preimage (ck.comp (Continuous.prodMk_left x))
      convert this using 1
      ext e
      exact isConj_iff
    have le : H.comap m ≤ S := fun e o => by
      obtain ⟨y, r⟩ := h _ o
      obtain ⟨y, rfl⟩ := φ.surjective y
      refine isConj_iff.2 ⟨y, φ.injective (X.M.inj ?_)⟩
      rw [k]
      refine .trans ?_ (r ()).symm
      simp
    have : (S.subgroupOf (Z.pr.ker ⊓ χ.ker)).FiniteIndex := ⟨fun z => ix (by
      have := Subgroup.relIndex_eq_zero_of_le_left le z
      rw [Subgroup.relIndex_comap] at this
      exact Subgroup.relIndex_eq_zero_of_le_right (Subgroup.map_le_iff_le_comap.2 d) this)⟩
    obtain ⟨T, oT, eT⟩ := isOpen_induced_iff.1 (Subgroup.isOpen_of_isClosed_of_finiteIndex (S.subgroupOf (Z.pr.ker ⊓ χ.ker)) (cl.preimage continuous_subtype_val))
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT (eT.ge (one_mem _ : (1 : ↥(Z.pr.ker ⊓ χ.ker)) ∈ S.subgroupOf _))
    obtain ⟨e, a, b, c, f⟩ := exists_mem_openSubgroup_moving_conjClass Z χ cχ hχ (fun q => by rw [eχ, hφ, (X.M.ex _).2 ⟨_, rfl⟩, map_one]) gz x (fun o => n (by rw [o, map_one])) U.toOpenSubgroup
    obtain ⟨y, r⟩ := isConj_iff.1 (show e ∈ S from (Set.ext_iff.1 eT ⟨e, b, c⟩).1 (hU a))
    exact f y r.symm
  · rintro _ ⟨_, ⟨⟨e, o, rfl⟩, h⟩, rfl⟩
    exact ⟨_, ⟨m e, d e ⟨o, (hχ e 1).1 h⟩, rfl⟩, fun y => X.M.inj ((j_kernelConj _ _ _).trans (k e y).symm)⟩
theorem faithfulQuotientNoFiniteOrbit_holds : ProPGrothendieck.IR.J2.FaithfulQuotientNoFiniteOrbit := faithfulQuotientNoFiniteOrbit_of
end ProPGrothendieck.IR.J2
