import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.FrattiniQuotient

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.SO.F ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries IsActionOnCohomology)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
section
variable {V W R : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [CommRing R] [TopologicalSpace R] {ψ : V →* R} {ψ' : W →* R}
theorem comp_hom_mem_cocycles (σ : W →* V) (hσ : Continuous σ) (e : ∀ y, ψ' y = ψ (σ y)) {c} (h : c ∈ ContinuousTwistedCocycles ψ) : c ∘ σ ∈ ContinuousTwistedCocycles ψ' :=
  (Submodule.span_le (p := (ContinuousTwistedCocycles ψ').comap (LinearMap.funLeft R R σ))).2 (fun c m => Submodule.subset_span ⟨m.1.comp hσ, fun u v => by
    simp only [LinearMap.funLeft_apply, map_mul, e, m.2]⟩) h
omit [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace R] in
theorem comp_hom_mem_coboundaries (σ : W →* V) (e : ∀ y, ψ' y = ψ (σ y)) {c} (h : c ∈ TwistedCoboundaries ψ) : c ∘ σ ∈ TwistedCoboundaries ψ' :=
  (Submodule.span_le (p := (TwistedCoboundaries ψ').comap (LinearMap.funLeft R R σ))).2 (fun c m => Submodule.subset_span (by
    obtain rfl : c = _ := m
    exact funext fun u => by simp only [LinearMap.funLeft_apply, e])) h
theorem tw_hc (σ : W →* V) (hσ : Continuous σ) (e : ∀ y, ψ' y = ψ (σ y)) :
    ∃ f : IR.TwistedFirstCohomology ψ →ₗ[R] IR.TwistedFirstCohomology ψ', ∀ (c : ContinuousTwistedCocycles ψ) (c' : ContinuousTwistedCocycles ψ'), c'.1 = c.1 ∘ σ → f (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' :=
  ⟨Submodule.mapQ _ _ ((LinearMap.funLeft R R σ).restrict fun _ => comp_hom_mem_cocycles σ hσ e) fun _ m => comp_hom_mem_coboundaries σ e m, fun c c' h =>
    congrArg Submodule.Quotient.mk (Subtype.ext h.symm)⟩
theorem tw_on (ε : W ≃* V) (h1 : Continuous ε) (h2 : Continuous ε.symm) (e : ∀ y, ψ' y = ψ (ε y)) {k A} (h : IsActionOnCohomology ψ k A) :
    ∃ B, IsActionOnCohomology ψ' (ε.symm ∘ k ∘ ε) B ∧ ∀ a : R, LinearMap.det (a • 1 - B) = LinearMap.det (a • 1 - A) := by
  have e' : ∀ y, ψ y = ψ' (ε.symm y) := fun y => by rw [e, ε.apply_symm_apply]
  obtain ⟨f, hf⟩ := tw_hc ε.toMonoidHom h1 e
  obtain ⟨g, hg⟩ := tw_hc ε.symm.toMonoidHom h2 e'
  let F : IR.TwistedFirstCohomology ψ ≃ₗ[R] IR.TwistedFirstCohomology ψ' := LinearEquiv.ofLinearMap f g (LinearMap.ext fun x => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.comp_apply, hg c ⟨_, comp_hom_mem_cocycles ε.symm.toMonoidHom h2 e' c.2⟩ rfl]
      exact hf _ _ (funext fun y => by simp)) (LinearMap.ext fun x => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.comp_apply, hf c ⟨_, comp_hom_mem_cocycles ε.toMonoidHom h1 e c.2⟩ rfl]
      exact hg _ _ (funext fun y => by simp))
  refine ⟨F.conj A, fun c => ?_, fun a => ?_⟩
  · obtain ⟨c', a, b⟩ := h ⟨_, comp_hom_mem_cocycles ε.symm.toMonoidHom h2 e' c.2⟩
    refine ⟨⟨_, comp_hom_mem_cocycles ε.toMonoidHom h1 e c'.2⟩, congrArg (· ∘ ε) a, ?_⟩
    show f (A (g _)) = _
    rw [hg c ⟨_, comp_hom_mem_cocycles ε.symm.toMonoidHom h2 e' c.2⟩ rfl, b]
    exact hf _ _ rfl
  · rw [show a • (1 : Module.End R (IR.TwistedFirstCohomology ψ')) - F.conj A = F.conj (a • 1 - A) by
      rw [map_sub, map_smul]
      congr 2
      exact (LinearEquiv.conj_id F).symm]
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc]
    exact LinearMap.det_conj _ F
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U B B' : Subgroup Y.Q} {u : MulAut Y.Q}
theorem liesOverRationalPointOutside_mono {r : ℕ} {c : Fin r → U} (le : B ≤ B') (h : SO.U.HasRootsOnCharacters U u B c) : SO.U.HasRootsOnCharacters U u B' c := fun k' ψ A a e cψ n z on =>
  h k' ψ A a e cψ n (fun y m => z (le m)) on
theorem trivialMod_mono (le : B ≤ B') (h : Kb U u B) : Kb U u B' := ⟨h.1, fun y => ⟨(h.2 y).1, fun m => le ((h.2 y).2 m)⟩⟩
variable (κ : MulAut Y.Q) (cκ : Continuous κ)
theorem apply_mem_map_mulAut_iff {y : Y.Q} : κ y ∈ U.map κ.toMonoidHom ↔ y ∈ U := Subgroup.mem_map_iff_mem κ.injective
include cκ
theorem trivialMod_map_conj (h : Kb U u B) : Kb (U.map κ.toMonoidHom) (κ * u * κ⁻¹) (B.map κ.toMonoidHom) := by
  refine ⟨(cκ.comp h.1).comp (continuous_inv_mulAut_of_t2 cκ), fun y => ?_⟩
  obtain ⟨y, rfl⟩ := κ.surjective y
  have e : (κ * u * κ⁻¹) (κ y) = κ (u y) := by simp
  rw [e, apply_mem_map_mulAut_iff, apply_mem_map_mulAut_iff]
  exact ⟨(h.2 y).1, fun m => ⟨_, (h.2 y).2 m, by simp⟩⟩
theorem tw_tr {r : ℕ} {c : Fin r → U} (h : SO.U.HasRootsOnCharacters U u B c) : SO.U.HasRootsOnCharacters (U.map κ.toMonoidHom) (κ * u * κ⁻¹) (B.map κ.toMonoidHom) fun i => ⟨κ (c i), (apply_mem_map_mulAut_iff κ).2 (c i).2⟩ := by
  intro k'' ψ'' A'' a e cψ n z on
  let ε : U ≃* U.map κ.toMonoidHom := κ.subgroupMap U
  have c1 : Continuous ε := (cκ.comp continuous_subtype_val).subtype_mk _
  have c2 : Continuous ε.symm := by
    refine ((continuous_inv_mulAut_of_t2 cκ).comp continuous_subtype_val).subtype_mk (fun y => ?_) |>.congr fun y => ?_
    · obtain ⟨x, m, e⟩ := y.2
      show κ⁻¹ y.1 ∈ U
      rw [← e]; simpa using m
    · apply ε.injective
      rw [ε.apply_symm_apply]
      refine Subtype.ext ?_
      show κ (κ⁻¹ y.1) = y.1
      simp
  obtain ⟨A, oA, dA⟩ := tw_on (ψ' := ψ''.comp ε.toMonoidHom) ε c1 c2 (fun _ => rfl) on
  rw [← dA a, h (ε.symm ∘ k'' ∘ ε) (ψ''.comp ε.toMonoidHom) A a (fun y => ?_) (cψ.comp c1) (fun o => n (MonoidHom.ext fun y => ?_)) (fun y m => z ?_) oA]
  · rfl
  · apply κ.injective
    have : κ ((ε.symm (k'' (ε y)) : U) : Y.Q) = ((ε (ε.symm (k'' (ε y))) : U.map κ.toMonoidHom) : Y.Q) := rfl
    rw [Function.comp_apply, Function.comp_apply, this, ε.apply_symm_apply, e]
    show (κ * u * κ⁻¹) (κ y.1) = κ (u y.1)
    simp
  · have := DFunLike.congr_fun o (ε.symm y)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ε.apply_symm_apply] at this
  · exact ⟨y.1, m, rfl⟩
end ProPGrothendieck.SO.A
