import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [hp : Fact p.Prime] {K Ω Q E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [ac : IsAlgClosure K Ω] [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E]
  {j : Q →* E} {π : E →* (Ω ≃ₐ[K] Ω)} (ι : Ω →+* PadicAlgCl p)
theorem exists_finiteDimensional_padic_field_containing : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ ∀ a, ι (algebraMap K Ω a) ∈ L := by
  obtain ⟨b, hb⟩ := fg_top ℚ K
  let f : K →+* PadicAlgCl p := ι.comp (algebraMap K Ω)
  have : Finite (f '' b) := (b.finite_toSet.image f).to_subtype
  exact ⟨adjoin ℚ_[p] (f '' b), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun a =>
    (adjoin_image_adjoin (algebraMap ℚ ℚ_[p]) f (fun c => by simp) (b : Set K)).le (subset_adjoin _ _ ⟨a, hb.ge trivial, rfl⟩)⟩
theorem exists_curve_action_over_finite_padic_field (p2 : p ≠ 2) (inj : Function.Injective j) (ex : ∀ e, π e = 1 → ∃ q, j q = e) {𝓘} (G : IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
    IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) c => ∃ e, (∀ y, ι (π e y) = σ (ι y)) ∧ ∀ x, j (c x) = e * j x * e⁻¹ := by
  classical
  obtain ⟨Ω', _, _, _, M, C, θ, h, i, mc, -, -, hj, hθ⟩ := G
  have := ac.1
  obtain ⟨L₀, _, m₀⟩ := exists_finiteDimensional_padic_field_containing (K := K) ι
  let _ : Algebra Ω Ω' := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω Ω' := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := change_of_constants_adjoin (k' := Ω) mc ht
  obtain ⟨F, _, _, _, J, hJ, cv, -⟩ := exists_constant_extension_trdeg_one (K := Ω') ι
  have e₁ : adjoin (PadicAlgCl p) (t.image J : Set F) = adjoin _ (J '' adjoin Ω (t : Set Ω')) := by rw [adjoin_image_adjoin ι J hJ, Finset.coe_image]
  have cv₁ : Cv (adjoin (PadicAlgCl p) (t.image J : Set F)) ∅ := e₁ ▸ cv _ ⟨mc₁.1.1, mc₁.1.2.1, mc₁.1.2.2.1, mc₁.1.2.2.2.1, Set.finite_empty⟩
  obtain ⟨r, C', hr, mc'⟩ := markedGroupConstantExtension_holds p Ω Ω' F Q ι J _ _ C₁ _ _ p2 hJ mc₁ cv₁ e₁
  obtain ⟨L, fd, cv₂⟩ := exists_finite_constants_cv_adjoin (k := L₀) _ cv₁
  have m : ∀ a, (ι.comp (algebraMap K Ω)) a ∈ L := fun a => L.algebraMap_mem ⟨_, m₀ a⟩
  have := mc.1.2.2.2.1
  refine ⟨L.restrictScalars _, FiniteDimensional.trans ℚ_[p] L₀ L, action_over_larger_constants (L := L) j π inj ex θ h i hj hθ ι J hJ _ (fun z o => ?_) cv₂ (ρ.comp r) (fun u z => (congrArg J (hρ _ _)).trans (hr u z)) mc'⟩
  rw [Finset.coe_image, ← adjoin_image_adjoin (RingHom.codRestrict _ L m) J fun c => (congrArg J (θ.commutes c)).symm.trans (hJ _)]
  exact subset_adjoin _ _ ⟨z, ht.ge o, rfl⟩
variable (π) in
def pairsOverEmbedding : Subgroup (E × padicAbsGaloisGroup p) := ⟨⟨⟨PairsOverPlace π ι, fun {a b} u v y => by simpa [u _] using congrArg a.2 (v y)⟩, fun y => by simp⟩, fun {a} u y => a.2.injective (by rw [← u]; simp)⟩
theorem isClosed_pairsOverEmbedding (c : Continuous π) : IsClosed (pairsOverEmbedding π ι : Set (E × padicAbsGaloisGroup p)) := by
  change IsClosed {z : E × padicAbsGaloisGroup p | ∀ y, ι (π z.1 y) = z.2 (ι y)}
  exact (Set.ofPred_forall fun y (z : E × padicAbsGaloisGroup p) => ι (π z.1 y) = z.2 (ι y)).symm ▸ isClosed_iInter fun y => ⟨(((SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ y).comp_continuous (c.comp continuous_fst)).prodMk ((SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ (ι y)).comp_continuous continuous_snd)) {z | ι z.1 = z.2}ᶜ⟩
theorem isOpen_snd_image_pairsOverEmbedding (s : Function.Surjective π) : IsOpen (Prod.snd '' (pairsOverEmbedding π ι : Set (E × padicAbsGaloisGroup p))) := by
  obtain ⟨L, _, m⟩ := exists_finiteDimensional_padic_field_containing (K := K) ι
  refine Subgroup.isOpen_mono (H₂ := (pairsOverEmbedding π ι).map (.snd _ _)) (fun σ o => ?_) L.fixingSubgroup_isOpen
  obtain ⟨g, w⟩ := f0_res (K := K) ι σ.toRingEquiv fun a => o ⟨_, m a⟩
  exact (s g).elim fun e u => ⟨(e, σ), show ∀ y, _ from u ▸ w, rfl⟩
theorem exists_conj_action_fc_at_place (p2 : p ≠ 2) (inj : Function.Injective j) (ex : π.ker = j.range) {𝓘} (G : IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) : ∃ κ : E →* MulAut Q, (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
    MarkedSurfaceGroups.ActsAsOnCurve p (κ.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype)) (·.1.2) Set.univ {p} 𝓘 := by
  have : j.range.Normal := ex ▸ inferInstance
  let κ := (MulAut.congr (MonoidHom.ofInjective inj).symm).toMonoidHom.comp (MulAut.conjNormal (H := j.range))
  have k : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => MonoidHom.apply_ofInjective_symm inj _
  obtain ⟨L, f, F, _, _, _, M, C, θ, h, mc, w⟩ := exists_curve_action_over_finite_padic_field ι p2 inj (fun e o => ex.le o) G
  exact ⟨κ, k, L, f, F, _, _, ‹_›, M, C, θ, h, mc, fun s σ c a ⟨z, _, b, d⟩ => w s σ c a ⟨z.1.1, fun y => (z.2 y).trans (congrFun b _).symm, d ▸ k _⟩⟩
theorem exists_conj_action_wg_and_dense_finite (p2 : p ≠ 2) (cj : Continuous j) (inj : Function.Injective j) (c : Continuous π) (s : Function.Surjective π) (ex : π.ker = j.range) {𝓘} (G : IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) :
    ∃ κ : E →* MulAut Q, (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·.1) Prod.snd (PairsOverPlace π ι) ∧ ∃ S : Set Q, S.Finite ∧ Dense (Subgroup.closure S : Set Q) := by
  obtain ⟨κ, k, f⟩ := exists_conj_action_fc_at_place ι p2 inj ex G
  have : CompactSpace (pairsOverEmbedding π ι) := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι c).isCompact
  have W := (MarkedSurfaceGroups.arithmeticGroup_holds p Q (pairsOverEmbedding π ι) (((MonoidHom.inl _ _).comp j).codRestrict _ fun q y => by simp [show π (j q) = 1 from ex.ge ⟨q, rfl⟩]) (κ.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype)) ((MonoidHom.snd _ _).comp (pairsOverEmbedding π ι).subtype) p2 ((cj.prodMk continuous_const).subtype_mk _)
    (fun a b e => inj (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι s) rfl (fun e q => Subtype.ext (Prod.ext (k e.1.1 q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)))
    (fun z o => (ex.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun o _)))).imp fun q e => MulEquiv.ext fun x => inj ((k _ _).trans (by simp [e]))) 𝓘 f).1
  refine ⟨κ, k, fun O l u => Submodule.span_mono ?_ (W O l u), by
    obtain ⟨_, _, _, _, _, _, _, _, θ, _, H, -⟩ := f
    obtain ⟨_, _, _, _, _, _, _, _, _, S, -⟩ := MarkedSurfaceGroups.exists_arithmetic_group_of_curve₂ p2 H θ
    exact ⟨_, ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _), S.dense⟩⟩
  rintro ψ ⟨a, b, m, d, e⟩
  refine ⟨a, b, m, d, ?_⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at e
  exact e.mono fun z w o => w ⟨z, o⟩ rfl trivial
theorem curveAtEachPlace_holds : CurveAtEachPlace₂ := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 _ 𝓘 ι G
  obtain ⟨κ, k, f⟩ := exists_conj_action_fc_at_place ι p2 X.inj (Subgroup.ext X.ex) G
  exact ⟨pairsOverEmbedding _ ι, _, isClosed_pairsOverEmbedding ι X.π.continuous, le_rfl, isOpen_snd_image_pairsOverEmbedding ι X.surj, fun z => ⟨fun o => ((X.ex _).1 (AlgEquiv.ext fun y => ι.injective ((o.1 y).trans (DFunLike.congr_fun o.2 _)))).imp fun d e => Prod.ext e.symm o.2,
    by rintro ⟨d, rfl⟩; exact ⟨fun y => congrArg ι (DFunLike.congr_fun ((X.ex _).2 ⟨d, rfl⟩) y), rfl⟩⟩, fun z => k _, f⟩
theorem markedExtensionsExist_holds : MarkedExtensionsExist := fun p k hp p2 h => by
  have := Fact.mk hp
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨P, E, _, _, _, _, _, _, X, c⟩ := puncturedLineExample_holds p k ℚ (AlgebraicClosure ℚ) p2
  exact h p 0 (k + 2) ℚ _ P E X p2 (by omega) rfl rfl rfl c
end ProPGrothendieck.MotivicMarkedExtensions
