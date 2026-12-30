import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.MainPart02


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [hp : Fact p.Prime] {K Ω Q E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [ac : IsAlgClosure K Ω] [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E]
  {j : Q →* E} {π : E →* (Ω ≃ₐ[K] Ω)} (ι : Ω →+* PadicAlgCl p)

theorem exists_curve_action_over_finite_padic_field_atEveryPrime (p2 : 2 ≤ p) (inj : Function.Injective j) (ex : ∀ e, π e = 1 → ∃ q, j q = e) {𝓘} (G : IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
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
  obtain ⟨r, C', hr, mc'⟩ := markedGroupConstantExtension_holds_atEveryPrime p Ω Ω' F Q ι J _ _ C₁ _ _ p2 hJ mc₁ cv₁ e₁
  obtain ⟨L, fd, cv₂⟩ := exists_finite_constants_cv_adjoin (k := L₀) _ cv₁
  have m : ∀ a, (ι.comp (algebraMap K Ω)) a ∈ L := fun a => L.algebraMap_mem ⟨_, m₀ a⟩
  have := mc.1.2.2.2.1
  refine ⟨L.restrictScalars _, FiniteDimensional.trans ℚ_[p] L₀ L, action_over_larger_constants (L := L) j π inj ex θ h i hj hθ ι J hJ _ (fun z o => ?_) cv₂ (ρ.comp r) (fun u z => (congrArg J (hρ _ _)).trans (hr u z)) mc'⟩
  rw [Finset.coe_image, ← adjoin_image_adjoin (RingHom.codRestrict _ L m) J fun c => (congrArg J (θ.commutes c)).symm.trans (hJ _)]
  exact subset_adjoin _ _ ⟨z, ht.ge o, rfl⟩

theorem exists_conj_action_fc_at_place_atEveryPrime (p2 : 2 ≤ p) (inj : Function.Injective j) (ex : π.ker = j.range) {𝓘} (G : IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) : ∃ κ : E →* MulAut Q, (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
    MarkedSurfaceGroups.ActsAsOnCurve p (κ.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype)) (·.1.2) Set.univ {p} 𝓘 := by
  have : j.range.Normal := ex ▸ inferInstance
  let κ := (MulAut.congr (MonoidHom.ofInjective inj).symm).toMonoidHom.comp (MulAut.conjNormal (H := j.range))
  have k : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => MonoidHom.apply_ofInjective_symm inj _
  obtain ⟨L, f, F, _, _, _, M, C, θ, h, mc, w⟩ := exists_curve_action_over_finite_padic_field_atEveryPrime ι p2 inj (fun e o => ex.le o) G
  exact ⟨κ, k, L, f, F, _, _, ‹_›, M, C, θ, h, mc, fun s σ c a ⟨z, _, b, d⟩ => w s σ c a ⟨z.1.1, fun y => (z.2 y).trans (congrFun b _).symm, d ▸ k _⟩⟩

theorem exists_conj_action_wg_and_dense_finite_atEveryPrime (p2 : 2 ≤ p) (cj : Continuous j) (inj : Function.Injective j) (c : Continuous π) (s : Function.Surjective π) (ex : π.ker = j.range) {𝓘} (G : IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) :
    ∃ κ : E →* MulAut Q, (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·.1) Prod.snd (PairsOverPlace π ι) ∧ ∃ S : Set Q, S.Finite ∧ Dense (Subgroup.closure S : Set Q) := by
  obtain ⟨κ, k, f⟩ := exists_conj_action_fc_at_place_atEveryPrime ι p2 inj ex G
  have : CompactSpace (pairsOverEmbedding π ι) := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι c).isCompact
  have W := (MarkedSurfaceGroups.arithmeticGroup_holds_atEveryPrime p Q (pairsOverEmbedding π ι) (((MonoidHom.inl _ _).comp j).codRestrict _ fun q y => by simp [show π (j q) = 1 from ex.ge ⟨q, rfl⟩]) (κ.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype)) ((MonoidHom.snd _ _).comp (pairsOverEmbedding π ι).subtype) p2 ((cj.prodMk continuous_const).subtype_mk _)
    (fun a b e => inj (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι s) rfl (fun e q => Subtype.ext (Prod.ext (k e.1.1 q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)))
    (fun z o => (ex.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun o _)))).imp fun q e => MulEquiv.ext fun x => inj ((k _ _).trans (by simp [e]))) 𝓘 f).1
  refine ⟨κ, k, fun O l u => Submodule.span_mono ?_ (W O l u), by
    obtain ⟨_, _, _, _, _, _, _, _, θ, _, H, -⟩ := f
    obtain ⟨_, _, _, _, _, _, _, _, _, S, -⟩ := MarkedSurfaceGroups.exists_arithmetic_group_of_curve₂_atEveryPrime p2 H θ
    exact ⟨_, ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _), S.dense⟩⟩
  rintro ψ ⟨a, b, m, d, e⟩
  refine ⟨a, b, m, d, ?_⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at e
  exact e.mono fun z w o => w ⟨z, o⟩ rfl trivial

end ProPGrothendieck.MotivicMarkedExtensions
