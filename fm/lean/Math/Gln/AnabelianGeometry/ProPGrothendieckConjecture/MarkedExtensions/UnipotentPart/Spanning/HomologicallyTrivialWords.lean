import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.SurfaceGroupFibre.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.BorderedRegularity

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Matrix ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceGroupOuterActions.M ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceGroupOuterActions.Fr p}
theorem polynomial_degree_two_of_additive {f : Y.F} (c : Continuous f) (a : ∀ x y, f (x * y) = f x + f y) : SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ 2 f ∧ f 1 = 0 :=
  ⟨⟨c, fun l e _ => by
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 e
    ext q; simp [SurfaceGroupOuterActions.IteratedDifference₂, a]⟩, by simpa using a 1 1⟩
theorem b1_kill {w : SurfaceGroupOuterActions.GeometricWordSpace Y} {m δ} (s : HasLeadingTerm₃ w (m + 1) δ) (hd : ∀ i, δ i ∈ SurfaceGroupOuterActions.A.HomogeneousFreeAlgebraPart Y (m + 2)) {f : Y.F} (c : Continuous f) (a : ∀ x y, f (x * y) = f x + f y) : ev w f = 0 := by
  obtain ⟨l, -, h2⟩ := exists_dual_basis_additive_functions (Y := Y) an_holds₂ padicCharacterCoordinates_holds
  have g := (k0_of an_holds₂ p Y).2.2.1 w
  have u := polynomial_degree_two_of_additive c a
  rw [h2 _ ⟨g.2.2.2.1 ⊤ 2 f isOpen_univ u.1, (g.2.2.1 f (mem_evS_of_polynomialOnSubgroup an_holds₂ isOpen_univ u.1)).2.1⟩]
  refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _
  obtain ⟨ρ, r, r'⟩ := exists_triangular_representation_of_cocycle (K := ℚ_[p]) (S := ℂ_[p]) (1 : Y.Q →* ℂ_[p]) (c := f) (by simpa using a) 1
  have b : ∀ x : MonoidAlgebra ℚ_[p] Y.Q, (x.coeff.sum fun q r => r • f q) = MonoidAlgebra.lift ℚ_[p] _ _ ρ x 0 1 := fun x => by
    simp only [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, r, one_mul]
  rw [s _ (polynomialOnSubgroup_mono u.1 le_rfl (by omega)), b, ← AlgHom.comp_apply]
  generalize hF : (MonoidAlgebra.lift ℚ_[p] _ _ ρ).comp (FreeAlgebra.lift ℚ_[p] fun k => MonoidAlgebra.of ℚ_[p] Y.Q (Y.z k) - 1) = F
  have e : ∀ k, F (.ι _ k) = !![0, f (Y.z k); 0, 0] := fun k => by
    simp only [← hF, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, map_sub, map_one, MonoidAlgebra.lift_of]
    rw [r' (.id _ _) _ 0 (f (Y.z k)) (by simp) rfl]; simp
  have : F (δ i) ∈ (SurfaceGroupOuterActions.A.HomogeneousFreeAlgebraPart Y (m + 2)).map F.toLinearMap := ⟨_, hd i, rfl⟩
  rw [Submodule.map_pow, pow_add, Submodule.map_span, sq, Submodule.span_mul_span, (Submodule.span_eq_bot (s := _ * _)).2, Submodule.mul_bot, Submodule.mem_bot] at this
  · rw [this]; rfl
  · rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, _, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
    simp only [AlgHom.toLinearMap_apply, e]
    ext s t; fin_cases s <;> fin_cases t <;> simp
theorem b1_span (la : LA) (w : SurfaceGroupOuterActions.GeometricWordSpace Y) (n : ℕ) (hw : ∀ f : Y.F, Continuous f → (∀ x y, f (x * y) = f x + f y) → ev w f = 0) {f : Y.F} (hf : SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ (n + 2) f)
    (hq : ∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) :
    ev w f ∈ Submodule.span ℚ_[p] {h : Y.F | ∃ u ∈ Y.G, (∀ (l : Y.Q →ₜ* Multiplicative ℤ_[p]) x, l (Y.κ u x) = l x) ∧ h = f ∘ Y.κ u - f} := by
  obtain ⟨a1, a2⟩ := an_holds₂ p Y
  obtain ⟨b1, -, d, ρ, φ, ⟨cρ, tf⟩, li, sp, pl⟩ := a2 ⊤ (n + 2) isOpen_univ
  obtain ⟨Ψ, hΨ, inj⟩ : ∃ Ψ : (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] Y.F, (∀ v q, Ψ v q = algebraMap _ _ (∑ i, v i * φ i q)) ∧ Function.Injective Ψ :=
    ⟨(Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft _ ∘ₗ Fintype.linearCombination ℚ_[p] φ, fun v q => by simp [Fintype.linearCombination_apply],
      ((algebraMap ℚ_[p] ℂ_[p]).injective.comp_left).comp li.fintypeLinearCombination_injective⟩
  have p1 : ∀ v, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ (n + 2) (Ψ v) := fun v => by
    convert pl (fun _ _ _ => trivial) (algebraMap _ _ ∘ v) using 1
    ext q; simp [hΨ, cb, Algebra.smul_def, mul_comm]
  have p2 : ∀ f : Y.F, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ (n + 2) f → (∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → ∃ v, Ψ v = f := fun f h h' => by
    obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
    obtain ⟨x, e⟩ := sp f h
    refine ⟨π ∘ x, funext fun q => ?_⟩
    obtain ⟨t, ht⟩ := h' q
    have : π (algebraMap _ _ t) = t := LinearMap.congr_fun hπ t
    rw [hΨ, ← ht, ← this, ht, e]
    simp [cb, mul_comm]
  have p3 : ∀ e v, Ψ (ρ e *ᵥ v) = Ψ v ∘ Y.κ e⁻¹ := fun e v => funext fun q => by
    simp only [hΨ, Function.comp_apply, (tf _).2, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have : CompactSpace Y.G := isCompact_iff_compactSpace.1 Y.geo.2.1.isCompact
  have : Pf Y.G := {}
  obtain ⟨g, -, -, g3, -, g5⟩ := la p Y.G d (ρ.comp Y.G.subtype) Y.odd (cρ.comp continuous_subtype_val)
  have ce := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 inj)
  have lg : ∀ u : Y.G, ∃ A ∈ g, ∀ v, Ψ (A *ᵥ v) = SurfaceGroupOuterActions.ActionLogarithm u.1 (Ψ v) := fun u => by
    have t : ∀ v, Tendsto (fun k : ℕ => Ψ ((((p : ℚ_[p]) ^ k)⁻¹ • (ρ (u.1⁻¹ ^ p ^ k) - 1)) *ᵥ v)) atTop (𝓝 (SurfaceGroupOuterActions.ActionLogarithm u.1 (Ψ v))) := fun v => by
      obtain ⟨M, δ, h1, h2⟩ := b1 _ (p1 v)
      obtain ⟨_, -, _, h3⟩ := a1 δ h1
      refine tendsto_pi_nhds.2 fun q => ((h3 u.1 M _ h2).2.tendsto_at q).congr fun k => ?_
      rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, p3, inv_pow, inv_inv]
      simp [Algebra.smul_def]
    choose a ha using fun j : Fin d => ce.isClosed_range.mem_of_tendsto (t (Pi.single j 1)) (.of_forall fun k => ⟨_, rfl⟩)
    have t' : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (ρ (u.1⁻¹ ^ p ^ k) - 1)) atTop (𝓝 (of fun i j => a j i)) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
        exact (tendsto_pi_nhds.1 (ce.tendsto_nhds_iff.2 (ha j ▸ t (Pi.single j 1))) i).congr fun k => by rw [mulVec_single_one]; rfl
    exact ⟨_, g3 u⁻¹ _ t', fun v => tendsto_nhds_unique ((ce.continuous.comp (continuous_id.matrix_mulVec continuous_const)).continuousAt.tendsto.comp t') (t v)⟩
  choose L L1 L2 using lg
  choose x hx using fun u : {w : FreeMagma Y.E // HasGeometricBracket w} => li_of_an an_holds₂ p Y ⊤ (n + 2) u.1 isOpen_univ (SurfaceGroupOuterActions.B.hasGeometricLetter_of_hasGeometricBracket u.2)
  obtain ⟨A, A1, A2⟩ : ∃ A ∈ g, ∀ v, Ψ (A *ᵥ v) = ev w (Ψ v) := ⟨w.sum fun u c => c • (x u).sum fun e r => r • L e,
    sum_mem fun _ _ => g.smul_mem _ (sum_mem fun _ _ => g.smul_mem _ (L1 _)), fun v => by
      simp only [ev, Finsupp.sum, sum_mulVec, smul_mulVec, map_sum, map_smul, L2, hx _ _ (p1 v)]⟩
  let V : Submodule ℚ_[p] (Fin d → ℚ_[p]) := ⟨⟨⟨{v | ∀ x y, Ψ v (x * y) = Ψ v x + Ψ v y}, fun a b x y => by simp only [map_add, Pi.add_apply, a x y, b x y]; ring⟩, by simp⟩,
    fun c v a x y => by simp only [map_smul, Pi.smul_apply, a x y, smul_add]⟩
  have k := g5 V (fun e v a x y => by simp only [MonoidHom.comp_apply, p3, Function.comp_apply, map_mul, a _ _]) A A1 fun v a => inj (by rw [A2, hw _ (p1 v).1 a, map_zero])
  obtain ⟨v, rfl⟩ := p2 f hf hq
  rw [← A2]
  refine (Submodule.mem_comap (f := Ψ ∘ₗ (mulVecBilin ℚ_[p] ℚ_[p]).flip v) (x := A)).1 (Submodule.span_le.2 ?_ k)
  rintro _ ⟨e, he, rfl⟩
  refine Submodule.subset_span ⟨e.1⁻¹, inv_mem e.2, fun l q => ?_, by simp [p3]⟩
  have a : ∀ x y, zC p (l (x * y)).toAdd = zC p (l x).toAdd + zC p (l y).toAdd := by simp
  obtain ⟨s, hs⟩ := p2 (fun q => zC p (l q).toAdd) (polynomialOnSubgroup_mono (polynomial_degree_two_of_additive (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp
    (continuous_toAdd.comp l.continuous)) a).1 le_rfl le_add_self) fun q => ⟨_, rfl⟩
  have := congrFun ((p3 e s).symm.trans (congrArg Ψ (he s (show ∀ x y, _ by rw [hs]; exact a)))) q
  rw [hs] at this
  exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective this)
end ProPGrothendieck.MarkedExtensions₂.B
