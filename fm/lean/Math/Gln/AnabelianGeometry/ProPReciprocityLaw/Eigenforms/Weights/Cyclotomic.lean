import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Multiplier
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part03

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
open Filter Topology Function ProPGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SO (HasMultiplier₂)

variable {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {j : Y.Q →* E} {π : E →* Ω ≃ₐ[K] Ω}
  (hE : MotivicMarkedExtensions.T1.IsGaloisExtensionByGroup j π) {α : E →* MulAut Y.Q} (hα : ∀ e y, j (α e y) = e * j y * e⁻¹)
include hE hα

omit [NumberField K] in
theorem exists_galois_multiplier : ∃ μ : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ, Continuous μ ∧ ∀ e, HasMultiplier₂ (α e) (μ (π e)) := by
  obtain ⟨cj, inj, cπ, onto, ker⟩ := hE
  obtain ⟨μ, cont, hμ⟩ := exists_multiplier α <| (cj.isClosedEmbedding inj).isInducing.continuous_iff.2 <| by
    simp only [comp_def, hα]
    fun_prop
  obtain ⟨ν, hν⟩ : ∃ ν : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ, ∀ e, ν (π e) = μ e := by
    refine ⟨π.liftOfSurjective onto ⟨μ, fun e he => ?_⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
    obtain ⟨d, rfl⟩ := ker.le he
    have : α (j d) = MulAut.conj d := MulEquiv.ext fun y => inj (by simp [hα])
    exact cupProduct_multiplier_unique (hμ _) (this ▸ cupProduct_multiplier_conj d)
  exact ⟨ν, (cπ.isClosedMap.isQuotientMap cπ onto).continuous_iff.2 (cont.congr fun e => (hν e).symm),
    fun e => hν e ▸ hμ e⟩

theorem multiplier_on_inertia {μ : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ} (hμ : ∀ e, HasMultiplier₂ (α e) (μ (π e)))
    (weights : MonodromyTensorLemmas.E.HasWeightsZeroOne₃ p j π) : MotivicMarkedExtensions.X.IsTrivialOrChiOnInertia μ := by
  intro ι
  obtain ⟨cj, inj, cπ, onto, ker⟩ := hE
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := ι.charZero
  let N := MotivicMarkedExtensions.pairsOverEmbedding π ι
  have : CompactSpace N := isCompact_iff_compactSpace.1 (MotivicMarkedExtensions.isClosed_pairsOverEmbedding ι cπ).isCompact
  have : MeasureValuedCocycles.Pf N := {}
  let j' : Y.Q →* N := ((MonoidHom.inl _ _).comp j).codRestrict _ fun d y =>
    congrArg (fun s : Ω ≃ₐ[K] Ω => ι (s y)) (ker.ge ⟨d, rfl⟩)
  let α' : N →* MulAut Y.Q := α.comp ((MonoidHom.fst _ _).comp N.subtype)
  let r : N →* padicAbsGaloisGroup p := (MonoidHom.snd _ _).comp N.subtype
  have ker' (z) (h : r z = 1) : z ∈ j'.range :=
    (ker.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun h _)) : π z.1.1 = 1)).imp
      fun d e => Subtype.ext (Prod.ext e (Eq.symm h))
  have action : MotivicMarkedExtensions.W.IsFiniteIndexLocalAction j' α' r := ⟨Y.odd, fun U h _ => Y.pro ⟨U, h⟩, (cj.prodMk continuous_const).subtype_mk _,
    fun a b e => inj (congrArg (·.1.1) e), continuous_snd.comp continuous_subtype_val,
    by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact MotivicMarkedExtensions.isOpen_snd_image_pairsOverEmbedding ι onto, rfl,
    fun e d => Subtype.ext (Prod.ext (hα e.1.1 d) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)), .of_forall ker',
    fun e h => ⟨0, by simpa using ker' e h⟩⟩
  obtain ⟨m, hm, near⟩ := MotivicMarkedExtensions.X.eventually_eq_cyclotomicChar_pow_of_closed action (weights ι N α' rfl fun z => hα _) (fun e => μ (π e.1.1))
    (.of_forall fun e => (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 (hμ e.1.1).2)
  rw [nhds_subtype_eq_comap, eventually_comap] at near
  have isOpenMap : IsOpenMap π :=
    (MonoidHom.isOpenQuotientMap_of_isQuotientMap (cπ.isClosedMap.isQuotientMap cπ onto)).isOpenMap
  have near := (isOpenMap.prodMap IsOpenMap.id).image_mem_nhds (x := (1, 1)) near
  rw [Prod.map_apply, map_one] at near
  refine ⟨m, hm, mem_of_superset near ?_⟩
  rintro _ ⟨z, hz, rfl⟩ above inertia
  exact (hz ⟨z, above⟩ rfl inertia).trans
    (congrArg (· ^ m) (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω (π z.1)) z.2.toRingEquiv above))

omit [MeasureValuedCocycles.Pf E] in
theorem multiplier_at_frobenius {μ : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ} (hμ : ∀ e, HasMultiplier₂ (α e) (μ (π e)))
    (pure : MonodromyTensorLemmas.E.AuxiliaryRootCondition p j π) : MotivicMarkedExtensions.X.DominatesAtConjugates μ := by
  intro T U hU
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ K Ω
  obtain ⟨c, pure⟩ := pure ⊤ T _ (hE.2.2.1.tendsto' 1 1 π.map_one hU)
  obtain ⟨A, hA, hc⟩ := exists_valuationSubring c
  obtain ⟨φ, q, hq, -, cyclotomic, pure⟩ := pure A hA hc
  obtain ⟨ι⟩ := (MarkedExtensions₂.M.nonempty_Qb_ringEquiv_complex p).map (·.toRingHom)
  have size : MotivicMarkedExtensions.X.nm ι (cyclotomicCharacter Ω p φ) = q := by simp [MotivicMarkedExtensions.X.nm, cyclotomic]
  refine ⟨ι, φ, size ▸ Nat.one_lt_cast.2 hq, fun τ hτ => ?_⟩
  obtain ⟨e, he, conj, pure⟩ := pure τ hτ
  have root {γ} (ne : γ ≠ 0) (h : IsEigenvalue ⊤ (α e) γ) :
      ∃ β : PadicAlgCl p, γ⁻¹ = algebraMap _ _ β ∧ ∀ ι : PadicAlgCl p →+* ℂ, ‖ι β‖ ^ 2 * q = 1 :=
    pure γ⁻¹ <| h.imp fun l ⟨hl, hl', h⟩ => ⟨hl, hl', fun x y hy =>
      (eq_inv_mul_iff_mul_eq₀ ne).2 (h x y (hE.2.1 (hy.trans (hα _ _).symm))).symm⟩
  obtain ⟨γ, δ, product, hγ, hδ⟩ := exists_eigenvalues (hμ e)
  obtain ⟨γ₀, δ₀⟩ := mul_ne_zero_iff.1 (product.trans_ne ((μ (π e)).isUnit.map (zC p)).ne_zero)
  obtain ⟨⟨a, ea, ha⟩, b, eb, hb⟩ := And.intro (root γ₀ hγ) (root δ₀ hδ)
  have one : algebraMap ℚ_[p] (PadicAlgCl p) (μ (π e) : ℤ_[p]) * a * b = 1 := by
    refine (algebraMap _ ℂ_[p]).injective ?_
    rw [map_mul, map_mul, ← ea, ← eb, map_one, mul_assoc, ← mul_inv, mul_inv_eq_one₀ (mul_ne_zero γ₀ δ₀)]
    exact product.symm
  refine ⟨π e, he, conj, size.trans_le (MotivicMarkedExtensions.X.le_of_sq_mul_le_one_of_mul_mul_eq_one (norm_nonneg _) (norm_nonneg _) q.cast_nonneg (norm_nonneg _)
    (ha ι).le (hb ι).le ?_)⟩
  simpa only [MotivicMarkedExtensions.X.nm, map_mul, norm_mul, map_one, norm_one] using congrArg (‖ι ·‖) one

theorem exists_cyclotomic (norm : MotivicMarkedExtensions.X.EtaNormClaim) (pure : MonodromyTensorLemmas.E.AuxiliaryRootCondition p j π) (weights : MonodromyTensorLemmas.E.HasWeightsZeroOne₃ p j π) :
    ∃ μ, MotivicMarkedExtensions.T1.K.ActsOnSecondHomologyBy₃ μ j π Y.a Y.b ∧ ∀ᶠ σ in 𝓝 1, μ σ = MeasureValuedCocycles.cy p K Ω σ := by
  obtain ⟨μ, cont, hμ⟩ := exists_galois_multiplier hE hα
  refine ⟨μ, ⟨cont, fun e s hs => ?_⟩, norm p K Ω μ Y.odd cont (multiplier_on_inertia hE hα hμ weights)
    (multiplier_at_frobenius hE hα hμ pure)⟩
  obtain rfl : s = α e := funext fun y => hE.2.1 ((hs y).trans (hα e y).symm)
  exact (hμ e).2

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
