import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part19
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 600000 in
theorem complete_curve_weights_zero_one_atEveryPrime (p2 : 2 ≤ p) (K : Type) {Ω F : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] (ι : Ω →+* PadicAlgCl p) {C : IntermediateField Ω F} (cv : Cv C ∅) :
    ∃ t : Finset F, (∀ z ∈ t, z ∈ C) ∧ ∀ l : H1 p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)), rationalFormCombination Subtype.val (.single l 1) ∈ Submodule.span ℂ_[p] {ψ | (∃ c, rationalFormCombination (fun l : H1 p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)) => l.1) c = ψ) ∧ ∃ m ≤ 1, ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1,
      ∀ (a : RingAut F) (g : Ω → Ω), (∀ c, a (algebraMap Ω F c) = algebraMap Ω F (g c)) → (∀ c, ι (g c) = σ (ι c)) → (∀ z ∈ t, a z = z) → ∀ u v : Ge C, (∀ z, v.1 (a z) = a (u.1 z)) → ψ v = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ m * σ • ψ u} := by
  classical
  let _ : Algebra K F := ((algebraMap Ω F).comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω F := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨t, rfl⟩ := cv.1
  obtain ⟨k, _, cM⟩ := exists_finite_constants_cv_adjoin (k := K) t cv
  have : NumberField k := .of_module_finite K k
  have : IsAlgClosure k Ω := ⟨‹_›, inferInstance⟩
  obtain ⟨L, _, mL⟩ := exists_finiteDimensional_padic_field_containing (K := k) ι
  obtain ⟨D, -, cD, na, -⟩ := exists_Cv_commutator_not_le_Nu (p := p) cM ⟨L, _, _, fg_of_noetherian _, ⟨(ι.comp (algebraMap k Ω)).codRestrict L mL⟩⟩
  obtain ⟨Q, E, _, _, _, _, _, _, j, π, h, i, 𝓘, cj, ij, cπ, s₀, kπ, mc, ci, si, hj, hr⟩ := exists_curve_group_presentation (IsScalarTower.toAlgHom k Ω F) cD na
  obtain ⟨κ, hκ, W, G, df, dd⟩ := exists_conj_action_wg_and_dense_finite_atEveryPrime ι p2 cj ij cπ s₀ kπ ⟨F, _, _, ‹_›, _, D, _, h, i, mc, ci, si, hj, hr⟩
  have := cM.2.2.2.1
  have := cv.2.2.2.1
  have := compactSpace_Ge (adjoin k (t : Set F))
  obtain ⟨ρ, ρ', c1, c2, e1, e2⟩ := geometric_group_eq_of_algebraic_constants (k := k) (k' := Ω) (t := t) rfl
  obtain ⟨β, ⟨-, bs⟩, b2⟩ := exists_bijective_h1_pullback (p := p) h mc.2.1 mc.2.2.1 (mc.2.2.2.1.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ D hp.1))
  have pl : ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants k V ↔ IsPlaceTrivialOnConstants Ω V := fun V => and_congr_right fun _ => forall_congr' fun x => imp_congr_left (SurfaceActionWeightCriterion.isAlgebraic_iff_of_algebraic_base x).symm
  let J := h '' (MaxProPUnramifiedKernel (adjoin k (t : Set F)) ∅ p : Set _)
  have ck : ∀ e, Continuous (κ e) := fun e => (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (((cj.const_mul _).mul_const _).congr fun x => (hκ _ x).symm)
  have kc : ∀ s u v, v.1 = s * u.1 * s⁻¹ → h v = κ (i s) (h u) := fun s u v o => ij (by rw [hκ, hj, hj, o, map_mul, map_mul, map_inv])
  refine ⟨t, fun z m => subset_adjoin _ _ m, fun l => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1_mem.1 (in_nu (fun V => (pl V).1) ρ' c2 e2 l.2)
  obtain ⟨l₀, e⟩ := bs ⟨_, h1_mem.2 ⟨a1, a2, fun x o => a3 x (Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 o U ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v id⟩)⟩⟩
  replace e : ∀ x, l₀.1 (h x) = l.1 (ρ' x) := fun x => (b2 _ x).symm.trans (congrFun (congrArg Subtype.val e) x)
  obtain ⟨b1, b3, -⟩ := h1_mem.1 l₀.2
  let Θ : ∀ z : E × padicAbsGaloisGroup p, (Q → ℂ_[p]) →ₛₗ[MulSemiringAction.toRingHom _ ℂ_[p] z.2] Q → ℂ_[p] := fun z => ⟨⟨fun ψ x => z.2 • ψ (κ z.1⁻¹ x), fun _ _ => funext fun _ => smul_add z.2 _ _⟩, fun _ _ => funext fun _ => smul_mul' z.2 _ _⟩
  have := GrothendieckReductions.T.mem_span_eigenvectors_inter (𝓝 1 ⊓ 𝓟 (PairsOverPlace π ι)) _ Θ
    (fun z (m : {m : ℕ // m ≤ 1}) => zC p (padicCyclotomicChar z.2 : ℤ_[p]ˣ) ^ m.1) (fun z m => pow_ne_zero _ ((padicCyclotomicChar z.2).isUnit.map (zC p)).ne_zero) (Submodule.span _ (AbsoluteGenusZero.PadicComplexHoms p J)) (f := fun x => algebraMap _ ℂ_[p] (l₀.1 x))
    (fun z ψ m => Submodule.subset_span (let ⟨a, b, c⟩ := mem_hc_of_mem_span ⟨ψ, m⟩; ⟨(galoisExtendCompletion_continuous z.2).comp (a.comp (ck z.1⁻¹)), fun x y => (congrArg (z.2 • ψ ·) (map_mul _ x y)).trans ((congrArg _ (b _ _)).trans (smul_add _ _ _)), by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨s, w⟩ := si z.1⁻¹
      obtain ⟨y, u, v⟩ := (normal_map_Nu _ ∅ p).conj_mem _ ⟨x, o, rfl⟩ s
      exact (congrArg (z.2 • ·) (c _ ⟨y, u, w ▸ kc s x y v⟩)).trans (smul_zero _)⟩))
    (Submodule.subset_span ⟨(continuous_algebraMap _ _).comp b1, fun x y => by simp [b3], by rintro _ ⟨x, o, rfl⟩; exact (congrArg _ ((e x).trans (a3 x o))).trans (map_zero _)⟩)
    ((Submodule.span_le (p := (Submodule.span _ _).comap (LinearMap.funLeft _ _ fun x => (⟨x, trivial⟩ : (⊤ : OpenSubgroup Q))))).2 (by exact fun ψ ⟨_, _, m, m1, w⟩ => Submodule.subset_span ⟨⟨m, m1⟩, eventually_inf_principal.2 (w.mono fun z o u => funext fun x => o u _ _ (by simp))⟩)
      (W ⊤ (.mk' (fun x => .ofAdd (algebraMap ℚ_[p] ℂ_[p] (l₀.1 x))) fun x y => (congrArg (algebraMap _ ℂ_[p]) (b3 x y)).trans (map_add _ _ _)) ((continuous_algebraMap _ ℂ_[p]).comp (b1.comp continuous_subtype_val))))
  rw [show rationalFormCombination Subtype.val (.single l 1) = LinearMap.funLeft ℂ_[p] ℂ_[p] (h ∘ ρ) fun x => algebraMap _ ℂ_[p] (l₀.1 x) from funext fun x => by
    simp [rationalFormCombination, e, show ρ' (ρ x) = x from Subtype.ext (AlgEquiv.ext fun z => (e2 _ z).trans (e1 x z))]]
  refine (Submodule.span_le (p := (Submodule.span _ _).comap _)).2 (fun ψ k => ?_) this
  obtain ⟨o, m, w⟩ := k
  refine Submodule.subset_span ⟨?_, m.1, m.2, ?_⟩
  · obtain ⟨c, rfl⟩ := exists_woA_eq_of_mem_Hc df dd (mem_hc_of_mem_span ⟨ψ, o⟩)
    choose δ hδ using fun m : H1 p J => show ∃ m' : H1 p (MaxProPUnramifiedKernel (adjoin Ω (t : Set F)) ∅ p : Set (Ge _)), ∀ x, m'.1 x = m.1 (h (ρ x)) from ⟨⟨_, in_nu (fun V => (pl V).2) ρ c1 e1 (l := m.1 ∘ h)
      (let ⟨a, b, c⟩ := h1_mem.1 m.2; h1_mem.2 ⟨a.comp mc.2.1, fun x y => (congrArg m.1 (map_mul h x y)).trans (b _ _), fun x o => c _ ⟨x, o, rfl⟩⟩)⟩, fun _ => rfl⟩
    refine ⟨c.mapDomain δ, funext fun x => ?_⟩
    rw [LinearMap.funLeft_apply, rationalFormCombination, rationalFormCombination, Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Function.comp, hδ]
  obtain ⟨A, a, B, b, w⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := (1 : E)) (y := (1 : padicAbsGaloisGroup p)) ▸ eventually_inf_principal.1 w)
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 ((congrArg 𝓝 (map_one π)).ge ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (cπ.isClosedMap.isQuotientMap cπ s₀)).isOpenMap.image_mem_nhds a))
  filter_upwards [b, L.fixingSubgroup_isOpen.mem_nhds (one_mem _), (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image ι, fun _ => id⟩] with σ σ1 σ2 σ3 a g a1 a2 a3 u v uv
  let s : F ≃ₐ[adjoin k (t : Set F)] F := .ofRingEquiv (f := a) fun z => ringEquiv_fixes_adjoin_of_fixes_generators a _ (fun c : k => (a1 c).trans (congrArg _ (ι.injective ((a2 c).trans (σ2 ⟨_, mL c⟩))))) a3 z.1 z.2
  have sg : ∀ y, ι (π (i s) y) = σ (ι y) := fun y => (congrArg ι ((algebraMap Ω F).injective ((hr s y).trans (a1 y)))).trans (a2 y)
  obtain ⟨x, x1, x2⟩ := hS _ fun y m => ι.injective ((sg y).trans (σ3 _ (Finset.mem_image_of_mem ι m)))
  obtain ⟨q, x3⟩ := kπ.le (show x⁻¹ * i s ∈ π.ker by simp [x2])
  refine (congrFun (w x1 σ1 (show ∀ y, _ from x2 ▸ sg)) _).trans (congrArg (_ * σ • ·) (Eq.trans (congrArg ψ (ij ?_)) (conj_invariant_of_hasTopPowerWeightCofinally (mem_hc_of_mem_span ⟨ψ, o⟩) q _)))
  rw [hκ, Function.comp, kc s (ρ u) (ρ v) (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => (e1 _ _).trans ((uv z).trans (congrArg a (e1 u z).symm)))), hκ, map_mul, map_mul, map_inv, x3]
  simp [mul_assoc]

end ProPGrothendieck.MotivicMarkedExtensions.W
