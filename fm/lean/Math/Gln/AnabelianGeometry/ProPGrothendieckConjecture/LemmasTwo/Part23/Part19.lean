import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Induction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerCovering.KummerCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part06.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_woA_eq_of_mem_Hc {G : Type} [Group G] [TopologicalSpace G] {D S : Set G} (f : D.Finite) (d : Dense (Subgroup.closure D : Set G)) {ψ} (h : ψ ∈ AbsoluteGenusZero.PadicComplexHoms p S) : ∃ c, rationalFormCombination (fun l : H1 p S => l.1) c = ψ := by
  let W := Submodule.span ℚ_[p] (ψ '' D)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (f.image ψ)
  have m : ∀ x, ψ x ∈ W := fun x => (W.closed_of_finiteDimensional.preimage h.1).closure_subset_iff.2 ((Subgroup.closure_le (W.toAddSubgroup.toSubgroup.comap (.mk' (fun x : G => Multiplicative.ofAdd (ψ x)) h.2.1))).2 fun y o => Submodule.subset_span ⟨y, o, rfl⟩) (d x)
  let b := finBasis ℚ_[p] W
  have l : ∀ a, (fun x => b.coord a ⟨_, m x⟩) ∈ H1 p S := fun a => h1_mem.2 ⟨(b.coord a).continuous_of_finiteDimensional.comp (h.1.subtype_mk m), fun x y =>
    (congrArg (b.coord a) (show (⟨_, m (x * y)⟩ : W) = ⟨_, m x⟩ + ⟨_, m y⟩ from Subtype.ext (h.2.1 x y))).trans (map_add _ _ _), fun x o => (congrArg (b.coord a) (show (⟨_, m x⟩ : W) = 0 from Subtype.ext (h.2.2 x o))).trans (map_zero _)⟩
  refine ⟨∑ a, .single ⟨_, l a⟩ (b a), funext fun x => Eq.trans ?_ (congrArg W.subtype (b.sum_repr ⟨_, m x⟩))⟩
  simp only [rationalFormCombination, map_sum, Finsupp.linearCombination_single, Finset.sum_apply, map_smul]
  exact Finset.sum_congr rfl fun a _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm
theorem mul_smul_sum_smul_eq {I : Type} (s : Finset I) (σ : padicAbsGaloisGroup p) (q : I → ℚ_[p]) (d : I → ℂ_[p]) (x : ℂ_[p]) : x * σ • ∑ l ∈ s, q l • d l = ∑ l ∈ s, q l • (x * σ • d l) := by
  rw [show σ • ∑ l ∈ s, q l • d l = ∑ l ∈ s, σ • (q l • d l) from map_sum (MulSemiringAction.toRingHom _ ℂ_[p] σ) _ _]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]; exact congrArg _ ((map_mul (MulSemiringAction.toRingHom _ ℂ_[p] σ) _ _).trans (congrArg (· * _) (padicAbsGalois_smul_algebraMap _ _)))
theorem exists_Cv_commutator_not_le_Nu {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} {C₀} (cv : Cv M C₀) (s : ProPGrothendieck.IsSubPadic p k) :
    ∃ C ⊇ C₀, Cv M C ∧ ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M C p ∧ ∃ V, IsPlaceTrivialOnConstants k V ∧ V.comap (algebraMap M F) ∈ C := by
  have := cv.2.2.2.1
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (cv.2.1 ▸ one_ne_zero : Algebra.trdeg k M ≠ 0)).transcendental
  choose V v w using fun n : Fin 3 => ProPGrothendieck.FourPuncturedLine.K.exists_place_valuation_lt_one_of_transcendental₂ (k := k) (w := t.1 - n) fun a => ht (isAlgebraic_iff.2 (by simpa using a.add (isAlgebraic_natCast n)))
  have f := cv.2.2.2.2.union (Set.finite_range fun n => (V n).comap (algebraMap M F))
  have c : Cv M _ := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, f⟩
  have i : Injective fun n => (V n).comap (algebraMap M F) := fun a b e => by_contra fun o => by
    have u := (V b).valuation.map_sub_lt ((V b).mem_nonunits_iff (x := t.1 - a).1 ((V b).mem_nonunits_iff_or.2 (((V a).mem_nonunits_iff_or.1 ((V a).mem_nonunits_iff.2 (w a))).imp_right (mt (SetLike.ext_iff.1 e (t - a)⁻¹).2)))) (w b)
    rw [sub_sub_sub_cancel_left, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at u
    exact u.elim (fun u => o (Fin.ext (Nat.cast_injective (sub_eq_zero.1 u)).symm)) fun u => u ((v b).2 _ ((isAlgebraic_natCast _).sub (isAlgebraic_natCast _)).inv)
  obtain ⟨x, y, n⟩ := (threePuncturedLineNonabelianQuotient_holds p k F M _ c).2.2 s ((by simp : 3 = (Set.univ : Set (Fin 3)).ncard).trans_le (Set.ncard_le_ncard_of_injOn (fun n => (V n).comap (algebraMap M F)) (fun n _ => ⟨.inr ⟨n, rfl⟩,
    fun e => (v n).1 (valuationSubring_eq_top_of_isAlgebraic (A := M) _ fun z => e.ge (ValuationSubring.mem_top z)), fun c => (v n).2 _ (isAlgebraic_algebraMap c)⟩) i.injOn (f.subset fun _ => And.left)))
  exact ⟨_, Set.subset_union_left, c, fun o => n (o (Subgroup.commutator_mem_commutator trivial trivial)), _, v 0, .inr ⟨0, rfl⟩⟩
set_option maxHeartbeats 600000 in
theorem complete_curve_weights_zero_one (p2 : p ≠ 2) (K : Type) {Ω F : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] (ι : Ω →+* PadicAlgCl p) {C : IntermediateField Ω F} (cv : Cv C ∅) :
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
  obtain ⟨κ, hκ, W, G, df, dd⟩ := exists_conj_action_wg_and_dense_finite ι p2 cj ij cπ s₀ kπ ⟨F, _, _, ‹_›, _, D, _, h, i, mc, ci, si, hj, hr⟩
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
