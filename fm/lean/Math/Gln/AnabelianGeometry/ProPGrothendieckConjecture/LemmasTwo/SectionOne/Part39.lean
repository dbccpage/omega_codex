import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [hp : Fact p.Prime]
def rationalFormCombination {V G : Type} (φ : V → G → ℚ_[p]) : (V →₀ ℂ_[p]) →ₗ[ℂ_[p]] G → ℂ_[p] := Finsupp.linearCombination _ fun v x => algebraMap _ _ (φ v x)
theorem rationalFormCombination_apply {V G : Type} (φ : V → G → ℚ_[p]) (c : V →₀ ℂ_[p]) (x) : rationalFormCombination φ c x = ∑ v ∈ c.support, φ v x • c v := by simp [rationalFormCombination, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def, mul_comm]
theorem exists_rationalFormCombination_eq {G : Type} [Group G] [TopologicalSpace G] {D : Set G} (f : D.Finite) (d : Dense (Subgroup.closure D : Set G)) {ψ} (h : ψ ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set G)) : ∃ c, rationalFormCombination (fun l : H1 p (∅ : Set G) => l.1) c = ψ := by
  let W := Submodule.span ℚ_[p] (ψ '' D)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (f.image ψ)
  have m : ∀ x, ψ x ∈ W := fun x => (W.closed_of_finiteDimensional.preimage h.1).closure_subset_iff.2 ((Subgroup.closure_le (W.toAddSubgroup.toSubgroup.comap (.mk' (fun x : G => Multiplicative.ofAdd (ψ x)) h.2.1))).2 fun y o => Submodule.subset_span ⟨y, o, rfl⟩) (d x)
  let b := finBasis ℚ_[p] W
  have l : ∀ a, (fun x => b.coord a ⟨_, m x⟩) ∈ H1 p (∅ : Set G) := fun a => h1_mem.2 ⟨(b.coord a).continuous_of_finiteDimensional.comp (h.1.subtype_mk m), fun x y =>
    (congrArg (b.coord a) (show (⟨_, m (x * y)⟩ : W) = ⟨_, m x⟩ + ⟨_, m y⟩ from Subtype.ext (h.2.1 x y))).trans (map_add _ _ _), fun _ o => o.elim⟩
  refine ⟨∑ a, .single ⟨_, l a⟩ (b a), funext fun x => Eq.trans ?_ (congrArg W.subtype (b.sum_repr ⟨_, m x⟩))⟩
  simp only [rationalFormCombination, map_sum, Finsupp.linearCombination_single, Finset.sum_apply, map_smul]
  exact Finset.sum_congr rfl fun a _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm
theorem sum_linear_smul_eq_of_sum_smul_eq {G I : Type} {V : Submodule ℚ_[p] (G → ℚ_[p])} (T : V →ₗ[ℚ_[p]] ℚ_[p]) {s : Finset I} {l l' : I → V} {c c' : I → ℂ_[p]} (h : ∀ x, ∑ i ∈ s, (l i).1 x • c i = ∑ i ∈ s, (l' i).1 x • c' i) :
    ∑ i ∈ s, T (l i) • c i = ∑ i ∈ s, T (l' i) • c' i := eval_apply_injective ℚ_[p] (LinearMap.ext fun τ => by
  simpa [mul_comm] using congrArg T (show ∑ i ∈ s, τ (c i) • l i = ∑ i ∈ s, τ (c' i) • l' i from Subtype.ext (funext fun x => by simpa [mul_comm] using congrArg τ (h x))))
theorem exists_bijective_h1_pullback {G Q : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group Q] [TopologicalSpace Q] [T2Space Q] (h : G →* Q) (hc : Continuous h) (hs : Function.Surjective h) {N : Subgroup G} (hk : h.ker = N) :
    ∃ β : H1 p (∅ : Set Q) →ₗ[ℚ_[p]] H1 p (N : Set G), Function.Bijective β ∧ ∀ l x, (β l).1 x = l.1 (h x) := by
  let β : H1 p (∅ : Set Q) →ₗ[ℚ_[p]] H1 p (N : Set G) := (LinearMap.funLeft _ _ h).restrict fun l o => h1_mem.2 ⟨(h1_mem.1 o).1.comp hc, fun x y => (congrArg l (map_mul h x y)).trans ((h1_mem.1 o).2.1 _ _),
    fun x m => (congrArg l (hk.ge m)).trans (by simpa using (h1_mem.1 o).2.1 1 1)⟩
  have bs : Function.Surjective β := fun l => by
    obtain ⟨a, b, c⟩ := h1_mem.1 l.2
    let m := h.liftOfSurjective hs ⟨.mk' (fun x => Multiplicative.ofAdd (l.1 x)) b, fun x o => c x (hk.le o)⟩
    have e : (fun x => (m x).toAdd) ∘ h = l.1 := funext fun x => congrArg Multiplicative.toAdd (h.liftOfRightInverse_comp_apply _ _ _ x)
    exact ⟨⟨fun x => (m x).toAdd, h1_mem.2 ⟨(hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 (e ▸ a), map_mul m, fun _ o => o.elim⟩⟩, Subtype.ext e⟩
  exact ⟨β, ⟨fun l m e => Subtype.ext (hs.injective_comp_right (congrArg Subtype.val e)), bs⟩, fun _ _ => rfl⟩
theorem exists_curve_group_presentation {k Ω F : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} {C} (θ : Ω →ₐ[k] F) (cv : Cv M C) (na : ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M C p) :
    ∃ (Q E : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : Q →* E) (π : E →* (Ω ≃ₐ[k] Ω)) (h : Ge M →* Q) (i : (F ≃ₐ[M] F) →* E) (𝓘 : _), Continuous j ∧ Function.Injective j ∧
      Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ IsHyperbolicCurveProGroup p {p} 𝓘 M C h ∧ Continuous i ∧ Function.Surjective i ∧ (∀ s, j (h s) = i s.1) ∧ ∀ s y, θ (π (i s) y) = s (θ y) := by
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have := normal_map_Nu M C p
  choose r hr using fun s : F ≃ₐ[M] F => f0_res (K := k) θ.toRingHom s.toRingEquiv fun a => (congrArg s (θ.commutes a)).trans ((s.commutes (algebraMap k M a)).trans (θ.commutes a).symm)
  replace hr : ∀ s y, θ (r s y) = s (θ y) := hr
  let π₀ : (F ≃ₐ[M] F) →* (Ω ≃ₐ[k] Ω) := .mk' r fun a b => AlgEquiv.ext fun y => θ.injective (by simp [hr])
  have c₀ : Continuous π₀ := continuous_of_continuousAt_one _ fun W o => ((mem_nhds_one_galois_iff_exists_finset W).1 (map_one π₀ ▸ o)).elim fun S w => (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image θ, fun s u => w _ fun y m => θ.injective ((hr s y).trans (u _ (Finset.mem_image_of_mem θ m)))⟩
  obtain ⟨ε, hε⟩ := SurfaceActionWeightCriterion.exists_algEquiv_algebraicClosure_eq_algHom θ
  have s₀ : Function.Surjective π₀ := fun σ => by
    have : IsAlgClosed (algebraicClosure k F) := IsAlgClosure.isAlgClosed k
    have : CharZero (algebraicClosure k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
    exact ((restrictionToConstantsOpenSurjective_holds k F M C cv).2.2.2.1 (ε.autCongr σ)).imp fun s u => AlgEquiv.ext fun y => θ.injective ((hr s y).trans (by simpa [hε] using u (ε y)))
  have k₀ : ∀ s, π₀ s = 1 ↔ s ∈ Ge M := fun s => ⟨fun o => (mem_Ge_iff_fixes_algebraic M s).2 fun x a => (ε.surjective ⟨x, mem_algebraicClosure_iff.2 a⟩).elim fun y e => by
    rw [← show θ y = x from (hε y).symm.trans (congrArg _ e), ← hr]; exact congrArg θ (DFunLike.congr_fun o y), fun o => AlgEquiv.ext fun y => θ.injective ((hr s y).trans ((mem_Ge_iff_fixes_algebraic M s).1 o _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)))⟩
  let N := (MaxProPUnramifiedKernel M C p).map (Ge M).subtype
  have : IsClosed (N : Set (F ≃ₐ[M] F)) := (IsClosed.isCompact (by rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun V o => V.isClosed_of_isOpen o.2.1)).image continuous_subtype_val |>.isClosed
  let π := QuotientGroup.lift N π₀ fun s o => (k₀ s).2 (Subgroup.map_subtype_le _ o)
  have cπ : Continuous π := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 c₀
  let h : Ge M →* π.ker := ((QuotientGroup.mk' N).comp (Ge M).subtype).codRestrict _ fun s => (k₀ s).2 s.2
  have hc : Continuous h := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective h := fun ⟨e, o⟩ => (QuotientGroup.mk_surjective e).elim fun s w => ⟨⟨s, (k₀ s).1 (by subst w; exact o)⟩, Subtype.ext w⟩
  have hk : h.ker = MaxProPUnramifiedKernel M C p := Subgroup.ext fun s => Subtype.ext_iff.trans ((QuotientGroup.eq_one_iff _).trans (Subgroup.mem_map_iff_mem Subtype.val_injective))
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt M (C := C) (p := p) ⟨hc, hs, hk.ge, hk ▸ ‹_›⟩
  have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension π.ker.subtype π continuous_subtype_val Subtype.val_injective cπ π.ker.range_subtype.symm
  have : Pf π.ker := {}
  have : Pf ((F ≃ₐ[M] F) ⧸ N) := {}
  exact ⟨π.ker, _, _, _, ‹_›, _, _, ‹_›, π.ker.subtype, π, h, QuotientGroup.mk' N, _, continuous_subtype_val, Subtype.val_injective, cπ, fun σ => (s₀ σ).elim fun s e => ⟨s, e⟩, π.ker.range_subtype.symm,
    ⟨cv, hc, hs, hk.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.1).symm, by_contra fun o => na (Subgroup.commutator_le.2 fun x _ y _ => proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.1 ▸ by_contra fun w => o ⟨x, y, w⟩), rfl⟩, QuotientGroup.continuous_mk, QuotientGroup.mk_surjective, fun _ => rfl, hr⟩
set_option maxHeartbeats 600000 in
theorem openWeights_holds : FirstWeightStatement := by
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 _ H
  classical
  obtain ⟨ι, -⟩ := exists_embedding_padicAlgCl_finite_subextension p K Ω
  choose κ hκ using fun e q => (X.ex (e * X.j q * e⁻¹)).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  refine ⟨ι, κ, hκ, fun O f fc => ?_⟩
  obtain ⟨U, k, F, _, _, _, M, C, θ, T, _, cv, na, ts, hT⟩ := H O
  have : NumberField k := .of_module_finite K k
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure k Ω := ⟨‹_›, inferInstance⟩
  obtain ⟨Q, E', _, _, _, _, _, _, j, π, h, i, 𝓘, cj, ij, cπ, s₀, kπ, mc, ci, si, hj, hr⟩ := exists_curve_group_presentation θ cv na
  obtain ⟨κ', k', W, D, df, dd⟩ := exists_conj_action_wg_and_dense_finite ι p2 cj ij cπ s₀ kπ ⟨F, _, _, ‹_›, M, C, θ, h, i, mc, ci, si, hj, hr⟩
  have := cv.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨β, ⟨-, bs⟩, b2⟩ := exists_bijective_h1_pullback (p := p) h mc.2.1 mc.2.2.1 (mc.2.2.2.1.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.1))
  have ad : ∀ {G V : Type} [Group G] [TopologicalSpace G] (φ : V → H1 p (∅ : Set G)) c, rationalFormCombination (fun v => (φ v).1) c ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set G) := fun φ c => mem_hc_of_mem_span ⟨_, sum_mem fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(continuous_algebraMap _ _).comp (h1_mem.1 (φ v).2).1, fun x y => by simp [(h1_mem.1 (φ v).2).2.1], fun _ o => o.elim⟩)⟩
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  obtain ⟨G, g1, g2, g3⟩ := VirtuallySolubleAction.exists_finite_topological_generators (z := ((↑) : ↥(Set.range X.S.a ∪ Set.range X.S.b ∪ Set.range fun i => X.S.c i (.ofAdd 1)) → P)) (fun V o m y => o.closure_subset_iff.2 ((Subgroup.closure_le V).2 fun z w => m ⟨z, w⟩) (X.S.dense y)) O.isOpen
  obtain ⟨c, e⟩ := exists_rationalFormCombination_eq (p := p) (g1.preimage (f := O.toSubgroup.subtype) Subtype.val_injective.injOn) (fun y => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (g3 ((Subgroup.topologicalClosure _).map O.toSubgroup.subtype)
    (O.isClosed.isClosedMap_subtype_val _ isClosed_closure) (fun z w => ⟨⟨z, g2 w⟩, subset_closure (Subgroup.subset_closure w), rfl⟩) y.2)) (ψ := fun u => (f u).toAdd) ⟨fc, map_mul f, fun _ o => o.elim⟩
  obtain ⟨c, rfl⟩ := Finsupp.mapDomain_surjective (ts.comp bs) c
  let t : Q → (⊤ : OpenSubgroup Q) := fun x => ⟨x, trivial⟩
  let ev := fun x : O => LinearMap.proj x ∘ₗ Submodule.subtype _ ∘ₗ T ∘ₗ β
  have key : ∀ (Z : Submodule ℂ_[p] (O → ℂ_[p])) (Y : Set ((⊤ : OpenSubgroup Q) → ℂ_[p])), (fun x => rationalFormCombination Subtype.val c x.1) ∈ Submodule.span ℂ_[p] Y →
      (∀ ψ ∈ Y, ∃ d, rationalFormCombination (fun l => (T (β l)).1) d ∈ Z ∧ rationalFormCombination Subtype.val d = ψ ∘ t) → (fun u => (f u).toAdd) ∈ Z := fun Z Y m w => by
    obtain ⟨d, a, b⟩ := (Submodule.span_le (p := ((Z.comap (rationalFormCombination fun l => (T (β l)).1)).map (rationalFormCombination Subtype.val)).comap (LinearMap.funLeft _ _ t))).2 w m
    replace b : rationalFormCombination Subtype.val (d - c) = 0 := (map_sub _ d c).trans (sub_eq_zero.2 b)
    have : rationalFormCombination (fun l => (T (β l)).1) (d - c) = 0 := funext fun x => (rationalFormCombination_apply _ _ x).trans ((sum_linear_smul_eq_of_sum_smul_eq (ev x) (l := id) (l' := id) (c' := 0) fun y => (rationalFormCombination_apply _ _ y).symm.trans ((congrFun b y).trans (by simp))).trans (by simp))
    rw [map_sub, sub_eq_zero] at this
    rw [rationalFormCombination, Finsupp.linearCombination_mapDomain] at e
    exact (congrArg (· ∈ Z) (this.trans e)).mp a
  refine key _ _ (W ⊤ (.mk' (fun x => .ofAdd (rationalFormCombination Subtype.val c x.1)) fun x y => (ad id c).2.1 _ _) ((ad id c).1.comp continuous_subtype_val)) ?_
  rintro ψ ⟨a, b, m, m1, w⟩
  obtain ⟨d, e⟩ := exists_rationalFormCombination_eq (ψ := ψ ∘ t) df dd ⟨a.comp (continuous_id.subtype_mk _), fun x y => b (t x) (t y), fun _ o => o.elim⟩
  refine ⟨d, Submodule.subset_span ⟨(ad _ d).1, (ad _ d).2.1, m, m1, ?_⟩, e⟩
  obtain ⟨A, a1, B, b1, w⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := (1 : E')) (y := (1 : padicAbsGaloisGroup p)) ▸ w)
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 ((congrArg 𝓝 (map_one π)).ge ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (cπ.isClosedMap.isQuotientMap cπ s₀)).isOpenMap.image_mem_nhds a1))
  have n1 : {σ : Ω ≃ₐ[K] Ω | ∀ y ∈ S, σ y = y} ∩ k.fixingSubgroup ∈ 𝓝 (X.π 1) := map_one X.π ▸ inter_mem ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun _ => id⟩) (k.fixingSubgroup_isOpen.mem_nhds (one_mem _))
  filter_upwards [continuous_fst.continuousAt (inter_mem (X.π.continuous.continuousAt n1) U.mem_nhds_one), continuous_snd.continuousAt b1] with z z1 z2 z3 u v uv
  obtain ⟨s, s1, s2⟩ := hS (.ofRingEquiv (f := (X.π z.1).toRingEquiv) z1.1.2) z1.1.1
  obtain ⟨s, rfl⟩ := si s
  replace s2 : ∀ y, π (i s) y = X.π z.1 y := DFunLike.congr_fun s2
  have ck : Continuous (κ' (i s)) := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (((cj.const_mul _).mul_const _).congr fun x => (k' _ x).symm)
  let γ : H1 p (∅ : Set Q) → H1 p (∅ : Set Q) := fun l => ⟨l.1 ∘ κ' (i s), h1_mem.2 ⟨(h1_mem.1 l.2).1.comp ck, fun x y => (congrArg l.1 (map_mul _ x y)).trans ((h1_mem.1 l.2).2.1 _ _), fun _ o => o.elim⟩⟩
  have sm : ∀ (q : H1 p (∅ : Set Q) → ℚ_[p]) (x : ℂ_[p]), x * z.2 • ∑ l ∈ d.support, q l • d l = ∑ l ∈ d.support, q l • (x * z.2 • d l) := fun q x => by
    rw [show z.2 • ∑ l ∈ d.support, q l • d l = ∑ l ∈ d.support, z.2 • (q l • d l) from map_sum (MulSemiringAction.toRingHom _ ℂ_[p] z.2) _ _]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]; exact congrArg _ ((map_mul (MulSemiringAction.toRingHom _ ℂ_[p] z.2) _ _).trans (congrArg (· * _) (padicAbsGalois_smul_algebraMap _ _)))
  rw [rationalFormCombination_apply, rationalFormCombination_apply, sm, Finset.sum_congr rfl fun l _ => congrArg (· • d l) (hT s _ z1.2 (fun y => s2 y ▸ hr s y) (β l) (β (γ l)) (fun a b o => (b2 _ _).trans ((congrArg l.1 (ij ((k' _ _).trans (by rw [hj, hj, o, map_mul, map_mul, map_inv])))).trans (b2 _ _).symm)) u v (uv ▸ hκ _ _)).symm]
  refine sum_linear_smul_eq_of_sum_smul_eq (ev u) (l := γ) (l' := id) fun x => ?_
  rw [← sm]
  exact ((rationalFormCombination_apply _ d _).symm.trans (congrFun e _)).trans ((w s1 z2 (fun y => (congrArg ι (s2 y)).trans (z3 y)) (t x) (t _) rfl).trans (congrArg (_ * z.2 • ·) ((congrFun e x).symm.trans (rationalFormCombination_apply _ d x))))
end ProPGrothendieck.MotivicMarkedExtensions
