import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.EmbeddingExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.AdditiveCharacter

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.C AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
theorem nonempty_algHom_of_integral_finiteType (k R B : Type) [Field k] [IsAlgClosed k] [CommRing R] [CommRing B] [Nontrivial B] [Algebra k R] [Algebra R B] [Algebra k B] [IsScalarTower k R B]
    [Algebra.FiniteType k R] [Algebra.IsIntegral R B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  have hP := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) M
  let := Ideal.Quotient.field (M.comap (algebraMap R B))
  let := Ideal.Quotient.field M
  have : Module.Finite k (R ⧸ M.comap (algebraMap R B)) := finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsIntegral (R ⧸ M.comap (algebraMap R B)) (B ⧸ M) := Algebra.IsIntegral.quotient
  have : IsScalarTower k (R ⧸ M.comap (algebraMap R B)) (B ⧸ M) := .of_algebraMap_eq fun c => congrArg (Ideal.Quotient.mk M) (IsScalarTower.algebraMap_apply k R B c)
  have : Algebra.IsIntegral k (B ⧸ M) := Algebra.IsIntegral.trans (R ⧸ M.comap (algebraMap R B))
  exact ⟨(IsAlgClosed.lift : (B ⧸ M) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M)⟩
theorem nonempty_px_of_isAlgClosed (k : Type) {Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {d : ℕ} (t : Fin d → Ω) : Nonempty (RationalPoints₂ k t) :=
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range t)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range t, rfl⟩)
  nonempty_algHom_of_integral_finiteType k (Algebra.adjoin k (Set.range t)) (integralClosure (Algebra.adjoin k (Set.range t)) Ω)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem one_le_dimension (W : HigherBaseExtension Z) (h : Z.HasOpenImage₂) : 1 ≤ W.d := by
  by_contra n
  have : IsEmpty (Fin W.d) := ⟨fun i => n (Nat.one_le_of_lt i.2)⟩
  have := W.tb.isEmpty_iff_isAlgebraic.1 this
  have s := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qb p) (K := W.Ω)).2
  obtain ⟨N, h⟩ := h
  obtain ⟨e, e1, e2⟩ := h (fun i => Y.b i ^ p ^ N * Y.a i) Y.b (fun l m => Finset.sum_congr rfl fun i _ => by simp; ring) fun l i => by simp
  obtain ⟨q, rfl⟩ := W.con.2.2.le (show W.π e = 1 from AlgEquiv.ext (s.forall.2 fun c => by rw [W.pr, e1]; rfl))
  obtain ⟨π, a, b, -⟩ := exists_dual_basis_additive_characters Y
  let i : Fin Y.g := ⟨0, by have := Y.sf.1; omega⟩
  have := (e2 (surfaceCharacterOfAdditive _ (a (.inr i))) i).1
  have c : ((surfaceCharacterOfAdditive _ (a (.inr i))).1 (Y.b i)).toAdd = 1 := (b (.inr i) (.inr i)).trans (by simp)
  have := congrArg Multiplicative.toAdd this
  simp [kappa_j_eq_conj, c, (Fact.out : p.Prime).ne_zero] at this
theorem we_of_cyclotomic_weights_le_one (A : Subgroup Z.E) (H : ∀ (O : OpenSubgroup Y.Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧
    (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧ Z.HoldsNearOne A fun e => ∀ u v : O, (v : Y.Q) = Z.κ e u → ψ v = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ m * Z.pr e • ψ u}) : Z.HasWeightsZeroOne₂ A := by
  intro O l hl
  obtain ⟨U, hU⟩ := exists_openSubgroup_kappa_mapsTo Z O
  have := H O (MonoidHom.mk' (fun u => .ofAdd (l u)) fun u v => by
    rw [← ofAdd_add]; congr 1; simpa using (hl.2.2.2 u u.2 v v.2).2) (continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 hl.2.1))
  obtain ⟨m, hm, e⟩ : ∃ m ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1, ∀ u : O, m u = l u := by
    refine Submodule.span_induction (p := fun ψ _ => ∃ m ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1, ∀ u : O, m u = ψ u) ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ this
    · rintro ψ ⟨c, a, w, hw, T, k⟩
      obtain ⟨m, hm, e⟩ := exists_zc_one_extend O ψ c a
      have : m ∈ Z.WeightHomSpan₂ A O w := Submodule.subset_span ⟨hm, U ⊓ T, fun x hx hT u hu => ⟨hU x hT.1 u hu, by
        rw [e ⟨_, hU x hT.1 u hu⟩, e ⟨u, hu⟩]; exact k x hx hT.2 _ _ rfl⟩⟩
      refine ⟨m, ?_, e⟩
      interval_cases w
      exacts [Submodule.mem_sup_left this, Submodule.mem_sup_right this]
    · rintro _ _ - - ⟨m, hm, e⟩ ⟨n, hn, f⟩
      exact ⟨m + n, add_mem hm hn, fun u => by simp [e, f]⟩
    · rintro a _ - ⟨m, hm, e⟩
      exact ⟨a • m, Submodule.smul_mem _ _ hm, fun u => by simp [e]⟩
  have z : ∀ u ∈ O, (l - m) u = 0 := fun u hu => sub_eq_zero.2 (e ⟨u, hu⟩).symm
  rw [← sub_add_cancel l m]
  refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr z, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
    U, fun x _ hx u hu => ⟨hU x hx u hu, ?_⟩⟩)) hm
  · rw [z a ha, z b hb, z _ (mul_mem ha hb)]; simp
  · rw [z u hu, z _ (hU x hx u hu), show Z.pr x • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p] _), mul_zero]
theorem openImageGivesWeights_of_basePointGroupData : SurfaceGroupOuterActions.SenTheoryOnInertia → SurfaceGroupOuterActions.WW → SurfaceGroupOuterActions.NoFixedCyclicClass → BasePointGroupData → OpenImageGivesWeights := by
  intro se ww nf pd p _ Y Z W hc oq
  obtain ⟨x⟩ := nonempty_px_of_isAlgClosed (Qb p) W.t
  obtain ⟨r, hr, P⟩ := pd p Y Z W (one_le_dimension W oq) x
  replace hr : ∀ e, r (W.π e) = Z.pr e := DFunLike.congr_fun hr
  obtain ⟨N, hN⟩ := oq
  obtain ⟨cj, ij, -⟩ := Z.con
  obtain ⟨cπ, sπ, kπ⟩ := W.con
  have i1 := fun e q => (Z.inn e q).1
  have ck : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have hP : ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  have i2 := kappa_j_eq_conj Z
  have o := isOpen_trivialModPSubgroup hP Y.sf ck
  have : CompactSpace (trivialModPSubgroup p Z.κ) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  have pd : (p : ℤ_[p]) ∣ p ^ (N + 1) := dvd_pow_self _ N.succ_ne_zero
  obtain ⟨A1, A2⟩ := exists_action_not_mem_closure_zpowers_conj (E := trivialModPSubgroup p Z.κ) (j := Z.j.codRestrict _ fun q l _ y => by simp [i2]) (κ := Z.κ.comp (Subgroup.subtype _)) (π := W.π.comp (Subgroup.subtype _))
    layerCohomology_holds (senEigenvectors_of_senTheoryOnInertia se) se ww nf Y.odd hP Y.sf P (cj.subtype_mk _) (ck.comp (continuous_subtype_val.prodMap continuous_id)) (cπ.comp continuous_subtype_val)
    ((isOpenMap_of_surjective_continuous sπ cπ).comp o.isOpenMap_subtype_val) (fun e q => Subtype.ext (i1 e q)) i2 (fun q => kπ.ge ⟨q, rfl⟩) (by
      rintro e ⟨y, u⟩
      have v : Z.pr e.1 = 1 := AlgEquiv.ext fun c => by simpa using u (algebraMap _ _ c) (algebraMap _ _ (Z.pr e.1 c)) (W.pr e.1 c).symm
      obtain ⟨q, z⟩ := W.unr y e.1 ((W.de y e.1).2 (by rw [v]; exact u)) v
      exact ⟨q, z.trans (i2 q).symm⟩) (fun e l m u v => ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (hc e.1) l m u v).trans (by rw [← hr]; rfl)) (fun e => e.2) (N + 1) fun u v x y => by
      obtain ⟨e, e1, e3⟩ := hN u v (fun l m => x _ _ l.2 m.2) fun l i => (y _ l.2 i).imp (pow_dvd_pow _ N.le_succ).trans (pow_dvd_pow _ N.le_succ).trans
      refine ⟨⟨e, mem_trivialModPSubgroup_of_generators hP Y.sf ck fun l k i => ?_⟩, (hr e).trans e1, fun l k => e3 ⟨l, k⟩⟩
      rcases i with i | i
      · rw [Sum.elim_inl, map_div, (e3 ⟨l, k⟩ i).1, ← map_div]; exact pd.trans (y l k i).1
      · rw [Sum.elim_inr, map_div, (e3 ⟨l, k⟩ i).2, ← map_div]; exact pd.trans (y l k i).2
  refine ⟨fun x n U => ?_, x, we_of_cyclotomic_weights_le_one _ fun O f cf => Submodule.span_mono ?_ (A1 O f cf)⟩
  · obtain ⟨e, m, u⟩ := A2 x n (U.comap (Subgroup.subtype _) continuous_subtype_val)
    exact ⟨e, m, fun q ⟨y, k, l⟩ => u q (ij (l.trans (i1 _ _).symm) ▸ k)⟩
  · rintro ψ ⟨u, v, m, w, z⟩
    obtain ⟨S, s1, s2, s3⟩ := mem_nhds_iff.1 (o.isOpenMap_subtype_val.image_mem_nhds z)
    obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
    refine ⟨u, v, m, w, U.toOpenSubgroup, fun e h l x y h3 => ?_⟩
    obtain ⟨e, t, rfl⟩ := s1 (k l)
    rw [← hr]
    exact t ⟨_, h, rfl⟩ x y h3
end ProPGrothendieck.SurfaceActionLimitTower.M
