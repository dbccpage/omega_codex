import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.KummerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PullPushSum
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PushforwardPullback

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis IsPrincipalDivisorOf)
open PadicSections.G.Mv (pu ph)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_pu_divisor_and_pu_mk_eq {k F E : Type} [Field k] [i : IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E] (hF : IsFunField k F) (hE : IsFunField k E) (a : F →ₐ[k] E) (D : HDiv k F) :
    ∃ D', PadicSections.G.ZarhinThetaJacobians.IsDivisorPullback₂ a D D' ∧ pu a (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' :=
  (PadicSections.G.ZarhinThetaJacobians.exists_divisor_pullback k F E hF hE a D).imp fun D' h => ⟨h, PadicSections.G.Mv.pullbackClass_mk i hF hE PadicSections.G.ZarhinThetaJacobians.exists_divisor_pullback PadicSections.G.Mv.divisorPullbackUnique_holds PadicSections.G.Mv.divisorPullbackAdditive_holds PadicSections.G.Mv.divisorPullbackOfPrincipal_holds a D D' h⟩
theorem exists_push_pull_eq_degree_smul {k F E : Type} [Field k] [i : IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E] (hF : IsFunField k F) (hE : IsFunField k E) (a : F →ₐ[k] E) :
    ∃ d ≠ (0 : ℕ), ∀ x, ph a (pu a x) = d • x := by
  refine ⟨@finrank F E _ _ a.toRingHom.toAlgebra.toModule, ?_, fun x => ?_⟩
  · letI : Algebra F E := a.toRingHom.toAlgebra
    have : FiniteDimensional F E := PadicSections.G.Mv.finiteDimensional_of_funField_algHom hF hE a
    exact finrank_pos.ne'
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨D', h, e⟩ := exists_pu_divisor_and_pu_mk_eq hF hE a D
  obtain ⟨D'', h'⟩ := (PadicSections.G.Mv.divisorPushforwardAdditive_holds k F E i hF hE a).1 D'
  rw [e, PadicSections.G.Mv.pushforwardClass_mk i hF hE PadicSections.G.Mv.divisorPushforwardAdditive_holds PadicSections.G.Mv.divisorPushforwardPrincipal_holds a D' D'' h', PadicSections.G.Mv.pushforwardPullbackDegree_holds k F E i hF hE a D D' D'' h h']
  rfl
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
theorem kummerTransport_mem_ov {A} (h : A ∈ RationalSpanOfAutomorphismsOver (Ω := Qb p) (F := F) p id) : ∃ M ≠ (0 : ℤ), ∃ (n : ℕ) (a : Fin n → ConstantPreservingAutomorphisms (Qb p) F) (c : Fin n → ℤ), (∀ i, (a i).1.2 = 1) ∧ M • A = ∑ i, c i • ac p (a i) := by
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose a ha hg using fun i => (g i).2
  have hf : ∀ i, ∃ r : ℚ, algebraMap ℚ ℚ_[p] r = f i := fun i => (Subfield.bot_eq_of_charZero (K := ℚ_[p])).le (f i).2
  choose r hr using hf
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) r
  choose c hc using hb
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, n, a, c, fun i => RingEquiv.ext (congrFun (ha i)), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (c i : ℚ_[p]) = (b : ℤ) * (f i : ℚ_[p]) := by
    rw [← hr]
    simpa using congrArg (algebraMap ℚ ℚ_[p]) (hc i)
  rw [hg, ← Int.cast_smul_eq_zsmul ℚ_[p], ← Int.cast_smul_eq_zsmul ℚ_[p], e, mul_smul]
  rfl
variable [IsAlgClosed F] {C X : IntermediateField (Qb p) F}
theorem exists_linearMap_pullback_transport {ξ} {T : PicardTorsionBasis p (Qb p) C} {e} {T' : PicardTorsionBasis p (Qb p) X} {e'} (K : IsKummerMap₂ ξ T e) (K' : IsKummerMap₂ ξ T' e') (hC : IsFunField (Qb p) C) (hX : IsFunField (Qb p) X) (a : ConstantPreservingAutomorphisms (Qb p) F) (h1 : a.1.2 = 1)
    (ha : ∀ z ∈ C, a.1.1 z ∈ X) : ∃ (q : C →ₐ[Qb p] X) (M : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] Fin T'.w → ℚ_[p]), ∀ v, pu q (T.b v) = T'.b (M v) ∧ CarriesFunctionTo a.1.1 (e v).1 (e' (M v)).1 := by
  let q : C →ₐ[Qb p] X := { (a.1.1.toRingHom.comp (algebraMap C F)).codRestrict X fun z => ha z.1 z.2 with
    commutes' := fun c => Subtype.ext ((a.2 c).trans (by rw [h1]; rfl)) }
  have hq : ∀ z, (q z : F) = a.1.1 z := fun _ => rfl
  obtain ⟨N, hN, -⟩ := (Pf.tm_holds₂ p _ X T').1 T.w ((pu q).comp T.b) fun v h => by rw [AddMonoidHom.comp_apply, (T.ker v).2 h, map_zero]
  obtain ⟨M, hM⟩ : ∃ M : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] Fin T'.w → ℚ_[p], ∀ v, pu q (T.b v) = T'.b (M v) := ⟨N.mulVecLin, hN⟩
  have one : ∀ v (u : Ge C) (u' : Ge X), (∀ z, u'.1 (a.1.1 z) = a.1.1 (u.1 z)) → ‖(e' (M v)).1 u' - (e v).1 u‖ ≤ 1 := fun v u u' h => by
    obtain ⟨n, hn⟩ := exists_pow_smul_norm_le_one v
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (T.b v)
    have h0 : (QuotientAddGroup.mk' (Prin (Qb p) C)) (p ^ n • D) = 0 := by
      rw [map_nsmul]
      exact (congrArg (p ^ n • ·) hD).trans ((map_nsmul T.b _ _).symm.trans ((T.ker _).2 hn))
    obtain ⟨f, hf⟩ : ∃ f, IsPrincipalDivisorOf f (p ^ n • D) := (QuotientAddGroup.eq_zero_iff _).1 h0
    have pp := pow_pos (Fact.out : p.Prime).pos n
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f : F) pp
    have y0 : y ≠ 0 := fun o => hf.1 (Subtype.ext (by rw [← hy, o, zero_pow pp.ne']; rfl))
    obtain ⟨D', P, hP⟩ := exists_pu_divisor_and_pu_mk_eq hC hX q D
    obtain ⟨i, i1, i2⟩ := K.2 v n D f y hD.symm hf hy u
    obtain ⟨j, j1, j2⟩ := K'.2 (M v) n D' (q f) (a.1.1 y) (by rw [← hM, ← hD, hP])
      ⟨(map_ne_zero _).2 hf.1, PadicSections.G.Mv.divisorPullbackOfPrincipal_holds _ _ _ inferInstance hC hX q f _ _ hf.1 hf.2 fun W V t w s1 s2 s3 => by
        rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul, zpow_mul', zpow_mul', P W V t w s1 s2 s3]⟩ (by rw [← map_pow, hy, hq]) u'
    have := norm_sub_mul_le_one_of_modEq i1 j1 (modEq_cyclotomicCharacter_mul_of_root a (K.1 n).1 y0 (by rw [← j2, ← i2, h]))
    rwa [h1, map_one, Units.val_one, PadicInt.coe_one, one_mul] at this
  refine ⟨q, M, fun v => ⟨hM v, fun u u' h => sub_eq_zero.1 (eq_zero_of_forall_norm_mul_le_one fun c => ?_)⟩⟩
  have := one (c • v) u u' h
  rw [map_smul, map_smul, map_smul] at this
  rw [mul_sub]
  exact this
theorem automorphismSumsCorrespondences_of_germsNatural (ge : GermsNatural) (ka : CurveKummerClassStatement) : AutomorphismSumsCorrespondences := by
  intro p _ F _ _ _ C cv ξ T e K A hA B hB
  classical
  obtain ⟨m, m0, n, a, c, h1, hm⟩ := kummerTransport_mem_ov hA
  obtain ⟨J, hJ⟩ := cv.1
  obtain ⟨X, cx, l, hX⟩ : ∃ X : IntermediateField (Qb p) F, Cv X ∅ ∧ C ≤ X ∧ ∀ i, ∀ z ∈ C, (a i).1.1 z ∈ X := by
    refine ⟨_, cv_sup_adjoin_finset cv (Finset.univ.biUnion fun i => J.image (a i).1.1), le_sup_left, fun i z hz => le_sup_right (α := IntermediateField (Qb p) F) ?_⟩
    rw [← hJ] at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩))
    | algebraMap r => rw [(a i).2 r]; exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have fC := (ka p F C cv).1
  obtain ⟨fX, kx⟩ := ka p F X cx
  obtain ⟨T'⟩ := Pf.tb_holds₂ p (Qb p) X (Or.inl inferInstance) fX (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨e', K'⟩ := kx ξ K.1 T'
  obtain ⟨⟨o, -⟩, ⟨E, hE⟩, g⟩ := ge p F C cv
  obtain ⟨-, ⟨E', hE'⟩, -⟩ := ge p F X cx
  choose q M hM using fun i => exists_linearMap_pullback_transport K K' fC fX (a i) (h1 i) (hX i)
  obtain ⟨q₀, M₀, h₀⟩ := exists_linearMap_pullback_transport K K' fC fX 1 rfl l
  obtain ⟨d, d0, hd⟩ := exists_push_pull_eq_degree_smul fC fX q₀
  obtain ⟨L, iL, hL⟩ : ∃ L : (Fin T'.w → ℚ_[p]) →ₗ[ℚ_[p]] PadicGermSpace p (Qb p) F, Function.Injective L ∧ ∀ v, L v = E' (e' v) :=
    ⟨(GermSpanOfClasses p X).subtype ∘ₗ (e'.trans E').toLinearMap, Subtype.val_injective.comp (e'.trans E').injective, fun _ => rfl⟩
  have key : ∀ v, m • M₀ (B v) = ∑ i, c i • M i v := fun v => by
    have x := (hE (e v) _).2 rfl
    have y := (hE' _ _).1 (((g X 1 cx l _ _ (hB v _ x)).2.1 _).1 (h₀ (B v)).2)
    have z := fun i => (hE' _ _).1 (((g X (a i) cx (hX i) _ _ x).2.1 _).1 (hM i v).2)
    have w := LinearMap.congr_fun hm (E (e v))
    rw [o, End.one_apply] at y
    rw [LinearMap.smul_apply, LinearMap.sum_apply, y] at w
    simp only [LinearMap.smul_apply, z] at w
    simp only [← hL] at w
    refine iL ?_
    rw [map_zsmul L, map_sum L, w]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul L _ _).symm
  refine ⟨∑ i, c i • (ph q₀).comp (pu (q i)), m * d, mul_ne_zero m0 (Nat.cast_ne_zero.2 d0), isCorrespondence_sum_push_comp_pull fC fC n (fun _ => X) (fun _ => fX) q (fun _ => q₀) c, ?_⟩
  have t : ∀ v, T.b ((mq T (∑ i, c i • (ph q₀).comp (pu (q i))) - (m * d) • B) v) = 0 := fun v => by
    rw [LinearMap.sub_apply, map_sub, ← map_torsion_basis_eq_matrix_apply Pf.tm_holds₂, AddMonoidHom.finsetSum_apply, LinearMap.smul_apply, map_zsmul, mul_smul, natCast_zsmul, ← hd, (h₀ _).1,
      ← map_zsmul, ← map_zsmul, key, map_sum, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, (hM i v).1, map_zsmul, map_zsmul]
  refine sub_eq_zero.1 (LinearMap.ext fun v => funext fun i => eq_zero_of_forall_norm_mul_le_one fun r => ?_)
  have := (T.ker _).1 (t (r • v)) i
  rwa [map_smul] at this
end ProPGrothendieck.AbsoluteGenusZero.N
