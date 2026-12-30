import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.StatementsPart04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.KummerClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.KummerTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Basic

set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open Module PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis IsPrincipalDivisorOf Cor OnK Fx)
open PadicSections.G.Mv (ph)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {C X : IntermediateField Ω F} (ξ : ℕ → Ω) (T : PicardTorsionBasis p Ω C) (e : (Fin T.w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C)
def Kw : Prop := RootsOfUnityCondition p ξ ∧ ∀ v (n : ℕ) (D : HDiv Ω C) (f : C) (y : F), T.b v = QuotientAddGroup.mk D → IsPrincipalDivisorOf f (p ^ n • D) → y ^ p ^ n = f → ∀ u, ∃ a : ℕ, ‖(e v).1 u - a / p ^ n‖ ≤ 1 ∧ u.1 y = ξ n ^ a • y
variable {ξ T}
def th : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] PadicGermSpace p Ω F := groupMapGerm p C ∘ₗ (PadicH1OfSubfield p C).subtype ∘ₗ e.toLinearMap
def em (a : ConstantPreservingAutomorphisms Ω F) (h1 : a.1.2 = 1) (ha : ∀ z ∈ C, a.1.1 z ∈ X) : C →ₐ[Ω] X := { (a.1.1.toRingHom.comp (algebraMap C F)).codRestrict X fun z => ha z.1 z.2 with commutes' := fun c => Subtype.ext ((a.2 c).trans (by rw [h1]; rfl)) }
theorem exists_restriction_aut_of_stable (a : ConstantPreservingAutomorphisms Ω F) (h : ∀ z ∈ C, a.1.1 z ∈ C) (h' : ∀ z ∈ C, a.1.1.symm z ∈ C) : ∃ s : ConstantPreservingAut₃ Ω C, ∀ z : C, a.1.1 z = s.σ z :=
  ⟨⟨⟨⟨fun z => ⟨_, h z z.2⟩, fun z => ⟨_, h' z z.2⟩, fun z => Subtype.ext (a.1.1.symm_apply_apply _), fun z => Subtype.ext (a.1.1.apply_symm_apply _)⟩, fun _ _ => Subtype.ext (a.1.1.map_mul _ _),
    fun _ _ => Subtype.ext (a.1.1.map_add _ _)⟩, fun c => ⟨_, Subtype.ext (a.2 c)⟩, fun c => ⟨_, Subtype.ext (a⁻¹.2 c)⟩⟩, fun _ => rfl⟩
variable [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed F] (cv : Cv C ∅)
include cv
omit [CharZero Ω] [IsAlgClosed F] in
theorem injective_comparison_and_mem_iff_range : Function.Injective (th e) ∧ ∀ x, x ∈ GermSpanOfClasses p C ↔ ∃ v, th e v = x := have := cv.2.2.2.1
  ⟨fun v w h => e.injective (ge_inj (gof_groupMapGerm _) ((gof_iff_eq_groupMapGerm cv.1).2 h)), fun _ => (g_hg cv).trans e.surjective.exists⟩
theorem isFunField_and_exists_comparison (rb : CompleteCurveMapsFreeValues) (m : Nonempty (Ω →+* Qb p)) : IsFunField Ω C ∧ ∀ ξ, RootsOfUnityCondition p ξ → ∀ T : PicardTorsionBasis p Ω C, ∃ e, Kw ξ T e := by
  obtain ⟨g, x, ⟨_, _, _, hg⟩, bj, -⟩ := rb p Ω F C m cv
  have ff : IsFunField Ω C := PadicSections.K.isFunField_of_finite_ratFunc _ _
  have p0 : ∀ n, p ^ n ≠ 0 := fun n => pow_ne_zero _ hp.out.ne_zero
  refine ⟨ff, fun ξ hξ T => ?_⟩
  obtain ⟨E, ie, hE⟩ := exists_injective_kummer_embedding hξ cv (fun v y => ∃ (n : ℕ) (D : HDiv Ω C) (f : C), T.b v = QuotientAddGroup.mk D ∧ IsPrincipalDivisorOf f (p ^ n • D) ∧ y ^ p ^ n = f) (fun v => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖v‖ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
    obtain ⟨D, e⟩ := QuotientAddGroup.mk_surjective (T.b v)
    have : T.b (p ^ n • v) = 0 := (T.ker _).2 fun i => by
      rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ ((norm_nonneg _).trans_lt hn), mul_one]
      exact (norm_le_pi_norm v i).trans hn.le
    rw [map_nsmul, ← e, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at this
    obtain ⟨f, a⟩ := this
    obtain ⟨y, o⟩ := IsAlgClosed.exists_pow_nat_eq (f : F) (Nat.pos_of_ne_zero (p0 n))
    exact ⟨y, n, D, f, e.symm, a, o⟩) (by
    rintro v v' y y' ⟨n, D, f, a, b, c⟩ ⟨n', D', f', a', b', c'⟩
    refine ⟨n + n', D - D', f ^ p ^ n' / f' ^ p ^ n, by rw [map_sub, a, a', QuotientAddGroup.mk_sub], ?_, ?_⟩
    · have := hasDivisor_div (hasDivisor_pow b (p ^ n')) (hasDivisor_pow b' (p ^ n))
      rwa [smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm n', ← smul_sub] at this
    · show _ = (f : F) ^ _ / (f' : F) ^ _
      rw [← c, ← c', ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm n', div_pow]) (by
    rintro v y ⟨n, D, f, a, b, c⟩
    exact ⟨fun o => b.1 (Subtype.ext (by rw [← c, o, zero_pow (p0 n)]; rfl)), n, c ▸ f.2⟩) (by
    rintro v y ⟨n, D, f, a, b, c⟩
    rw [← T.ker, a, QuotientAddGroup.eq_zero_iff]
    refine ⟨fun m => ?_, fun ⟨t, s⟩ => ?_⟩
    · obtain rfl : (⟨y, m⟩ : C) ^ p ^ n = f := Subtype.ext c
      have y0 : (⟨y, m⟩ : C) ≠ 0 := fun o => b.1 (by rw [o, zero_pow (p0 n)])
      obtain ⟨D', o⟩ := (Pf.curveLemma_CI1_Base _ _ ff).2.2.1 _ y0
      obtain rfl : D = D' := nsmul_right_injective (p0 n) (hasDivisor_unique ff b (hasDivisor_pow ⟨y0, o⟩ _))
      exact ⟨_, y0, o⟩
    have := hasDivisor_div b (hasDivisor_pow (f := t) s (p ^ n))
    rw [sub_self] at this
    obtain ⟨z, e⟩ := exists_const_of_divisor_zero ff this
    have t0 : (t : F) ≠ 0 := fun o => s.1 (Subtype.ext o)
    have i : IsIntegral Ω (y / t) := IsIntegral.of_pow (Nat.pos_of_ne_zero (p0 n)) (by
      rw [div_pow, c, show (f : F) / (t : F) ^ p ^ n = algebraMap _ F z from (congrArg Subtype.val e).symm]
      exact isIntegral_algebraMap)
    obtain ⟨r, o⟩ := i.mem_range_algebraMap_of_minpoly_splits (K := Ω) (IsAlgClosed.splits _)
    rw [← div_mul_cancel₀ y t0, ← o]
    exact mul_mem (C.algebraMap_mem r) t.2) (by
    rintro v y ⟨n, D, f, -, b, c⟩ V pl
    suffices ∃ t : C, (V.comap (algebraMap C F)).valuation (f * t ^ p ^ n) = 1 by
      obtain ⟨t, o⟩ := this
      have z : f * t ^ p ^ n ≠ 0 := fun e => by simp [e] at o
      have a : V.valuation (algebraMap C F (f * t ^ p ^ n)) ≤ 1 := (V.valuation_le_one_iff _).2 ((ValuationSubring.valuation_le_one_iff (V.comap (algebraMap C F)) _).1 o.le)
      have a' : V.valuation (algebraMap C F (f * t ^ p ^ n)⁻¹) ≤ 1 := (V.valuation_le_one_iff _).2 ((ValuationSubring.valuation_le_one_iff (V.comap (algebraMap C F)) _).1 (by rw [map_inv₀, o, inv_one]))
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 z)))] at a'
      refine ⟨t, t.2, (pow_eq_one_iff_of_nonneg zero_le' (p0 n)).1 ?_⟩
      rw [← map_pow, mul_pow, c]
      exact a.antisymm a'
    by_cases o : V.comap (algebraMap C F) = ⊤
    · have a : ∀ z, (V.comap (algebraMap C F)).valuation z ≤ 1 := fun z => (ValuationSubring.valuation_le_one_iff _ _).2 (o ▸ ValuationSubring.mem_top z)
      have a' := a f⁻¹
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 b.1))] at a'
      exact ⟨1, by rw [one_pow, mul_one]; exact (a f).antisymm a'⟩
    let W : HPlace Ω C := ⟨_, fun c => pl.2 _ (isAlgebraic_algebraMap c), o⟩
    obtain ⟨t, h⟩ := (Pf.curveLemma_CI1_Base _ _ ff).2.1 W
    refine ⟨t ^ (-D W), show W.1.valuation _ = 1 from ?_⟩
    rw [map_mul, b.2 W t h, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Voc_unif_ne_zero W h), Finsupp.smul_apply, nsmul_eq_mul, neg_mul, mul_comm, add_neg_cancel, zpow_zero])
  let e : PadicH1OfSubfield p C ≃ₗ[ℚ_[p]] (Fin g ⊕ Fin g → ℚ_[p]) := LinearEquiv.ofBijective (LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _) bj
  have := e.symm.finiteDimensional
  obtain ⟨g', gn⟩ := (Pf.curveLemma_CI1_Base _ _ ff).1
  refine ⟨E.linearEquivOfInjective ie ?_, hξ, fun v n D f y a b c => hE v y n ⟨n, D, f, a, b, c⟩ (c ▸ f.2)⟩
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    PadicSections.G.ArtinSchreierPicard.torsionBasis_rank_eq_two_mul_genus Pf.principalDivisorDegreeZero_holds₂ Pf.picTorsionCardCharZeroOrFinite_holds (.inl inferInstance) ff g' gn (Nat.cast_ne_zero.2 hp.out.ne_zero) T, PadicSections.K.eq_gen_of_isGenus ff gn, hg, two_mul]
variable {e} {T' : PicardTorsionBasis p Ω X} {e'} (cx : Cv X ∅) (K : Kw ξ T e) (K' : Kw ξ T' e') (a : ConstantPreservingAutomorphisms Ω F)
include cx K K'
theorem comparison_apply_eq_cyclotomic_smul_action (ha : ∀ z ∈ C, a.1.1 z ∈ X) (M : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] Fin T'.w → ℚ_[p]) (hM : ∀ v (n : ℕ) D (f : C), T.b v = QuotientAddGroup.mk D → IsPrincipalDivisorOf f (n • D) → ∃ D', T'.b (M v) = QuotientAddGroup.mk D' ∧ IsPrincipalDivisorOf (⟨_, ha f f.2⟩ : X) (n • D')) (v) :
    th e' (M v) = (((cyclotomicCharacter Ω p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • ac p a (th e v) := by
  have one : ∀ v (u : Ge C) (u' : Ge X), (∀ z, u'.1 (a.1.1 z) = a.1.1 (u.1 z)) → ‖(e' (M v)).1 u' - ((cyclotomicCharacter Ω p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) * (e v).1 u‖ ≤ 1 := fun v u u' h => by
    obtain ⟨n, hn⟩ := exists_pow_smul_norm_le_one v
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (T.b v)
    have h0 : (QuotientAddGroup.mk' (Prin Ω C)) (p ^ n • D) = 0 := by
      rw [map_nsmul]
      exact (congrArg (p ^ n • ·) hD).trans ((map_nsmul T.b _ _).symm.trans ((T.ker _).2 hn))
    obtain ⟨f, hf⟩ : ∃ f, IsPrincipalDivisorOf f (p ^ n • D) := (QuotientAddGroup.eq_zero_iff _).1 h0
    have pp := pow_pos (Fact.out : p.Prime).pos n
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f : F) pp
    have y0 : y ≠ 0 := fun o => hf.1 (Subtype.ext (by rw [← hy, o, zero_pow pp.ne']; rfl))
    obtain ⟨i, i1, i2⟩ := K.2 v n D f y hD.symm hf hy u
    obtain ⟨D', d1, d2⟩ := hM v _ D f hD.symm hf
    obtain ⟨j, j1, e⟩ := K'.2 (M v) n D' _ (a.1.1 y) d1 d2 (by rw [← map_pow, hy]) u'
    have k := (K.1 n).1
    rw [h, i2, Algebra.smul_def (ξ n ^ i), map_mul, a.2, ← Algebra.smul_def, map_pow, cyclotomicCharacter.spec p a.1.2 _ k.pow_eq_one, ← pow_mul] at e
    have := smul_left_injective Ω ((map_ne_zero a.1.1).2 y0) e.symm
    exact norm_sub_mul_le_one_of_modEq i1 j1 (by rwa [(k.isOfFinOrder pp.ne').pow_eq_pow_iff_modEq, ← k.eq_orderOf] at this)
  rw [← map_smul, ← map_smul]
  refine ((g_mv cv cx ha (e _) (e' _)).1 fun u u' h => sub_eq_zero.1 (eq_zero_of_forall_norm_mul_le_one fun c => ?_)).symm
  have := one (c • v) u u' h
  rw [map_smul, map_smul, map_smul] at this
  rw [map_smul]
  convert this using 2
  change c * (_ - _ * _) = c * _ - _ * (c * _)
  rw [mul_sub, mul_left_comm]
theorem exists_linearMap_comparison_eq_action (hC : IsFunField Ω C) (hX : IsFunField Ω X) (h1 ha) : ∃ M : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] Fin T'.w → ℚ_[p], ∀ v, PadicSections.G.Mv.pu (em a h1 ha) (T.b v) = T'.b (M v) ∧ th e' (M v) = ac p a (th e v) := by
  obtain ⟨N, hN, -⟩ := (Pf.tm_holds₂ p _ X T').1 T.w ((PadicSections.G.Mv.pu (em a h1 ha)).comp T.b) fun v h => by rw [AddMonoidHom.comp_apply, (T.ker v).2 h, map_zero]
  refine ⟨N.mulVecLin, fun v => ⟨hN v, (comparison_apply_eq_cyclotomic_smul_action cv cx K K' a ha _ (fun v n D f d hf => (exists_pu_divisor_and_pu_mk_eq hC hX (em a h1 ha) D).imp fun D' ⟨P, h⟩ => ⟨(hN v).symm.trans ((congrArg _ d).trans h), (map_ne_zero (em a h1 ha)).2 hf.1,
    PadicSections.G.Mv.divisorPullbackOfPrincipal_holds _ _ _ inferInstance hC hX (em a h1 ha) f _ _ hf.1 hf.2 fun W V t w s1 s2 s3 => ?_⟩) v).trans (by simp [h1])⟩⟩
  rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul, zpow_mul', zpow_mul', P W V t w s1 s2 s3]
omit cx K'
theorem comparison_aut_eq_cyclotomic_smul_action (s : ConstantPreservingAut₃ Ω C) (hs : ∀ z : C, a.1.1 z = s.σ z) : ∀ v, th e (ms T s v) = (((cyclotomicCharacter Ω p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • ac p a (th e v) :=
  comparison_apply_eq_cyclotomic_smul_action cv cv K K a (fun z o => hs ⟨z, o⟩ ▸ Subtype.mem _) _ fun v n D f d hf => ⟨HDiv.push s D, by rw [← map_torsion_basis_eq_matrix_apply Pf.tm_holds₂, d]; rfl, by
    rw [show (⟨_, _⟩ : C) = s.σ f from Subtype.ext (hs f), ← map_nsmul]; exact ⟨(map_ne_zero _).2 hf.1, PadicSections.G.LtL_XTo_A.div_push s hf.2⟩⟩
omit K hp in
theorem exists_correspondence_of_sum_for_all_primes (rb : CompleteCurveMapsFreeValues) (m : ∀ (l : ℕ) [Fact l.Prime], Nonempty (Ω →+* Qb l)) {I : Type} [Fintype I] (x : I → ConstantPreservingAutomorphisms Ω F →₀ ℤ) (h : ∀ i, ∀ b ∈ (x i).support, b.1.2 = 1) : ∃ (A : I → _), ∃ d ≠ (0 : ℕ), ∀ i, Cor (A i) ∧
    ∀ (l : ℕ) [Fact l.Prime] ξ (T : PicardTorsionBasis l Ω C) e, Kw ξ T e → ∀ v v', th e v' = G.ev l (x i) (th e v) → mq T (A i) v = d • v' := by
  let S := Finset.univ.biUnion fun i => (x i).support
  let a := fun i => (S.equivFin.symm i).1
  have h1 : ∀ i, (a i).1.2 = 1 := fun i => let ⟨j, _, o⟩ := Finset.mem_biUnion.1 (S.equivFin.symm i).2; h j _ o
  obtain ⟨J, hJ⟩ := cv.1
  obtain ⟨X, cx, l, hX⟩ : ∃ X : IntermediateField Ω F, Cv X ∅ ∧ C ≤ X ∧ ∀ i, ∀ z ∈ C, (a i).1.1 z ∈ X := by
    refine ⟨_, cv_sup_adjoin_finset cv (Finset.univ.biUnion fun i => J.image (a i).1.1), le_sup_left, fun i z hz => le_sup_right (α := IntermediateField Ω F) ?_⟩
    rw [← hJ] at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩))
    | algebraMap r => rw [(a i).2 r]; exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have fC := (isFunField_and_exists_comparison cv rb (m 2)).1
  have fX := (isFunField_and_exists_comparison cx rb (m 2)).1
  obtain ⟨d, d0, hd⟩ := exists_push_pull_eq_degree_smul fC fX (em 1 rfl l)
  refine ⟨fun k => ∑ i, x k (a i) • (ph (em 1 rfl l)).comp (PadicSections.G.Mv.pu (em _ (h1 i) (hX i))), d, d0, fun k => ⟨isCorrespondence_sum_push_comp_pull fC fC _ (fun _ => X) (fun _ => fX) _ (fun _ => em 1 rfl l) _, fun p hp ξ T e K v v' o => tb_eq_of_forall_smul_eq T fun c => ?_⟩⟩
  obtain ⟨T'⟩ := Pf.tb_holds₂ p Ω X (Or.inl inferInstance) fX (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨e', K'⟩ := (isFunField_and_exists_comparison cx rb (m p)).2 ξ K.1 T'
  choose M hM using fun i => exists_linearMap_comparison_eq_action cv cx K K' (a i) fC fX (h1 i) (hX i)
  obtain ⟨M₀, h₀⟩ := exists_linearMap_comparison_eq_action cv cx K K' 1 fC fX rfl l
  have key : M₀ (c • v') = ∑ i, x k (a i) • M i (c • v) := (injective_comparison_and_mem_iff_range e' cx).1 (by
    rw [(h₀ _).2, g_1, map_smul, o, ← map_smul, ← map_smul, map_sum, G.ev, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (x i).support) (Finset.mem_univ k)) _ (by simp), LinearMap.sum_apply,
      ← Finset.sum_coe_sort, ← S.equivFin.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, (hM i _).2]; rfl)
  rw [← map_smul, ← map_torsion_basis_eq_matrix_apply Pf.tm_holds₂, AddMonoidHom.finsetSum_apply, smul_comm, map_nsmul, ← hd, (h₀ _).1, key, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, (hM i _).1, map_zsmul, map_zsmul]
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
