import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.Members
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (K : Type) [Field K] [CharZero K]
include p2 in
theorem exists_complete_curve_nonabelian [Algebra K (PadicAlgCl p)] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω),
    Cv L ∅ ∧ ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L ∅ p := by
  obtain ⟨Ω, _, _, _, -, L, -, -, -, cv, hG⟩ := SurfaceActionWeightCriterion.curveWithInvolutionExists_holds K 2
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨Y, h, -, -, hs, hk⟩ := SurfaceActionWeightCriterion.exists_su_surjective_ker_eq_nu L p p2 le_rfl ⟨(IsAlgClosed.lift (R := K)).toRingHom⟩ cv hG
  obtain ⟨u, v, a⟩ := hs.exists₂.1 (mvN Y.sf)
  exact ⟨Ω, _, _, ‹_›, L, cv, u, v, fun o => a (by
    have := hk.ge o
    simpa [MonoidHom.mem_ker, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using this)⟩
variable {K} {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
theorem exists_cv_and_tp {t : Ω} (ht : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω] : ∃ D, Cv K⟮t⟯ D ∧ IsThreePointSet t D := by
  have cv := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t ht
  have m := mem_adjoin_simple_self K t
  let y : K⟮t⟯ := ⟨t * (1 - t), mul_mem m (sub_mem (one_mem _) m)⟩
  have y0 : y.1 ≠ 0 := mul_ne_zero (transcendental_inv_and_one_sub ht).1 (transcendental_inv_and_one_sub (transcendental_inv_and_one_sub ht).2.2).1
  have y1 : y ≠ 0 := fun o => y0 (congrArg Subtype.val o)
  refine ⟨_, ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, (MarkedLine.rationalPointDecomposition_holds K Ω _ ∅ ⊤ cv).2.2 y y1⟩, ht, fun V v => ?_⟩
  rw [Set.mem_ofPred_eq, and_iff_right fun c => by exact v.2 _ (isAlgebraic_algebraMap c), not_not, valuation_eq_one_iff_mem_and_inv_mem₁₀ y1, valuation_eq_one_iff_mem_and_inv_mem₁₀ y0]
  rfl
variable {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} {E : Type} [Group E] {j : (Ω ≃ₐ[L] Ω) →* E} {N : Subgroup (ProPGrothendieck.Ge L)} (jk : j.ker = N.map (ProPGrothendieck.Ge L).subtype)
omit [CharZero K] [IsAlgClosed Ω]
theorem mem_geometricGroup_of_inertia {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) {s : Ω ≃ₐ[L] Ω} (i : ∀ y ∈ V, V.valuation (s y - y) < 1) : s ∈ ProPGrothendieck.Ge L := (mem_Ge_iff_fixes_algebraic _ _).2 fun x a =>
  sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (i x (v.2 x a))).resolve_right (· (v.2 _ ((isAlgebraic_algEquiv_apply L s a).sub a).inv)))
include jk
theorem exists_map_mul_ne_map_mul_comm (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ N) : ∃ x ∈ ProPGrothendieck.Ge L, ∃ y ∈ ProPGrothendieck.Ge L, j (x * y) ≠ j (y * x) := by
  obtain ⟨x, y, n⟩ := na
  refine ⟨x, x.2, y, y.2, fun e => n ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 (jk.le ?_))⟩
  rw [map_mul, map_mul] at e
  simp [MonoidHom.mem_ker, e]
theorem apply_eq_of_isAlgebraic_of_image_eq {s t} (e : j s = j t) {w} (a : IsAlgebraic K w) : s w = t w := by
  obtain ⟨γ, -, o⟩ := jk.le (j.eq_iff.1 e)
  exact (t.symm_apply_eq.1 ((DFunLike.congr_fun o w).symm.trans (γ.2 ⟨w, a⟩)))
end
variable {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2)
include p2
theorem tripodGalois_1 : M1' p := fun H => by
  obtain ⟨Ω, _, _, _, L, cv, na⟩ := exists_complete_curve_nonabelian p2 ℚ_[p]
  obtain ⟨E, _, _, _, _, j, jc, js, jk, z⟩ := exists_quotient_centralizer_index_eq_zero p2 subPadic_self cv na
  refine H p ℚ_[p] ℚ_[p] Ω E L L ∅ ∅ j j rfl subPadic_self cv cv jc js jk (exists_map_mul_ne_map_mul_comm jk na) jc (fun s o => jk.ge ⟨s, o, rfl⟩) (fun s t e w a => apply_eq_of_isAlgebraic_of_image_eq jk e a) z fun V v => ?_
  obtain ⟨x, m, y, -, n⟩ := exists_map_mul_ne_map_mul_comm jk na
  refine ⟨x, m, fun t i e => n ?_⟩
  rw [map_mul, map_mul, ← e, show j t = 1 from jk.ge ⟨⟨t, mem_geometricGroup_of_inertia v i⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v id _ i, rfl⟩, one_mul, mul_one]
theorem tripodGalois_2 : M2' p := fun H => by
  refine (proPGroupMapExamples_holds p Fact.out p2).1 ?_
  rintro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M L C' C h k φ p2 _ G _ rfl ⟨x, y, a⟩ _ c
  obtain ⟨u, hu⟩ := G.2.2.1 (φ x)
  obtain ⟨v, hv⟩ := G.2.2.1 (φ y)
  rw [G.2.2.2] at c
  obtain ⟨⟨A, M, D, -, sp, cw, nb, e⟩, -⟩ := exists_model_over_finite_extension₂ p2 G.1 ⟨u, v, fun o => a (by
    have := G.2.2.2.ge o
    simpa [MonoidHom.mem_ker, hu, hv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using this)⟩
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ_[p] A).injective
  have := cw.2.2.2.1
  obtain ⟨E, _, _, _, _, j, jc, js, jk, -⟩ := exists_quotient_centralizer_index_eq_zero p2 sp cw nb
  have i := H p A Ω E M D j rfl ⟨A, _, _, inferInstance, sp⟩ cw jc js jk (exists_map_mul_ne_map_mul_comm jk nb)
    (outerActionKernelProperty_and.2.1 p {p} A A Ω M D p2 rfl sp cw.1 cw.2.1 cw.2.2.2.2 (by rwa [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M D (Fact.out : p.Prime)]))
  refine (c (e.1 (le_antisymm (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v id⟩) (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ s o => ?_⟩)))).elim
  exact Subgroup.mem_sInf.1 ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective).1 (jk.le (i V v s.1 o))) U u
theorem tripodGalois_4 : M4' p := fun H => by
  obtain ⟨Ω, _, _, _, L, cv, na⟩ := exists_complete_curve_nonabelian p2 ℚ_[p]
  have := cv.2.2.2.1
  obtain ⟨E, _, _, _, _, j, jc, js, jk, -⟩ := exists_quotient_centralizer_index_eq_zero p2 subPadic_self cv na
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L ∅ (Fact.out : p.Prime)] at na jk
  exact H p {p} ℚ_[p] Ω Ω E L L _ .refl j j p2 rfl ⟨ℚ_[p], _, _, inferInstance, subPadic_self⟩ cv.1 cv.1 jc js jk jc (by rw [j.range_eq_top.2 js]; exact isOpen_univ)
    (fun s t e x y q => q.trans (apply_eq_of_isAlgebraic_of_image_eq jk e (mem_algebraicClosure_iff.1 x.2)).symm) rfl cv.2.1 rfl na
    (outerActionKernelProperty_and.2.1 p {p} ℚ_[p] ℚ_[p] Ω L ∅ p2 rfl subPadic_self cv.1 cv.2.1 cv.2.2.2.2 na)
theorem tripodGalois_5 : M5' p := fun H => by
  obtain ⟨Ω, _, _, _, L, cv, na⟩ := exists_complete_curve_nonabelian p2 ℚ_[p]
  have := cv.2.2.2.1
  have d := (hs_tr L).symm.trans cv.2.1
  obtain ⟨t, ht⟩ : ∃ t : Ω, Transcendental ℚ_[p] t := by_contra fun n => by
    have : Algebra.IsAlgebraic ℚ_[p] Ω := ⟨fun x => by_contra fun o => n ⟨x, o⟩⟩
    rw [trdeg_eq_zero] at d
    exact zero_ne_one d
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self _ t) ht).2
  obtain ⟨D, cw, tp⟩ := exists_cv_and_tp ht
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L ∅ (Fact.out : p.Prime)] at na
  exact H p .univ ℚ_[p] Ω L ∅ t D rfl (.inr rfl) ⟨ℚ_[p], _, _, inferInstance, subPadic_self⟩ cv.1 cv.2.1 cv.2.2.2.2 na tp
    (outerActionKernelProperty_and.2.1 p .univ ℚ_[p] ℚ_[p] Ω _ D p2 trivial subPadic_self cw.1 cw.2.1 cw.2.2.2.2 (exists_commutator_notMem_tripod p ht rfl ⟨.id _⟩ cw tp.2)) rfl rfl
theorem tripodGalois_7 : M7' p := fun H => by
  obtain ⟨Ω, _, _, _, L, cv, na⟩ := exists_complete_curve_nonabelian p2 (PadicAlgCl p)
  have := cv.2.2.2.1
  obtain ⟨-, nm, cl, -⟩ := kl_main p {p} _ Ω L L le_rfl ∅ _ cv.1 cv.1 cv.2.1 Set.finite_empty rfl
  obtain ⟨E, _, _, _, _, j, jc, js, jk⟩ := mvQ nm cl
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L ∅ (Fact.out : p.Prime)] at na
  refine H p {p} _ Ω E L ∅ j rfl rfl ⟨ℚ_[p], _, _, inferInstance, subPadic_self⟩ cv.1 cv.2.1 cv.2.2.2.2 jc js jk na fun i => ?_
  obtain ⟨s, -, h⟩ := i ⊤
  obtain ⟨u, -, n⟩ := h s⁻¹ ((mem_Ge_iff_fixes_algebraic _ _).2 fun x o => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
    exact s⁻¹.commutes (algebraMap _ L c))
  exact n (by simp [one_mem])
end ProPGrothendieck.HyperbolicCurves
