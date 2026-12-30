import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GeometricAutomorphisms.CompleteTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GeometricAutomorphisms.Model.FiniteExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)}
  (p2 : p ≠ 2) (sp : IsSubPadic p K) (cv : Cv L C) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C p)
include p2 sp cv na
theorem exists_quotient_centralizer_index_eq_zero : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (j : (Ω ≃ₐ[L] Ω) →* E), Continuous j ∧ Function.Surjective j ∧
    j.ker = (MaxProPUnramifiedKernel L C p).map (ProPGrothendieck.Ge L).subtype ∧ ((ProPGrothendieck.Ge L).map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L).map j)).index = 0 := by
  have := cv.2.2.2.1
  obtain ⟨E, _, _, _, _, j, jc, js, jk⟩ := mvQ (normal_map_Nu L C p) ((isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1))
  refine ⟨E, _, _, inferInstance, inferInstance, j, jc, js, jk, ?_⟩
  have z : (InnerActingElements p L C).index = 0 := (x0_holds p K Ω L C p2 sp cv na).2.1
  have := (Ge_normal₃ L).map j js
  rw [← Subgroup.index_comap_of_surjective _ js]
  refine Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun s m => ?_)
  obtain ⟨_, ⟨t, ht, rfl⟩, c, hc, e⟩ := Subgroup.mem_sup_of_normal_left.1 m
  rw [← mul_inv_cancel_left t s]
  refine mul_mem (Subgroup.mem_sup_left ht) (Subgroup.mem_sup_right (Subgroup.subset_closure fun u o => jk.le ?_))
  have e' : j (t⁻¹ * s) = c := by rw [map_mul, map_inv, ← e, inv_mul_cancel_left]
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv j (t⁻¹ * s), e', ← hc _ ⟨u, o, rfl⟩]
  simp
theorem exists_witness_of_AN2 {T} (H : ForAllEquivariantMaps T) : ∃ u i g, T u (MaxProPUnramifiedKernel L C p ≠ MaxProPUnramifiedKernel L ∅ p) i g ∧ i := by
  obtain ⟨E, _, _, _, _, j, jc, js, jk, z⟩ := exists_quotient_centralizer_index_eq_zero p2 sp cv na
  obtain ⟨x, y, n⟩ := na
  refine ⟨_, _, _, H p K K Ω E L L C C j j p2 sp cv cv jc js jk ⟨x, x.2, y, y.2, fun e => n ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 (jk.le ?_))⟩ jc
    (fun s o => jk.ge ⟨s, o, rfl⟩) fun s t e w a => ?_, z⟩
  · rw [map_mul, map_mul] at e
    simp [MonoidHom.mem_ker, e]
  · obtain ⟨γ, -, o⟩ := jk.le (j.eq_iff.1 e)
    exact (t.symm_apply_eq.1 ((DFunLike.congr_fun o w).symm.trans (γ.2 ⟨w, a⟩)))
theorem Iu_univ : HasInfiniteOuterImage₂ .univ L C := by
  have := cv.2.2.2.1
  have z : (InnerActingElements p L C).index = 0 := (x0_holds p K Ω L C p2 sp cv na).2.1
  intro U
  by_contra! n
  have := isGalois_of_isAlgClosed_of_charZero L
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  refine Subgroup.index_ne_zero_of_finite (H := U.toSubgroup) (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun s m => ?_))
  obtain ⟨t, tm, h⟩ := n s m
  rw [← inv_mul_cancel_left t s]
  refine mul_mem (Subgroup.mem_sup_left (inv_mem tm)) (Subgroup.mem_sup_right (Subgroup.subset_closure fun u o => ?_))
  obtain ⟨w, a, b⟩ := h u o
  exact ⟨w, (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C (Fact.out : p.Prime)).le (Subgroup.mem_sInf.2 fun N ⟨n1, n2, _, n4⟩ => Subgroup.mem_sInf.1 a N ⟨n1, n2, fun _ _ _ => trivial, n4⟩), b⟩
theorem not_isAlgClosed_base : ¬ IsAlgClosed K := fun _ => by
  have z : (InnerActingElements p L C).index = 0 := (x0_holds p K Ω L C p2 sp cv na).2.1
  rw [show InnerActingElements p L C = ⊤ from eq_top_iff.2 fun s _ => Subgroup.mem_sup_left ((mem_Ge_iff_fixes_algebraic _ _).2 fun x o => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible o.isIntegral))
    exact s.commutes (algebraMap K L c)), Subgroup.index_top] at z
  exact one_ne_zero z
omit cv na in
theorem not_AV_of_nonabelian (cv : Cv L ∅) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L ∅ p) (mi : MissesAlgebraicNumber K) : ¬ AV' fun _ P _ c _ i m _ => P = Set.univ → i → m → c := fun H => by
  have := cv.2.2.2.1
  obtain ⟨-, nm, cl, -⟩ := kl_main p .univ K Ω L L le_rfl ∅ _ cv.1 cv.1 cv.2.1 Set.finite_empty rfl
  obtain ⟨E, _, _, _, _, j, j1, j2, k⟩ := mvQ nm cl
  obtain ⟨A, hA⟩ := cv.1
  refine H p .univ K Ω Ω E L L ∅ A .refl j j p2 trivial ⟨K, _, _, inferInstance, sp⟩ hA.symm cv.1 cv.2.1 Set.finite_empty j1 j2 k (by rwa [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L ∅ (Fact.out : p.Prime)]) j1
    (by rw [j.range_eq_top.2 j2]; exact isOpen_univ) (fun V v1 _ s i => ?_) (fun s t e x y q => ?_) rfl (Iu_univ p2 sp cv na) mi rfl
  · have f : ∀ x ∈ V, (s x - x)⁻¹ ∈ V → s x = x := fun x w u => sub_eq_zero.1 ((V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 (i x w))).resolve_right (· u))
    have a : ∀ x, IsAlgebraic K x → x ∈ V := fun x w => mem_valuationSubring_of_isIntegral_base V v1 w.isIntegral
    by_cases w : V = ⊤
    · rw [show s = 1 from AlgEquiv.ext fun x => f x (w.ge trivial) (w.ge trivial), map_one]
    exact k.ge ⟨⟨s, fun x => f x (a _ x.2) (a _ ((IsAlgebraic.algHom (s.restrictScalars K).toAlgHom x.2).sub x.2).inv)⟩,
      Subgroup.mem_sInf.2 fun U u => u.2.2.2 V ⟨w, a⟩ id _ i, rfl⟩
  · obtain ⟨γ, -, o⟩ := k.le (j.eq_iff.1 e)
    exact q.trans (t.symm_apply_eq.1 ((DFunLike.congr_fun o x.1).symm.trans (γ.2 ⟨x, mem_algebraicClosure_iff.1 x.2⟩))).symm
end ProPGrothendieck.HyperbolicCurves
