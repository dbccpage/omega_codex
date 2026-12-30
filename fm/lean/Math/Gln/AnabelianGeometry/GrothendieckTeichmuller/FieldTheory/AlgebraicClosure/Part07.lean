import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem sep_poly {K L : Type} [Field K] [CharZero K] [Field L] (φ : K[X] →+* L) (v : L)
    (h : φ.IsIntegralElem v) : ∃ g : K[X][X], g.Monic ∧
      (g.map (algebraMap K[X] (RatFunc K))).Separable ∧ g.eval₂ φ v = 0 := by
  let _i := φ.toAlgebra
  have hi : IsIntegral K[X] v := h
  have : CharZero (RatFunc K) := algebraRat.charZero _
  exact ⟨minpoly K[X] v, minpoly.monic hi,
    (((minpoly.monic hi).irreducible_iff_irreducible_map_fraction_map).1
      (minpoly.irreducible hi)).separable, minpoly.aeval _ _⟩

private theorem int_of {v : RatFuncClosure₂} (h : v ∈ IntegralOverRatPolynomial) :
    (eval₂RingHom (algebraMap Qb RatFuncClosure₂) tt).IsIntegralElem v := by
  obtain ⟨p, hp, e⟩ := h
  have hl : p.map (algebraMap _ RatFuncClosure₂) ∈ lifts (eval₂RingHom (algebraMap Qb RatFuncClosure₂) tt) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    have hm := (p.coeff n).2
    change (p.coeff n).1 ∈ (eval₂RingHom (algebraMap Qb RatFuncClosure₂) tt).range
    generalize (p.coeff n).1 = y at hm
    induction hm using Algebra.adjoin_induction with
    | mem x hx => exact ⟨X, by rw [hx]; simp⟩
    | algebraMap r => exact ⟨C (r : Qb), by simp⟩
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  obtain ⟨q, hq, -, hm⟩ := lifts_and_degree_eq_and_monic hl (hp.map _)
  exact ⟨q, hm, by rw [← eval_map, hq, eval_map, e]⟩

private theorem exists_set_apply_eq_self_of_IsPi_eq_one (rtc : SeparableRootCover) (dis : GaloisTopologyFact3) (av : AV) (J : RatFuncClosure₂ →+* ℂ) (w : RatFuncClosure₂) :
    ∃ T : Set ℂ, AuxiliaryComplexSetCondition T ∧ ∀ S', T ⊆ S' → ∀ (x : Lf S') π, IsPi J x π → ∀ a, π a = 1 →
      a.1 w = w := by
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  obtain ⟨v, hv, d, hd, e⟩ := av.2.2.2.1 w
  obtain ⟨g, hg, hs, hz⟩ := sep_poly _ v (int_of hv)
  obtain ⟨T, hT, H⟩ := dis Qb g hg hs
  let j : Qb →+* ℂ := J.comp (algebraMap Qb RatFuncClosure₂)
  have hj : ∀ c, j c ∈ kk := fun c => by
    have : j c ∈ (kk : Set ℂ) := (av.2.2.2.2.2.1 j).1 ▸ ⟨c, rfl⟩
    exact this
  have me : ∀ z, (g.map (mapRingHom j)).map (evalRingHom z) = g.map (eval₂RingHom j z) := by
    intro z
    rw [Polynomial.map_map]
    congr 1
    refine RingHom.ext fun a => ?_
    simp [eval_map]
  refine ⟨j '' T, ⟨hT.image _, by rintro _ ⟨c, -, rfl⟩; exact hj c⟩, ?_⟩
  intro S' hS' x π hπ a ha
  let p : C({w : Lf S' × ℂ // (g.map (mapRingHom j)).evalEval w.1.1 w.2 = 0}, Lf S') :=
    ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  let f : C({w : Lf S' × ℂ // (g.map (mapRingHom j)).evalEval w.1.1 w.2 = 0}, ℂ) :=
    ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
  have cov := rtc S' _ hπ.1.1 (hg.map (mapRingHom j))
    (fun z h => by rw [me]; exact H j z fun h' => h (hS' h')) p fun _ => rfl
  have hf : f ∈ PolynomialIntegralFunctions kk p := ⟨_, hg.map (mapRingHom j), fun i k => by
    rw [coeff_map, coe_mapRingHom, coeff_map]; exact hj _, fun y => y.2⟩
  have hr : (g.map (mapRingHom j)).evalEval x.1 (J v) = 0 := by
    have e1 : eval₂RingHom j (J tt) = J.comp (eval₂RingHom (algebraMap Qb RatFuncClosure₂) tt) :=
      RingHom.ext fun q => (hom_eval₂ q _ J tt).symm
    rw [← map_evalRingHom_eval, me, hπ.2.1, eval_map, e1, ← hom_eval₂, hz, map_zero]
  have h1 : J (a.1 v) = J v := (hπ.2.2 a).2 _ p cov f hf ⟨(x, J v), hr⟩ ⟨(x, J v), hr⟩ rfl rfl
    ⟨1, P.one _, by rw [ha, map_one]⟩ v hv rfl
  have h2 := J.injective h1
  have h3 : aeval tt d = algebraMap (RatFunc ℚ) RatFuncClosure₂ (algebraMap ℚ[X] _ d) := by
    clear hd e
    induction d using Polynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b]
    | monomial n c => simp [tt, ← C_mul_X_pow_eq_monomial]
  have h4 : aeval tt d ≠ 0 := by
    rw [h3]
    exact (_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hd)
  rw [← e, map_mul, h3, AlgEquiv.commutes, ← h3] at h2
  exact mul_right_cancel₀ h4 h2

theorem cofinalityImplication_holds : cofinalityImplication := by
  intro _ rtc dis av J S hS U hU
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_induced _ _ _).1 hU
  obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ V).1 hV
  let b := Module.finBasis (RatFunc ℚ) E
  choose T hT H using exists_set_apply_eq_self_of_IsPi_eq_one rtc dis av J
  refine ⟨S ∪ ⋃ i, T (b i), ⟨hS.1.union (Set.finite_iUnion fun i => (hT _).1),
    Set.union_subset hS.2 (Set.iUnion_subset fun i => (hT _).2)⟩, Set.subset_union_left, ?_⟩
  intro x π hπ a ha
  refine hVU (hE ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_))
  have e : a.1.toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := b.ext fun i =>
    H (b i) _ (Set.subset_union_of_subset_right
      (Set.subset_iUnion (fun i => T (b i)) i) _) x π hπ a ha
  exact LinearMap.congr_fun e ⟨y, hy⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
