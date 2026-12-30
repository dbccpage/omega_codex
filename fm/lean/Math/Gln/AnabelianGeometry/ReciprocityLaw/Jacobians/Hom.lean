import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory AlgebraicGeometry MonObj AbelianCuspForms ProPGrothendieck.FW

namespace Hom

variable {K k F F' L : Type} [Field K] [Field k] [Field F] [Field F'] [Field L]

section points
variable [Algebra K F] [Algebra K F'] [Algebra K L] (A : AbelianVariety K)

theorem mapPoint_mapPoint (e : F →ₐ[K] F') (g : F' →ₐ[K] L) (x : Point A F) :
    mapPoint A g (mapPoint A e x) = mapPoint A (g.comp e) x := by
  ext1
  exact (Spec.map_comp_assoc (CommRingCat.ofHom (e : F →+* F'))
    (CommRingCat.ofHom (g : F' →+* L)) x.left).symm

theorem mapPoint_id (x : Point A F) : mapPoint A (AlgHom.id K F) x = x := by
  ext1
  exact (congrArg (· ≫ x.left) (Spec.map_id (.of F))).trans (Category.id_comp _)

theorem mapPoint_injective (e : F →ₐ[K] L) : Function.Injective (mapPoint A e) := by
  intro x y h
  have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (e : F →+* L)))
  ext1
  exact this.left_cancellation _ _ (congrArg (·.left) h)

end points

variable [Algebra k F] [Algebra k F'] [Algebra k L]

theorem exists_functionField [Algebra F L] [IsScalarTower k F L] [Algebra.IsAlgebraic F L]
    (hF : Fn k F) (hF' : Fn k F') {n : ℕ} (c : Fin n → F' →ₐ[k] L) :
    ∃ M : IntermediateField F L, Fn k M ∧ ∀ i x, c i x ∈ M := by
  obtain ⟨s, hs⟩ := hF'.1
  let M := IntermediateField.adjoin F (⋃ i, c i '' s)
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.1 hF.1
  have : Algebra.EssFiniteType F M := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_adjoin_of_finite (Set.toFinite _))
  refine ⟨M, ⟨IntermediateField.fg_top_iff.2 (.comp k F M), ?_⟩, fun i x => ?_⟩
  · rw [← trdeg_add_eq k F, hF.2, trdeg_eq_zero, add_zero]
  · have h : IntermediateField.adjoin k (s : Set F') ≤ (M.restrictScalars k).comap (c i) :=
      IntermediateField.adjoin_le_iff.2 fun z hz =>
        IntermediateField.subset_adjoin F _ (Set.mem_iUnion.2 ⟨i, z, hz, rfl⟩)
    exact h (hs ▸ IntermediateField.mem_top)

theorem exists_eq_mapDomain (push : PushForward) [CharZero k] [IsAlgClosed k] (hF : Fn k F)
    (hL : Fn k L) (e : F →ₐ[k] L) {y : To k L} {x : To k F} (h : Ph e.toRingHom y x)
    {E : Pl k L →₀ ℤ} (hE : y.1 = E) :
    ∃ r : Pl k L → Pl k F, (∀ W, (r W).1 = W.1.comap e.toRingHom) ∧ x.1 = E.mapDomain r := by
  obtain ⟨E', r', hr', hE', hx⟩ := h
  obtain ⟨r, hr, h⟩ := push k F L hF hL e
  obtain rfl : r' = r := funext fun W => Subtype.ext ((hr' W).trans (hr W).symm)
  have := h (E' - E) (by rw [QuotientAddGroup.mk_sub, ← hE, ← hE', sub_self])
  rw [Finsupp.mapDomain_sub, QuotientAddGroup.mk_sub, sub_eq_zero] at this
  exact ⟨r', hr, hx.trans this⟩

variable [Algebra K k] [Algebra K F] [IsScalarTower K k F] [Algebra K F'] [IsScalarTower K k F']
  {J : AbelianVariety K} {α : Point J F'} {a : Pl k F' → Point J k}

theorem degree_eq_zero (hJ : IsJacobian J α a) {x : To k F'} {D : Pl k F' →₀ ℤ} (hD : x.1 = D) :
    D.sum (fun _ n => n) = 0 := by
  obtain ⟨n, hn, h⟩ := IsOfFinAddOrder.exists_nsmul_eq_zero x.2
  have : Finsupp.degree (n • D) = 0 :=
    ((hJ.abel (n • D)).1 (by rwa [QuotientAddGroup.mk_nsmul, ← hD])).1
  rw [map_nsmul] at this
  exact (smul_eq_zero.1 this).resolve_left hn.ne'

theorem exists_eq_prod [IsAlgClosed L] [Algebra K L] [IsScalarTower K k L] (hJ : IsJacobian J α a)
    (β : Point J L) : ∃ (n : ℕ) (c : Fin n → F' →ₐ[k] L) (m : Fin n → ℤ) (y : Point J k),
      β = mapPoint J (IsScalarTower.toAlgHom K k L) y *
        ∏ i, mapPoint J ((c i).restrictScalars K) α ^ m i := by
  have h := (hJ.generates L).ge (Subgroup.mem_top β)
  rw [Subgroup.closure_union, ← MonoidHom.coe_range, Subgroup.closure_eq, Subgroup.mem_sup] at h
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := h
  obtain ⟨m, rfl⟩ := Subgroup.mem_closure_range_iff.1 hz
  let σ := m.support.equivFin.symm
  refine ⟨_, fun i => σ i, fun i => m (σ i), y, ?_⟩
  rw [Finsupp.prod, ← Finset.prod_coe_sort, ← σ.prod_comp]

theorem exists_covering (hF : Fn k F) (hF' : Fn k F') (hJ : IsJacobian J α a) (β : Point J F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower K k L)
      (n : ℕ) (e : F →ₐ[k] L) (c : Fin n → F' →ₐ[k] L) (m : Fin n → ℤ) (y : Point J k), Fn k L ∧
      mapPoint J (e.restrictScalars K) β = mapPoint J (IsScalarTower.toAlgHom K k L) y *
        ∏ i, mapPoint J ((c i).restrictScalars K) α ^ m i := by
  obtain ⟨n, c, m, y, h⟩ :=
    exists_eq_prod hJ (mapPoint J (IsScalarTower.toAlgHom K F (AlgebraicClosure F)) β)
  obtain ⟨M, hM, hc⟩ := exists_functionField hF hF' c
  have : IsScalarTower K k M := .of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K k (AlgebraicClosure F) x)
  let c' (i : Fin n) : F' →ₐ[k] M := (c i).codRestrict (M.restrictScalars k).toSubalgebra (hc i)
  refine ⟨M, _, _, _, this, n, IsScalarTower.toAlgHom k F M, c', m, y, hM,
    mapPoint_injective J (M.val.restrictScalars K) ?_⟩
  simp only [map_mul, map_prod, map_zpow, mapPoint_mapPoint]
  exact h

theorem hasValue_mapPoint (values : Values) [IsAlgClosed k] [Algebra K L] [IsScalarTower K k L]
    (hF : Fn k F) (hL : Fn k L) (e : F →ₐ[k] L) {V : Pl k F} {W : Pl k L}
    (hW : V.1 = W.1.comap e.toRingHom) {x : Point J F} {y : Point J k} (h : HasValue J V x y) :
    HasValue J W (mapPoint J (e.restrictScalars K) x) y := by
  rw [← mapPoint_id J y]
  exact (values K k F J hF).map L hL (e.restrictScalars K) .refl V W x y e.commutes hW h

end Hom

theorem homIsCorrespondence_of (push : PushForward) (values : Values)
    (torsion : TorsionOfJacobian) : HomIsCorrespondence := by
  intro K k F F' _ _ _ _ _ _ _ _ _ _ _ _ _ J J' α α' a a' f _ hF hF' hJ hJ'
  obtain ⟨t, -, ht, -⟩ := torsion K k F J α a hF hJ
  obtain ⟨t', hinj, ht', hsurj, -⟩ := torsion K k F' J' α' a' hF' hJ'
  let g : Point J k →* Point J' k := IsMonHom.monoidHom f _
  have hrange (x : To k F) : ∃ x', t' x' = g.toAdditive (t x) := by
    obtain ⟨n, hn, h⟩ := IsOfFinAddOrder.exists_nsmul_eq_zero x.2
    exact hsurj _ ((g.toAdditive.comp t).isOfFinAddOrder
      (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, Subtype.ext h⟩))
  choose φ hφ using hrange
  refine ⟨.mk' φ fun x y => hinj (by simp only [map_add, hφ]), ?_, fun x y h => ?_⟩
  swap
  · rw [ht', AddMonoidHom.mk'_apply, hφ, ← (ht x y).1 h]
    rfl
  obtain ⟨L, _, _, _, _, n, e, c, m, y₀, hL, h⟩ := Hom.exists_covering hF hF' hJ' (α ≫ f)
  refine ⟨L, _, _, n, e, c, m, hL, ?_⟩
  rintro y x z ⟨E, r, hr, hy, hx⟩ hz
  choose s hs hz using fun i => Hom.exists_eq_mapDomain push hF' hL (c i) (hz i) hy
  have hvalue (W : Pl k L) : g (a (r W)) = y₀ * ∏ i, a' (s i W) ^ m i := by
    obtain ⟨v, hv⟩ := (values K k L J' hL).value W
    have h₁ := Hom.hasValue_mapPoint values hF hL e (hr W)
      ((values K k F J hF).comp J' f _ _ _ (hJ.value _))
    have h₂ (i) := (hv _ _).1 (Hom.hasValue_mapPoint values hF' hL (c i) (hs i W) (hJ'.value _))
    refine ((hv _ _).1 h₁).symm.trans ?_
    simp only [h, map_mul, map_prod, map_zpow, h₂, (hv _ _).1 ((values K k L J' hL).const W y₀)]
  have hdegree : ∑ W ∈ E.support, E W = 0 :=
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl).symm.trans
      (Hom.degree_eq_zero hJ hx)
  have hx' : (t x).toMul = ∏ W ∈ E.support, a (r W) ^ E W :=
    (ht _ _).1 ⟨_, hx, Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) fun _ => zpow_add _⟩
  have hz' (i) : (t' (z i)).toMul = ∏ W ∈ E.support, a' (s i W) ^ E W :=
    (ht' _ _).1 ⟨_, hz i, Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) fun _ => zpow_add _⟩
  have hconst : ∏ W ∈ E.support, y₀ ^ E W = 1 :=
    (map_sum (zmultiplesHom _ (Additive.ofMul y₀)) E E.support).symm.trans
      (by rw [hdegree, map_zero]; rfl)
  refine hinj ((hφ x).trans (Additive.toMul.injective ?_))
  change g (t x).toMul = _
  simp only [hx', map_prod, map_zpow, hvalue, mul_zpow, Finset.prod_mul_distrib, hconst,
    _root_.one_mul, map_sum, map_zsmul, toMul_sum, toMul_zsmul, hz', ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  simp only [Int.mul_comm]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
