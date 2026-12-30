import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SplitPolynomial
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.StandardRepresentation

open NumberField Polynomial IntermediateField

noncomputable section
namespace GeneralLinearForms.Examples₂
namespace SplitField
open GeneralLinearForms.Examples₂.Poly
variable {n : ℕ} {E : Type} [Field E] [CharZero E]

theorem aeval_poly {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) : aeval x (poly R n) = (poly S n).eval x := by
  rw [← poly_map (algebraMap R S), eval_map_algebraMap]

theorem minpoly_root (hn : 1 ≤ n) {a : E} (ha : (poly E n).eval a = 0) : minpoly ℚ a = poly ℚ n :=
  (minpoly.eq_of_irreducible_of_monic (s_poly n hn).2.2.1 (by rw [aeval_poly, ha]) (monic_deg ℚ n).1).symm

theorem stabiliser (hn : 1 ≤ n) [Normal ℚ E] {a b c : E} (ha : (poly E n).eval a = 0) (hb : (poly E n).eval b = 0) (hc : (poly E n).eval c = 0)
    (ba : b ≠ a) (ca : c ≠ a) : ∃ g : Gal(E/ℚ), g a = a ∧ g b = c := by
  obtain ⟨u, Q, hQ, iQ⟩ := (s_poly n hn).2.2.2.2
  have ia : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hu : u ∈ (minpoly ℚ a).aroots ℚ_[3] := by
    rw [mem_aroots, minpoly_root hn ha, aeval_poly, hQ]
    exact ⟨(monic_deg ℚ n).1.ne_zero, by simp⟩
  let j := (algHomAdjoinIntegralEquiv ℚ ia).symm ⟨u, hu⟩
  have ju : j (AdjoinSimple.gen ℚ a) = u := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ia _
  have r : (poly ℚ⟮a⟯ n).IsRoot (AdjoinSimple.gen ℚ a) := by
    apply (algebraMap ℚ⟮a⟯ E).injective
    rw [map_zero, ← eval₂_hom, ← eval_map, poly_map]
    exact ha
  obtain ⟨T, hT⟩ := dvd_iff_isRoot.2 r
  have mT : T.Monic := (monic_X_sub_C _).of_mul_monic_left (hT ▸ (monic_deg _ n).1)
  have iT : Irreducible T := by
    refine Monic.irreducible_of_irreducible_map (j : ℚ⟮a⟯ →+* ℚ_[3]) T mT ?_
    have h := congrArg (Polynomial.map (j : ℚ⟮a⟯ →+* ℚ_[3])) hT
    rw [poly_map, hQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, ju] at h
    rwa [← mul_left_cancel₀ (X_sub_C_ne_zero u) h]
  have mp : ∀ x : E, (poly E n).eval x = 0 → x ≠ a → minpoly ℚ⟮a⟯ x = T := fun x hx xa => by
    refine (minpoly.eq_of_irreducible_of_monic iT ?_ mT).symm
    rw [← aeval_poly (R := ℚ⟮a⟯), hT, map_mul, map_sub, aeval_X, aeval_C, AdjoinSimple.algebraMap_gen] at hx
    exact (mul_eq_zero.1 hx).resolve_left (sub_ne_zero.2 xa)
  have := Normal.tower_top_of_normal ℚ ℚ⟮a⟯ E
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit E).1 ((mp c hc ca).trans (mp b hb ba).symm)
  exact ⟨g.restrictScalars ℚ, g.commutes (AdjoinSimple.gen ℚ a), hg⟩

theorem root_iff (x : E) : x ∈ (poly ℚ n).rootSet E ↔ (poly E n).eval x = 0 := by
  rw [mem_rootSet_of_ne (monic_deg ℚ n).1.ne_zero, aeval_poly]

theorem rep (hn : 1 ≤ n) [IsSplittingField ℚ E (poly ℚ n)] : ∃ r : Gal(E/ℚ) →* GL (Fin n) ℂ, LanglandsGroupStatements.IsIrreducible r := by
  have := IsSplittingField.finiteDimensional E (poly ℚ n)
  have := Normal.of_isSplittingField (E := E) (poly ℚ n)
  have hc := card_rootSet_eq_natDegree (s_poly n hn).2.2.1.separable (IsSplittingField.splits E (poly ℚ n))
  rw [(monic_deg ℚ n).2] at hc
  let e := Fintype.equivFinOfCardEq hc
  let π : Gal(E/ℚ) →* Equiv.Perm (Fin (n + 1)) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Gal(E/ℚ) ((poly ℚ n).rootSet E))
  have hπ : ∀ g a b, π g a = b ↔ g (e.symm a) = e.symm b := fun g a b => by
    show e (g • e.symm a) = b ↔ _
    rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
    rfl
  have hr : ∀ a, (poly E n).eval (e.symm a : E) = 0 := fun a => (root_iff _).1 (e.symm a).2
  have ne : ∀ a b, b ≠ a → (e.symm b : E) ≠ e.symm a := fun a b h h' => h (e.symm.injective (Subtype.ext h'))
  refine s_standard _ n π (fun a b => ?_) fun a b c ba ca => ?_
  · obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit E).1 ((minpoly_root hn (hr b)).trans (minpoly_root hn (hr a)).symm)
    exact ⟨g, (hπ _ _ _).2 hg⟩
  · simp only [hπ]
    exact stabiliser hn (hr a) (hr b) (hr c) (ne _ _ ba) (ne _ _ ca)

theorem real (hn : 1 ≤ n) [IsSplittingField ℚ E (poly ℚ n)] : IsTotallyReal E := by
  refine ⟨fun v => InfinitePlace.isReal_iff.2 ?_⟩
  generalize v.embedding = φ
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have hx : x ∈ Algebra.adjoin ℚ ((poly ℚ n).rootSet E) := by rw [IsSplittingField.adjoin_rootSet]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    have h : ((poly ℝ n).map (algebraMap ℝ ℂ)).IsRoot (φ x) := by
      rw [poly_map, ← poly_map φ]
      exact IsRoot.map ((root_iff x).1 hx)
    obtain ⟨y, hy⟩ := (s_poly n hn).2.2.2.1.mem_range_of_isRoot (monic_deg ℝ n).1.ne_zero h
    rw [ComplexEmbedding.conjugate_coe_eq, ← hy]
    exact Complex.conj_ofReal y
  | algebraMap r =>
    exact DFunLike.congr_fun (Subsingleton.elim ((ComplexEmbedding.conjugate φ).comp (algebraMap ℚ E)) (φ.comp (algebraMap ℚ E))) r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end SplitField

theorem s_field : St_field := fun n hn => by
  let E := (poly ℚ n).SplittingField
  have : NumberField E := {}
  have hs : IsSplittingField ℚ E (poly ℚ n) := IsSplittingField.splittingField _
  obtain ⟨r, hr⟩ := SplitField.rep (E := E) hn
  exact ⟨E, inferInstance, this, IsGalois.of_separable_splitting_field (s_poly n hn).2.2.1.separable, r, hr, SplitField.real hn⟩

end GeneralLinearForms.Examples₂
