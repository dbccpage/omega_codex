import Mathlib

namespace GaussianCohomology.Bertini
open Module Algebra Cardinal

variable {k F L σ : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [EssFiniteType k F] [Fintype σ]

instance instFiniteDerivation : Module.Finite F (Derivation k F F) := .equiv (KaehlerDifferential.linearMapEquivDerivation k F)

variable (k F) in
theorem trdeg_le_finrank : trdeg k F ≤ finrank F (Derivation k F F) := by
  obtain ⟨ι, u, -, sp, li⟩ := exists_linearIndependent' F (KaehlerDifferential.D k F)
  have := li.finite
  let E := IntermediateField.adjoin k (.range u)
  have z : KaehlerDifferential.map k E F F = 0 := LinearMap.ext_on_range (sp.trans (KaehlerDifferential.span_range_derivation k F)) fun i =>
    (KaehlerDifferential.map_D k E F F (u i)).trans ((KaehlerDifferential.D E F).map_algebraMap ⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩)
  have : FormallyUnramified E F := ⟨subsingleton_of_forall_eq 0 ((KaehlerDifferential.map_surjective k E F).forall.2 fun x => congr($z x))⟩
  have := EssFiniteType.of_comp k E F
  have := FormallyUnramified.finite_of_free E F
  have : Algebra.IsAlgebraic (adjoin k (.range u)) F := IntermediateField.isAlgebraic_adjoin_iff_top.1 (inferInstanceAs (Algebra.IsAlgebraic E F))
  rw [← (KaehlerDifferential.linearMapEquivDerivation k F).finrank_eq, Subspace.dual_finrank_eq]
  exact (IsAlgebraic.trdeg_le_cardinalMk k (.range u)).trans (mk_range_le.trans li.cardinalMk_le_finrank)

theorem card_le {t : σ → L} (ht : AlgebraicIndependent k t) (T : Finset L) (h : ∀ i, t i ∈ adjoin F (T : Set L)) :
    Fintype.card σ ≤ finrank F (Derivation k F F) + T.card := by
  rw [adjoin_eq_range] at h
  set φ := MvPolynomial.aeval (R := F) (Subtype.val : ↥(T : Set L) → L)
  have a := (AlgebraicIndependent.of_comp (x := fun i => (⟨t i, h i⟩ : φ.range)) (φ.range.val.restrictScalars k) ht).cardinalMk_le_trdeg
  have b := trdeg_le_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  rw [← trdeg_add_eq k F] at a
  have := a.trans (add_le_add (trdeg_le_finrank k F) b)
  simp only [MvPolynomial.trdeg_of_isDomain, lift_id, mk_fintype, Finset.coe_sort_coe, Fintype.card_coe] at this
  exact_mod_cast this

def equations (F : Type) [Field F] [Algebra F L] (t : σ → L) (S : Finset L) : Submodule F (σ → F) :=
  (adjoin F (S : Set L)).toSubmodule.comap (Fintype.linearCombination F t)

theorem finrank_equations_le {t : σ → L} (ht : AlgebraicIndependent k t) (S : Finset L) :
    finrank F (equations F t S) ≤ finrank F (Derivation k F F) + S.card := by
  classical
  obtain ⟨V, c⟩ := (equations F t S).exists_isCompl
  let T := Finset.univ.image fun i => Fintype.linearCombination F t (finBasis F V i)
  have top : ⊤ ≤ equations F t (S ∪ T) := c.sup_eq_top.ge.trans <| sup_le (fun _ m => adjoin_mono (by simp) m) <| by
    rw [← V.map_subtype_top, ← (finBasis F V).span_eq, Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin (by simp [T])
  have a := card_le (F := F) ht (S ∪ T) fun i => by simpa [equations] using top (x := Pi.single i 1) trivial
  have b := Submodule.finrank_add_eq_of_isCompl c
  have : T.card ≤ finrank F V := Finset.card_image_le.trans (by simp)
  have := Finset.card_union_le S T
  rw [finrank_fintype_fun_eq_card] at b
  omega

end GaussianCohomology.Bertini
