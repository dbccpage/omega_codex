import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.OrdinaryChainsPrimeField
open CategoryTheory _root_.ArtinAllFields.EF.Sh

theorem homology_le {F ι : Type} [Field F] [Fintype ι] {Y : ArtinAllFields.OperatorCalculus.Cx F} {i j l : ℤ} (hi : i + 1 = j) (hl : j + 1 = l) (c : ι → Y.X j)
    (hc : ∀ a, (Y.d j l).hom (c a) = 0) (h : ∀ y, (Y.d j l).hom y = 0 → y ∈ Submodule.span F (Set.range c) ⊔ LinearMap.range (Y.d i j).hom) :
    Module.Finite F (Y.homology j) ∧ Module.finrank F (Y.homology j) ≤ Fintype.card ι := by
  subst hi hl
  let S := Y.sc' i (i + 1) (i + 1 + 1)
  let e : Y.homology (i + 1) ≃ₗ[F] LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles :=
    ((ShortComplex.homologyMapIso (Y.isoSc' i (i + 1) (i + 1 + 1) (by simp) (by simp))) ≪≫ S.moduleCatHomologyIso).toLinearEquiv
  let q : (ι → F) →ₗ[F] _ := (LinearMap.range S.moduleCatToCycles).mkQ ∘ₗ
    Fintype.linearCombination F (fun a => (⟨c a, hc a⟩ : LinearMap.ker S.g.hom))
  have sur : Function.Surjective q := by
    intro x
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨u, hu, v, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h y hy)
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hu
    refine ⟨t, (Submodule.Quotient.eq _).2 ⟨-w, Subtype.ext ?_⟩⟩
    show (Y.d i (i + 1)).hom (-w) = _
    simp only [map_neg, ← e, Fintype.linearCombination_apply, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
    exact (sub_add_cancel_left _ _).symm
  exact ⟨Module.Finite.of_surjective (e.symm.toLinearMap ∘ₗ q) (e.symm.surjective.comp sur),
    (LinearMap.finrank_le_finrank_of_surjective (f := e.symm.toLinearMap ∘ₗ q) (e.symm.surjective.comp sur)).trans (by simp)⟩

theorem exists_cycles {F : Type} [Field F] {Y : ArtinAllFields.OperatorCalculus.Cx F} (i j l : ℤ) (hi : i + 1 = j) (hl : j + 1 = l) [Module.Finite F (Y.homology j)] :
    ∃ c : Fin (Module.finrank F (Y.homology j)) → Y.X j, (∀ a, (Y.d j l).hom (c a) = 0) ∧
      ∀ y, (Y.d j l).hom y = 0 → y ∈ Submodule.span F (Set.range c) ⊔ LinearMap.range (Y.d i j).hom := by
  subst hi hl
  let S := Y.sc' i (i + 1) (i + 1 + 1)
  let e : Y.homology (i + 1) ≃ₗ[F] LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles :=
    ((ShortComplex.homologyMapIso (Y.isoSc' i (i + 1) (i + 1 + 1) (by simp) (by simp))) ≪≫ S.moduleCatHomologyIso).toLinearEquiv
  let b := (Module.finBasis F (Y.homology (i + 1))).map e
  choose c hc using fun a => Submodule.mkQ_surjective _ (b a)
  refine ⟨fun a => (c a).1, fun a => (c a).2, fun y hy => ?_⟩
  let z : LinearMap.ker S.g.hom := ⟨y, hy⟩
  have : z - ∑ a, b.repr (Submodule.Quotient.mk z) a • c a ∈ LinearMap.range S.moduleCatToCycles := by
    refine (Submodule.Quotient.eq _).1 ((b.sum_repr _).symm.trans ?_)
    show _ = (LinearMap.range S.moduleCatToCycles).mkQ _
    rw [map_sum]
    simp only [map_smul, hc]
  obtain ⟨w, hw⟩ := this
  refine Submodule.mem_sup.2 ⟨∑ a, b.repr (Submodule.Quotient.mk z) a • (c a).1,
    sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩), _, ⟨w, rfl⟩, ?_⟩
  have := congrArg Subtype.val hw
  simp [z] at this
  exact eq_sub_iff_add_eq'.1 this

theorem homology_baseChange_finrank_le {F k : Type} [Field F] [Field k] {φ : F →+* k} {Y : ArtinAllFields.OperatorCalculus.Cx F} {Y' : ArtinAllFields.OperatorCalculus.Cx k} (m : PatchedBaseChange.SemilinearChainMap₂ φ Y Y')
    (U : ∀ n, PatchedBaseChange.Univ (m.f n)) (j : ℤ) [Module.Finite F (Y.homology j)] :
    Module.Finite k (Y'.homology j) ∧ Module.finrank k (Y'.homology j) ≤ Module.finrank F (Y.homology j) := by
  obtain ⟨c, hc, gen⟩ := exists_cycles (Y := Y) (j - 1) j (j + 1) (by omega) rfl
  have h := homology_le (Y := Y') (i := j - 1) (by omega) rfl (fun a => m.f j (c a)) (fun a => by rw [m.d, hc, map_zero]) fun y hy => ?_
  · simpa using h
  obtain ⟨s, hs⟩ : ∃ s : Y.X (j + 1) →ₗ[F] Y.X j, ∀ x, (Y.d j (j + 1)).hom (s ((Y.d j (j + 1)).hom x)) = (Y.d j (j + 1)).hom x := by
    obtain ⟨g, hg⟩ := (Y.d j (j + 1)).hom.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
    obtain ⟨s, hs⟩ := g.exists_extend
    refine ⟨s, fun x => ?_⟩
    have a := LinearMap.congr_fun hs ⟨_, x, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at a
    rw [a]
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  obtain ⟨s', hs'⟩ := (U (j + 1)).lift ((m.f j).comp s)
  let P := Submodule.span k (Set.range fun a => m.f j (c a)) ⊔ LinearMap.range (Y'.d (j - 1) j).hom
  have := (U j).mem (P.comap (LinearMap.id - s' ∘ₗ (Y'.d j (j + 1)).hom)) (fun v => ?_) y
  · simpa [P, hy] using this
  have z : (Y.d j (j + 1)).hom (v - s ((Y.d j (j + 1)).hom v)) = 0 := by simp [hs]
  obtain ⟨u, hu, w, ⟨t, rfl⟩, e⟩ := Submodule.mem_sup.1 (gen _ z)
  have img : m.f j u ∈ Submodule.span k (Set.range fun a => m.f j (c a)) := by
    clear e
    induction hu using Submodule.span_induction with
    | mem x h => obtain ⟨a, rfl⟩ := h; exact Submodule.subset_span ⟨a, rfl⟩
    | zero => simp
    | add x y _ _ a b => simpa using add_mem a b
    | smul r x _ a => simpa using Submodule.smul_mem _ (φ r) a
  refine Submodule.mem_sup.2 ⟨_, img, _, ⟨m.f (j - 1) t, rfl⟩, ?_⟩
  simp [m.d, hs', ← map_sub, ← e]

end ArtinAllFieldsProofs.OrdinaryChainsPrimeField
