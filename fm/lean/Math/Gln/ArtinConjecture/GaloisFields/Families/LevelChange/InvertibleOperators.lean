import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.MatchingDescent
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelMatchingDescent
open ArtinGalois.Fam
variable {R : Type} [CommRing R]

theorem inj_fittingInvertiblePart {M : Type} [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M] (T : M →ₗ[R] M) :
    ∀ x ∈ fittingInvertiblePart T, T x = 0 → x = 0 := by
  intro x hx h0
  have hc := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow T
  have hk : x ∈ ⨆ n, LinearMap.ker (T ^ n) :=
    Submodule.mem_iSup_of_mem 1 (by rw [LinearMap.mem_ker, pow_one]; exact h0)
  have := hc.1 (show Submodule.span R {x} ≤ _ by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hk)
    (show Submodule.span R {x} ≤ _ by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hx)
  rw [le_bot_iff, Submodule.span_singleton_eq_bot] at this
  exact this

theorem fold_good {X : CochainComplex (ModuleCat R) ℕ} {ι κ α : Type} (U : ι → (X ⟶ X)) (N : κ → (X ⟶ X))
    (e : α → ι) (hc : ∀ a j, U (e a) ≫ U j = U j ≫ U (e a)) (hcN : ∀ a k, U (e a) ≫ N k = N k ≫ U (e a))
    (i : ℕ) [IsArtinian R (X.homology i)] [IsNoetherian R (X.homology i)] (l : List α) :
    Set.MapsTo (HomologicalComplex.homologyMap (l.foldr (fun a g => U (e a) ≫ g) (𝟙 X)) i).hom
        (InvertibleNilpotentSummand X ι κ U N i) (InvertibleNilpotentSummand X ι κ U N i) ∧
      Set.InjOn (HomologicalComplex.homologyMap (l.foldr (fun a g => U (e a) ≫ g) (𝟙 X)) i).hom
        (InvertibleNilpotentSummand X ι κ U N i) := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, HomologicalComplex.homologyMap_id]
    exact ⟨fun x hx => hx, fun x _ y _ h => h⟩
  | cons a l ih =>
    simp only [List.foldr_cons]
    have hm : Set.MapsTo (HomologicalComplex.homologyMap (U (e a)) i).hom
        (InvertibleNilpotentSummand X ι κ U N i) (InvertibleNilpotentSummand X ι κ U N i) :=
      fun x hx => part3_map U N U N (U (e a)) (fun j => (hc a j).symm) (fun k => (hcN a k).symm) i x hx
    have hi : Set.InjOn (HomologicalComplex.homologyMap (U (e a)) i).hom (InvertibleNilpotentSummand X ι κ U N i) := by
      intro x hx y hy hxy
      have hs : x - y ∈ InvertibleNilpotentSummand X ι κ U N i := (InvertibleNilpotentSummand X ι κ U N i).sub_mem hx hy
      have hf : x - y ∈ fittingInvertiblePart (HomologicalComplex.homologyMap (U (e a)) i).hom := by
        have h1 := (Submodule.mem_inf.mp hs).1
        rw [Submodule.mem_iInf] at h1
        exact h1 (e a)
      exact sub_eq_zero.mp (inj_fittingInvertiblePart _ _ hf (by rw [map_sub, hxy, sub_self]))
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rw [homologyMap_comp_apply]; exact ih.1 (hm hx)
    · rw [homologyMap_comp_apply, homologyMap_comp_apply] at hxy
      exact hi hx hy (ih.2 (hm hx) (hm hy) hxy)

theorem fold_onto {X : CochainComplex (ModuleCat R) ℕ} {ι κ α : Type} (U : ι → (X ⟶ X)) (N : κ → (X ⟶ X))
    (e : α → ι) (hc : ∀ a j, U (e a) ≫ U j = U j ≫ U (e a)) (hcN : ∀ a k, U (e a) ≫ N k = N k ≫ U (e a))
    (i : ℕ) [IsArtinian R (X.homology i)] [IsNoetherian R (X.homology i)] (l : List α) :
    ∀ x ∈ InvertibleNilpotentSummand X ι κ U N i, ∃ y ∈ InvertibleNilpotentSummand X ι κ U N i,
      (HomologicalComplex.homologyMap (l.foldr (fun a g => U (e a) ≫ g) (𝟙 X)) i).hom y = x := by
  obtain ⟨hm, hi⟩ := fold_good U N e hc hcN i l
  let T' := (HomologicalComplex.homologyMap (l.foldr (fun a g => U (e a) ≫ g) (𝟙 X)) i).hom.restrict
    (p := InvertibleNilpotentSummand X ι κ U N i) (q := InvertibleNilpotentSummand X ι κ U N i) (fun x hx => hm hx)
  have hinj : Function.Injective T' := by
    intro x y hxy
    exact Subtype.ext (hi x.2 y.2 (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective T' := IsArtinian.surjective_of_injective_endomorphism T' hinj
  intro x hx
  obtain ⟨⟨y, hy⟩, hxy⟩ := hsurj ⟨x, hx⟩
  exact ⟨y, hy, congrArg Subtype.val hxy⟩

end ArtinGaloisProofs.LevelMatchingDescent
