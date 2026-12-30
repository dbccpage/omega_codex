import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

open IntermediateField in
theorem HilbertianFields.HilbertianProofs.hilbertianSmallExtension_of_tiedConjugatesCriterion (crit : HilbertianFields.TiedConjugatesCriterion) (iso : HilbertianFields.HilbertianOfRingEquiv) : HilbertianFields.HilbertianSmallExtension := by
  classical
  intro K M _ _ _ _ hK hs
  let φ : M →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let e : φ.fieldRange ≃+* M := (AlgEquiv.ofInjectiveField φ : M ≃ₐ[K] φ.fieldRange).symm.toRingEquiv
  have h : HilbertianFields.Hilbertian φ.fieldRange := by
    refine crit K (AlgebraicClosure K) φ.fieldRange ∅ hK (by simp) fun d => ?_
    let A : Set M := {x | (minpoly K x).natDegree ≤ d}
    let g : M → IntermediateField K M := fun x => K⟮x⟯
    have fin : (g '' A).Finite := by
      refine ((Set.finite_Icc 1 d).biUnion fun j hj => hs j hj.1).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      exact Set.mem_biUnion (x := (minpoly K x).natDegree) ⟨minpoly.natDegree_pos hi, hx⟩
        (IntermediateField.adjoin.finrank hi)
    have ex : ∀ F ∈ g '' A, ∃ x, g x = F := fun F ⟨x, _, hx⟩ => ⟨x, hx⟩
    choose! r hr using ex
    refine ⟨fin.toFinset.image fun F => φ (r F), ?_⟩
    rintro _ ⟨m, rfl⟩ hd a ha -
    have hm : m ∈ A := by
      have := minpoly.algHom_eq φ φ.injective m
      show (minpoly K m).natDegree ≤ d
      rw [← this]
      exact hd
    have hg : g m ∈ g '' A := ⟨m, hm, rfl⟩
    have key : ∀ y ∈ K⟮r (g m)⟯, a (φ y) = φ y := fun y hy => by
      induction hy using IntermediateField.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.1 hx]
        exact ha _ (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 hg))
      | algebraMap x => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | inv x _ hx => simp [hx]
      | mul x y _ _ hx hy => simp [hx, hy]
    refine key m ?_
    have q : K⟮r (g m)⟯ = K⟮m⟯ := hr _ hg
    rw [q]
    exact mem_adjoin_simple_self K m
  first
    | exact iso _ _ e h
    | exact iso _ _ ⟨e⟩ h
    | exact iso _ _ h e
    | exact iso _ _ h ⟨e⟩
