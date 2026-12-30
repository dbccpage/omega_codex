import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.RamifiedCharacter
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.InertiaEigenvalueBound
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open Classical Polynomial Kronecker Matrix
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 CongruenceComparison RootsAtPlace RankOneTwistsMain InertiaEigenvalueBound
theorem weights_of_traceFormula_of_rootPoleBounds : DifferentInCovers → ProductFormulaTraceTheory.LFunctionRationality → LFunctionRootPoleBounds → LocalEigenvaluesNormLeOne := by
  intro hF hT hG ka K _ _ _ _ l _ sq r hK hl hsq σ S A io ⟨_, hA⟩ V
  have : Infinite (P ka K) := FunctionFieldLFunctionRoots.infPl_holds ka K hK
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert V S)
  rw [Finset.mem_insert, not_or] at hy
  obtain ⟨p, n, hB, hr, χ, c, x1, x2, x3⟩ := RamifiedCharacter.chi hF hl hK y
  have O : IsOpenGaloisSubgroup₂ (⊤ : Subgroup (GK K)) := isOpen_univ
  obtain ⟨b, hb⟩ := p0 l _ ka K hB _ hr
  have hd := fun x => And.intro (hb x).1 ((hb x).2 _ (hb x).1).2.1
  have f1 : IsEllAdicRepUnramifiedOff ⊤ (B2.sS S) fun g => (σ.ρ g).val := ⟨hm_top_galoisRep_val σ, σ.cont.continuousOn, σ.fin.imp fun _ e => ⟨e.1, fun g _ => e.2 g⟩, fun g _ ⟨s, a, b⟩ => by
    obtain ⟨x, hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) a.1
    exact congrArg Units.val ((hA x fun e => a.2 ⟨x, e, hx⟩).1.1 s hx.symm g b)⟩
  have f2 : ∀ x ∉ S, A x = FrobeniusRootsAtPlace ka (fun g => (σ.ρ g).val) x := fun x hx => by
    obtain ⟨s, e, a⟩ := fx hB x
    exact ((hA x hx).1.2 s e _ a).symm
  obtain ⟨Y, Yv, y1, -, -, y4⟩ := duality_three_holds l _ ka K hB ⊤ _ _ _ O (b V).2 (isEllAdicRepUnramifiedOff_mono f1 (Set.subset_univ _))
  have u := fun Z => iv_unique (Z := Z) hB σ y1 (hb V).2
  refine ⟨⟨Y, ?_, u⟩, fun Z hZ a ha => ?_⟩
  · obtain ⟨k, b', M, h1, h2, h3, e⟩ := y1
    exact ⟨_, _, (hb V).1, (((hb V).2 _ (hb V).1).2.2 _).2 ((hd V).2 ▸ (lo hB O (b V).2).2), k, b', M, h1, fun v => (h2 v).trans (by simp), h3, e⟩
  rw [u Z hZ] at ha
  refine ⟨fun z => y4 (Multiset.mem_add.2 (.inl (z ▸ ha))), ?_⟩
  replace ha := (ey y1 a).1 ha
  obtain ⟨g, g1, g2⟩ := x3 _ (hb y).1
  have g3 : (σ.ρ g).val = 1 := congrArg Units.val ((hA y hy.2).1.1 _ (hb y).1 g g1)
  have n1 : ∀ g, ‖io (c g)‖ = 1 := fun g => (pow_eq_one_iff_of_nonneg (norm_nonneg _) hB.1.ne_zero).1 (by rw [← norm_pow, ← map_pow, (x2 g).2, map_one, norm_one])
  let T := insert y (insert V S)
  have F1 := isEllAdicRepUnramifiedOff_mono (Z := B2.sS T) f1 fun _ ⟨z, h, e⟩ => ⟨z, by simp [T, h], e⟩
  have ind : ∀ m : ℕ, ∃ (d : ℕ) (f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (LadicAlgebraicClosure₂ l) d) (e : LadicAlgebraicClosure₂ l), IsEllAdicRepUnramifiedOff ⊤ (B2.sS T) f ∧ (∀ x ∉ T, ∀ a ∈ FrobeniusRootsAtPlace ka f x, ‖io a‖ = 1) ∧ f g = c g • 1 ∧
      HasInertiaFixedEigenvector p f (b V).1.out e ∧ ‖io e‖ = ‖io a‖ ^ m := fun m => by
    induction m with
    | zero =>
      refine ⟨1, χ, c _, isEllAdicRepUnramifiedOff_mono x1 (Set.singleton_subset_iff.2 ⟨y, by simp [T], rfl⟩), fun x _ a ha => ?_, (x2 g).1,
        ⟨1, one_ne_zero, fun i hi => ?_, by rw [(x2 _).1, smul_mulVec, one_mulVec]⟩, by rw [n1, pow_zero]⟩
      · obtain ⟨v, v0, e⟩ := (rv _ _).1 ha
        rw [(x2 _).1, smul_mulVec, one_mulVec] at e
        rw [← smul_left_injective _ v0 e, n1]
      · rw [ui x1 (fun z => hy.1 (Subtype.ext z).symm) _ (hb V).1 i hi, one_mulVec]
    | succ m ih =>
      obtain ⟨d, f, e, h1, h2, h3, h4, h5⟩ := ih
      refine ⟨_, _, _, isEllAdicRepUnramifiedOff_tensor F1 h1, fun x hx a ha => ?_, ?_, et ha h4, by rw [map_mul, norm_mul, h5, pow_succ']⟩
      · have hx' : x ∉ S := fun z => hx (by simp [T, z])
        rw [rt F1.1 h1.1, Sat.mul, ← f2 x hx'] at ha
        obtain ⟨a1, b1, ha⟩ := Multiset.mem_bind.1 ha
        obtain ⟨a2, b2, rfl⟩ := Multiset.mem_map.1 ha
        rw [map_mul, norm_mul, (hA x hx').2 _ b1, h2 x hx _ b2, one_mul]
      · simp [tn, g3, h3, Matrix.kronecker_smul, Matrix.submatrix_smul]
  by_contra z
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((Nat.card ka : ℝ) ^ V.deg) (not_le.1 z)
  obtain ⟨d, f, e, h1, h2, h3, h4, h5⟩ := ind m
  exact hm.not_ge (h5 ▸ key hT hG hB hr hsq hl b hd io (by simp [T]) (by simp [T]) hy.1 h1 h2 g1 g2 h3 h4)
end PadicSections.G.PurityGeneralLinear
