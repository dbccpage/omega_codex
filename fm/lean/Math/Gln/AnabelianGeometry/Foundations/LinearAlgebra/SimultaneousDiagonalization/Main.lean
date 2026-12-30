import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SimultaneousDiagonalization.SquarefreeAnnihilator
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SimultaneousDiagonalization.EigenvalueField
noncomputable section
open Classical Polynomial Module Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem normal_diagonalizable_holds : DoubleCosetMass.CommutingNormalRationalMatrices := by
  intro X I Om _ _ _ _ w U T T' hw hU had
  set W := Submodule.span Om ((fun (u : X → ℚ) x => (u x : Om)) '' (U : Set (X → ℚ))) with hW
  let S : I ⊕ I → Matrix X X ℤ := Sum.elim T T'
  have hS : ∀ j, ∀ u ∈ U, ((S j).map (↑)).mulVecLin u ∈ U := by
    rintro (i | i) u hu
    exacts [(hU i u hu).1, (hU i u hu).2.1]
  have hSa : ∀ j x y, w x * S j x y = w y * S j.swap y x := by
    rintro (i | i) x y
    exacts [had i x y, (had i y x).symm]
  have hc : ∀ (M : Matrix X X ℤ) (u : X → ℚ), (M.map (↑)).mulVec (fun x => (u x : Om)) =
      fun x => (((M.map (↑)).mulVec u x : ℚ) : Om) := fun M u => int_matrix_mulVec_map_ringHom (Rat.castHom Om) M u
  have hSW : ∀ j, ∀ u ∈ W, ((S j).map (↑)).mulVecLin u ∈ W := by
    intro j
    refine (Submodule.span_le (p := W.comap ((S j).map (↑)).mulVecLin)).2 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.subset_span ⟨_, hS j u hu, (hc _ _).symm⟩
  let f : I ⊕ I → End ℚ U := fun j => LinearMap.restrict _ (hS j)
  let g : I ⊕ I → End Om W := fun j => LinearMap.restrict _ (hSW j)
  let φ : U →+ W := AddMonoidHom.mk' (fun u => ⟨fun x => (u.1 x : Om), Submodule.subset_span ⟨_, u.2, rfl⟩⟩)
    (fun a b => by ext x; simp)
  have hφ : Submodule.span Om (Set.range φ) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    refine Eq.trans ?_ hW.symm
    rw [Set.image_eq_range]; rfl
  let B := (WeightedBilinForm ℚ w).restrict U
  have Bs : ∀ u v, B u v = B v u := fun u v => weightedBilinForm_comm w _ _
  have Ba : ∀ u, B u u = 0 → u = 0 := fun u h => Subtype.ext (eq_zero_of_weightedBilinForm_self_eq_zero w hw _ h)
  have Bf : ∀ j u v, B (f j u) v = B u (f j.swap v) := fun j u v => weightedBilinForm_mulVec_adjoint w _ _ (hSa j) _ _
  have hm : ∀ i j, (∀ u ∈ U, ((S i * S j - S j * S i).map (↑)).mulVec u = 0) → Commute (f i) (f j) := by
    intro i j h
    refine LinearMap.ext fun u => Subtype.ext ?_
    have e : (S i * S j - S j * S i).map (Int.cast : ℤ → ℚ) =
        (S i).map (↑) * (S j).map (↑) - (S j).map (↑) * (S i).map (↑) := by
      ext x y; simp [Matrix.mul_apply]
    have := h u u.2
    rw [e, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero] at this
    exact this
  have c1 : ∀ i j, Commute (f (.inl i)) (f (.inl j)) := fun i j =>
    hm _ _ fun u hu => ((hU i u hu).2.2 j).1
  have c2 : ∀ i j, Commute (f (.inl i)) (f (.inr j)) := fun i j =>
    hm _ _ fun u hu => ((hU i u hu).2.2 j).2
  have cc : ∀ i j, Commute (f i) (f j) := by
    rintro (i | i) (j | j)
    · exact c1 i j
    · exact c2 i j
    · exact (c2 j i).symm
    · refine LinearMap.ext fun u => sub_eq_zero.1 (Ba _ ?_)
      have : ∀ t, B ((f (.inr i) * f (.inr j)) u - (f (.inr j) * f (.inr i)) u) t = 0 := fun t => by
        have : f (.inl i) (f (.inl j) t) = f (.inl j) (f (.inl i) t) := LinearMap.congr_fun (c1 i j).eq t
        simp only [map_sub, LinearMap.sub_apply, End.mul_apply, Bf, Sum.swap_inr, this, sub_self]
      exact this _
  obtain ⟨n, b, la, hla⟩ := exists_simultaneous_eigenbasis_of_squarefree φ hφ f g (fun j u => Subtype.ext (hc _ _)) cc
    fun j => exists_squarefree_aeval_eq_zero_of_normal B Bs Ba _ _ (cc j j.swap) (Bf j)
  have hl : ∀ a j, ((S j).map (↑)).mulVec (b a : X → Om) = la a j • (b a : X → Om) :=
    fun a j => congrArg Subtype.val (hla a j)
  have hb : ∀ a, (b a : X → Om) ≠ 0 := fun a h => b.ne_zero a (Subtype.ext h)
  let C := (WeightedBilinForm Om w).restrict W
  have Cs : ∀ u v, C u v = C v u := fun u v => weightedBilinForm_comm w _ _
  have Cl : ∀ u, (∀ v, C u v = 0) → u = 0 := fun u h =>
    Subtype.ext (eq_zero_of_mem_span_of_weightedBilinForm w hw U _ u.2 fun t ht => h (φ ⟨t, ht⟩))
  have Cn : C.Nondegenerate := ⟨Cl, fun u h => Cl u fun v => (Cs u v).trans (h v)⟩
  have Cg : ∀ j u v, C (g j u) v = C u (g j.swap v) := fun j u v => weightedBilinForm_mulVec_adjoint w _ _ (hSa j) _ _
  have Cd := LinearMap.BilinForm.apply_dualBasis_left Cn b
  have hsp : Submodule.span Om (Set.range fun a => (b a : X → Om)) = W := by
    have := congrArg (Submodule.map W.subtype) b.span_eq
    rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
  obtain ⟨E, hE, hmem⟩ := exists_finiteDimensional_field_eigenvalues_mem S _ la hb hl
  refine ⟨n, fun a => b a, fun a => C.dualBasis Cn b a, fun a i => la a (.inl i),
    fun a i => la a (.inr i), E, hE, hsp, fun a => ⟨?_, fun c => (Cs _ _).trans (Cd c a), fun i =>
      ⟨hmem _ _, isIntegral_eigenvalue_of_int_matrix _ _ _ (hb a) (hl a _), hl a (.inl i), ?_, hl a (.inr i),
        conj_eigenvalue_eq_adjoint_eigenvalue w hw _ _ (had i) _ _ _ (hb a) (hl a (.inl i)) (hl a (.inr i))⟩⟩⟩
  · rw [hsp]; exact Subtype.property _
  · have : g (.inr i) (C.dualBasis Cn b a) = la a (.inl i) • C.dualBasis Cn b a := by
      refine sub_eq_zero.1 (Cl _ fun v => LinearMap.congr_fun (g := 0) (b.ext fun c => ?_) v)
      simp only [map_sub, LinearMap.sub_apply, Cg, Sum.swap_inr, hla, map_smul, LinearMap.smul_apply, Cd,
        LinearMap.zero_apply]
      split_ifs with h
      · simp [h]
      · simp
    exact congrArg Subtype.val this
end PadicSections.G.FunctionFieldLanglands.B2
