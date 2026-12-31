import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem intDegree_pow_eq_mul {K : Type} [Field K] {f : RatFunc K} (h : f ≠ 0) (n : ℕ) : (f ^ n).intDegree = n * f.intDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ h) h, ih]; push_cast; ring
theorem dvd_finrank_of_pow_eq {K F : Type} [Field K] [Field F] [Algebra K F] {x y : F} (t : Transcendental K x) {m : ℕ} (m0 : m ≠ 0) (e : y ^ m = x) : m ∣ Module.finrank K⟮x⟯ F := by
  let φ := (RatFunc.algEquivOfTranscendental x t).symm
  have h : φ (Algebra.norm K⟮x⟯ y) ^ m = RatFunc.X ^ Module.finrank K⟮x⟯ F := by
    rw [← map_pow, ← map_pow, e, ← RatFunc.algEquivOfTranscendental_symm_gen x t, ← map_pow, ← Algebra.norm_algebraMap]; rfl
  have n : φ (Algebra.norm K⟮x⟯ y) ≠ 0 := fun z => pow_ne_zero _ RatFunc.X_ne_zero (by rw [← h, z, zero_pow m0])
  have := congrArg RatFunc.intDegree h
  rw [intDegree_pow_eq_mul n, intDegree_pow_eq_mul RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one] at this
  exact Int.natCast_dvd_natCast.1 ⟨_, this.symm⟩
theorem rootOrder_holds : ConstantOfAllPPowerRoots := by
  intro p k F _ _ _ p1 fg x h
  by_contra t
  obtain ⟨B, xB, hB⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {x}) (algebraicIndependent_unique_type_iff.2 t)
  let i : B := ⟨x, xB rfl⟩
  let K := adjoin k (Subtype.val '' ({i}ᶜ : Set B))
  have t' : Transcendental K x := transcendental_adjoin_iff.2 (hB.1.transcendental_adjoin (i := i) (by simp))
  have le : adjoin k (Set.range ((↑) : B → F)) ≤ (K⟮x⟯).restrictScalars k := adjoin_le_iff.2 (by
    rintro _ ⟨j, rfl⟩
    by_cases e : j = i
    · subst e; exact mem_adjoin_simple_self K x
    · exact (K⟮x⟯).algebraMap_mem ⟨j, subset_adjoin _ _ ⟨j, e, rfl⟩⟩)
  have : Algebra.IsAlgebraic K⟮x⟯ F := ⟨fun y => (hB.isAlgebraic_field.isAlgebraic y).tower_top_of_subalgebra_le (B := ((K⟮x⟯).restrictScalars k).toSubalgebra) le⟩
  have := fg_top_iff.1 fg
  have : Algebra.EssFiniteType K F := .of_comp k _ _
  have : Algebra.EssFiniteType K⟮x⟯ F := .of_comp K _ _
  have : Module.Finite K⟮x⟯ F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨y, e⟩ := h (Module.finrank K⟮x⟯ F)
  exact (Nat.le_of_dvd Module.finrank_pos (dvd_finrank_of_pow_eq t' (pow_ne_zero _ (by omega)) e)).not_gt (Nat.lt_pow_self p1)
end ProPGrothendieck.HyperbolicCurves
