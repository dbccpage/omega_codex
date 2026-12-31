import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.StableSubspace
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.Powers
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Roots
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.LevelCardinality
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TopologicallyUnipotent
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
theorem mv {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {x : K} (hx : ¬ IsAlgebraic ℚ x) (c : ℕ) :
    ∃ σ : K →+* K, σ x = (c + 1) * x ∧ ∀ y, IsAlgebraic ℚ y → σ y = y := by
  let k := algebraicClosure ℚ K
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ K
  have h1 : Transcendental k x := fun h => hx (h.restrictScalars ℚ)
  have h2 : AlgebraicIndepOn k id ({x} : Set K) := algebraicIndependent_unique_type_iff.2 h1
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset h2
  have h3 := hb.1.polynomial_aeval_of_transcendental (f := fun _ => C ((c : k) + 1) * X) fun _ =>
    Polynomial.transcendental _ (by rw [natDegree_C_mul_X _ (Nat.cast_add_one_ne_zero c)]; simp)
      (by rw [leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero (Nat.cast_add_one_ne_zero c))
  let φ : IntermediateField.adjoin k (Set.range (Subtype.val : t → K)) →ₐ[k] K :=
    (IntermediateField.val _).comp (h3.aevalEquivField.toAlgHom.comp hb.1.aevalEquivField.symm.toAlgHom)
  have := hb.isAlgebraic_field
  obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E := K) φ
  refine ⟨σ, ?_, fun y hy => σ.commutes ⟨y, mem_algebraicClosure_iff.2 hy⟩⟩
  have h4 := DFunLike.congr_fun hσ (hb.1.aevalEquivField (algebraMap _ _ (MvPolynomial.X (R := k) (⟨x, ht rfl⟩ : t))))
  simpa [φ, AlgHom.domRestrict] using h4
theorem alg_abs {l : ℕ} [Fact l.Prime] {x : PadicAlgCl l} (h : ∀ io : PadicAlgCl l →+* ℂ, ‖io x‖ = 1) : IsAlgebraic ℚ x := by
  by_contra hx
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  obtain ⟨σ, h1, -⟩ := mv hx 1
  have := h (io.comp σ)
  rw [RingHom.comp_apply, h1, map_mul, norm_mul, h] at this
  norm_num [map_ofNat] at this
theorem alg_pow {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (B : Multiset K) (h0 : 0 ∉ B) (h : ∀ n, 1 ≤ n → IsAlgebraic ℚ (B.map (· ^ n)).sum) :
    ∀ x ∈ B, IsAlgebraic ℚ x := fun x hx => by
  by_contra hn
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  refine Set.infinite_of_injective_forall_mem (f := fun c : ℕ => ((c : K) + 1) * x) (s := (B.toFinset : Set K))
    (fun a b hab => by simpa [hx0] using hab) (fun c => ?_) (Finset.finite_toSet _)
  obtain ⟨σ, h1, h2⟩ := mv hn c
  have := (localSystem_roots_holds K (B.map σ) B (by simpa using h0) h0).2 1 fun n hn => by
    rw [← h2 _ (h n hn), map_multiset_sum]; simp
  rw [Finset.mem_coe, Multiset.mem_toFinset, ← this, ← h1]
  exact Multiset.mem_map_of_mem _ hx
variable {K : Type} [Field K] [IsAlgClosed K] {d : ℕ}
theorem roots_pow (M : Matrix (Fin d) (Fin d) K) (k : ℕ) : (M ^ k).charpoly.roots = M.charpoly.roots.map (· ^ k) := by
  rw [CharpolyPowSplitting.pow_of_split M _ ((IsAlgClosed.splits _).eq_prod_roots_of_monic M.charpoly_monic) k, ← roots_multiset_prod_X_sub_C (M.charpoly.roots.map (· ^ k)),
    Multiset.map_map]
  rfl
theorem tr_pow (M : Matrix (Fin d) (Fin d) K) (k : ℕ) : (M ^ k).trace = (M.charpoly.roots.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, roots_pow]
theorem nz (M : GL (Fin d) K) : 0 ∉ M.val.charpoly.roots := fun h =>
  M.det_ne_zero (by rw [Matrix.det_eq_prod_roots_charpoly]; exact Multiset.prod_eq_zero h)
theorem roots_of [CharZero K] (M : GL (Fin d) K) (B : Multiset K) (h0 : 0 ∉ B) (h : ∀ n, 1 ≤ n → (M ^ n).val.trace = (B.map (· ^ n)).sum) : M.val.charpoly.roots = B :=
  (localSystem_roots_holds K _ _ (nz M) h0).2 1 fun n hn => by rw [← h n hn, ← tr_pow, Units.val_pow_eq_pow_val]
theorem roots_inv {l : ℕ} [Fact l.Prime] (M : GL (Fin d) (PadicAlgCl l)) : M⁻¹.val.charpoly.roots = M.val.charpoly.roots.map (·⁻¹) := by
  rw [Matrix.coe_units_inv]; exact TopologicallyUnipotent.roots_inv _ M.isUnit
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
