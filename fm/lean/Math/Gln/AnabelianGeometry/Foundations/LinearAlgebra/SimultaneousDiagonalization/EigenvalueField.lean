import Mathlib
noncomputable section
open Classical Polynomial Module Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {X : Type} [Fintype X]

def WeightedBilinForm (K : Type) [Field K] [CharZero K] (w : X → ℚ) : LinearMap.BilinForm K (X → K) :=
  LinearMap.mk₂ K (fun u v => ∑ x, (w x : K) * u x * v x)
    (fun _ _ _ => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr; ext; ring)
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr; ext; ring)

variable {K : Type} [Field K] [CharZero K] (w : X → ℚ)

theorem weightedBilinForm_apply (u v : X → K) : WeightedBilinForm K w u v = ∑ x, (w x : K) * u x * v x := rfl

theorem weightedBilinForm_comm (u v : X → K) : WeightedBilinForm K w u v = WeightedBilinForm K w v u := by
  simp only [weightedBilinForm_apply]; congr; ext; ring

theorem weightedBilinForm_mulVec_adjoint (M M' : Matrix X X ℤ) (h : ∀ x y, w x * M x y = w y * M' y x) (u v : X → K) :
    WeightedBilinForm K w ((M.map (↑)).mulVec u) v = WeightedBilinForm K w u ((M'.map (↑)).mulVec v) := by
  simp only [weightedBilinForm_apply, mulVec, dotProduct, map_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have : (w x : K) * M x y = w y * M' y x := by exact_mod_cast congrArg (Rat.cast : ℚ → K) (h x y)
  linear_combination u y * v x * this

theorem eq_zero_of_weightedBilinForm_self_eq_zero (hw : ∀ x, 0 < w x) (u : X → ℚ) (h : WeightedBilinForm ℚ w u u = 0) : u = 0 := by
  rw [weightedBilinForm_apply, Finset.sum_eq_zero_iff_of_nonneg] at h
  · ext x
    simpa [(hw x).ne'] using h x (Finset.mem_univ _)
  · intro x _
    rw [mul_assoc]; exact mul_nonneg (hw x).le (mul_self_nonneg _)

theorem eq_zero_of_mem_span_of_weightedBilinForm (hw : ∀ x, 0 < w x) (U : Submodule ℚ (X → ℚ)) (v : X → K)
    (hv : v ∈ Submodule.span K ((fun (u : X → ℚ) x => (u x : K)) '' (U : Set (X → ℚ))))
    (h : ∀ u ∈ U, WeightedBilinForm K w v (fun x => (u x : K)) = 0) : v = 0 := by
  have h1 : ∀ φ : Dual ℚ K, (fun x => φ (v x)) ∈ U := by
    clear h
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      intro φ
      convert U.smul_mem (φ 1) hu using 1
      ext x
      have := φ.map_smul (u x) 1
      simp only [Rat.smul_one_eq_cast] at this
      simp [this, mul_comm]
    | zero => intro φ; simp only [Pi.zero_apply, map_zero]; exact U.zero_mem
    | add a b _ _ ha hb => intro φ; simp only [Pi.add_apply, map_add]; exact U.add_mem (ha φ) (hb φ)
    | smul c a _ ha => intro φ; exact ha (φ ∘ₗ LinearMap.mulLeft ℚ c)
  ext x
  refine (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_
  refine congrFun (eq_zero_of_weightedBilinForm_self_eq_zero w hw (fun x => φ (v x)) ?_) x
  have := congrArg φ (h _ (h1 φ))
  rw [weightedBilinForm_apply, map_sum, map_zero] at this
  rw [weightedBilinForm_apply, ← this]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (w y : K) * v y * (φ (v y) : K) = (w y * φ (v y)) • v y := by
    rw [Rat.smul_def]; push_cast; ring
  rw [e, map_smul]; simp

theorem isIntegral_eigenvalue_of_int_matrix (M : Matrix X X ℤ) (v : X → K) (μ : K) (hv : v ≠ 0)
    (h : (M.map (↑)).mulVec v = μ • v) : IsIntegral ℤ μ := by
  have h1 : End.HasEigenvalue (toLin' (M.map (Int.castRingHom K))) μ :=
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 h, hv⟩
  rw [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', charpoly_map, IsRoot, eval_map] at h1
  exact ⟨M.charpoly, charpoly_monic M, h1⟩

theorem int_matrix_mulVec_map_ringHom {L : Type} [Field L] (e : K →+* L) (M : Matrix X X ℤ) (v : X → K) :
    (M.map (↑)).mulVec (fun x => e (v x)) = fun x => e ((M.map (↑)).mulVec v x) := by
  ext x; simp [mulVec, dotProduct]

theorem conj_eigenvalue_eq_adjoint_eigenvalue (hw : ∀ x, 0 < w x) (M M' : Matrix X X ℤ) (h : ∀ x y, w x * M x y = w y * M' y x)
    (v : X → K) (μ μ' : K) (hv : v ≠ 0) (h1 : (M.map (↑)).mulVec v = μ • v)
    (h2 : (M'.map (↑)).mulVec v = μ' • v) (e : K →+* ℂ) : (starRingEnd ℂ) (e μ) = e μ' := by
  have a := weightedBilinForm_mulVec_adjoint w M M' h (fun x => ((starRingEnd ℂ).comp e) (v x)) (fun x => e (v x))
  rw [int_matrix_mulVec_map_ringHom, int_matrix_mulVec_map_ringHom, h1, h2] at a
  have p : 0 < ∑ x, (w x : ℝ) * Complex.normSq (e (v x)) := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hv
    refine Finset.sum_pos' (fun x _ => mul_nonneg (by exact_mod_cast (hw x).le) (Complex.normSq_nonneg _))
      ⟨x, Finset.mem_univ _, mul_pos (by exact_mod_cast hw x) (Complex.normSq_pos.2 (by simpa using hx))⟩
  have q : ((∑ x, (w x : ℝ) * Complex.normSq (e (v x)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  refine mul_right_cancel₀ q ?_
  push_cast
  simp only [weightedBilinForm_apply, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.comp_apply] at a
  simp only [Complex.normSq_eq_conj_mul_self, Finset.mul_sum]
  convert a using 2 <;> ring

theorem exists_finiteDimensional_field_eigenvalues_mem {I : Type} {n : ℕ} (T : I → Matrix X X ℤ) (v : Fin n → X → K) (la : Fin n → I → K)
    (hv : ∀ a, v a ≠ 0) (h : ∀ a i, ((T i).map (↑)).mulVec (v a) = la a i • v a) :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ ∀ a i, la a i ∈ E := by
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) (Set.range T)).1
    (IsNoetherian.noetherian _)
  have : ∀ m : s, ∃ i, T i = m := fun m => hs m.2
  choose c hc using this
  refine ⟨IntermediateField.adjoin ℚ (Set.range fun p : Fin n × s => la p.1 (c p.2)),
    IntermediateField.finiteDimensional_adjoin ?_, fun a i => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (isIntegral_eigenvalue_of_int_matrix _ _ _ (hv _) (h _ _)).tower_top
  set E := IntermediateField.adjoin ℚ (Set.range fun p : Fin n × s => la p.1 (c p.2))
  have key : ∀ M ∈ Submodule.span ℤ (s : Set (Matrix X X ℤ)),
      ∃ μ ∈ E, (M.map (↑)).mulVec (v a) = μ • v a := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem m hm =>
      refine ⟨_, IntermediateField.subset_adjoin _ _ ⟨(a, ⟨m, hm⟩), rfl⟩, ?_⟩
      rw [← h, hc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, e⟩ := hx
      obtain ⟨q, hq, e'⟩ := hy
      refine ⟨p + q, add_mem hp hq, ?_⟩
      rw [add_smul, ← e, ← e', ← add_mulVec]
      congr 1; ext; simp
    | smul z x _ hx =>
      obtain ⟨p, hp, e⟩ := hx
      refine ⟨z * p, mul_mem (intCast_mem _ _) hp, ?_⟩
      rw [mul_smul, ← e, ← smul_mulVec]
      congr 1; ext; simp [-zsmul_eq_mul]
  obtain ⟨μ, hμ, e⟩ := key (T i) (he ▸ Submodule.subset_span ⟨i, rfl⟩)
  rw [h] at e
  rwa [smul_left_injective K (hv a) e]
end PadicSections.G.FunctionFieldLanglands.B2
