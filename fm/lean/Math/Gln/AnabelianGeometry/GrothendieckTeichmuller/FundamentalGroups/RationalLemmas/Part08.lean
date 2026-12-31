import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Lift
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem gammaTwo_mul {g h : SL(2, ℤ)} (hg : G2 g) (hh : G2 h) : G2 (g * h) := by
  intro i j
  have e : (g * h).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ∑ k, (g.1 i k - (1 : Matrix (Fin 2) (Fin 2) ℤ) i k) * h.1 k j +
        (h.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Matrix.mul_apply, Matrix.one_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    ring
  rw [e]
  exact dvd_add (Finset.dvd_sum fun k _ => (hg i k).mul_right _) (hh i j)

theorem gammaTwo_inv {g : SL(2, ℤ)} (hg : G2 g) : G2 g⁻¹ := by
  intro i j
  have e : (g⁻¹).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j =
      -∑ k, (g.1 i k - (1 : Matrix (Fin 2) (Fin 2) ℤ) i k) * (g⁻¹).1 k j := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Matrix.mul_apply, Matrix.one_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    ring
  rw [e]
  exact (Finset.dvd_sum fun k _ => (hg i k).mul_right _).neg_right

theorem rm_rm_eq_rm_mul (v : V) (g h : SL(2, ℤ)) : rm (rm v g) h = rm v (g * h) := by
  ext k
  simp [rm, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem rm_one_matrix (v : V) : rm v 1 = v := by
  simp [rm]

theorem rm_smul_add_even_vector (c : ℝ) (v : V) (t : Fin 2 → ℤ) (h : SL(2, ℤ)) :
    rm (c • v + fun k => ((2 * t k : ℤ) : ℝ)) h = c • rm v h + fun k => ((2 * (t ᵥ* h.1) k : ℤ) : ℝ) := by
  ext k
  simp [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

theorem isDeckRelated_trans {K : Type} (x y z : X K) g s t g' s' t' (h : IsDeckRelated x y g s t) (h' : IsDeckRelated y z g' s' t') :
    IsDeckRelated x z (g * g') (s * s') fun i => (s' i : ℤ) • (t i ᵥ* g'.1) + t' i := by
  refine ⟨gammaTwo_mul h.1 h'.1, by rw [h.2.1, h'.2.1, mul_smul], fun i => ?_⟩
  rw [h'.2.2 i, h.2.2 i, rm_smul_add_even_vector, rm_rm_eq_rm_mul]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Units.val_mul]
  push_cast
  ring

theorem isDeckRelated_symm {K : Type} (x y : X K) g s t (h : IsDeckRelated x y g s t) :
    IsDeckRelated y x g⁻¹ s fun i => -((s i : ℤ) • (t i ᵥ* g⁻¹.1)) := by
  refine ⟨gammaTwo_inv h.1, by rw [h.2.1, inv_smul_smul], fun i => ?_⟩
  rw [h.2.2 i, rm_smul_add_even_vector, rm_rm_eq_rm_mul, mul_inv_cancel, rm_one_matrix]
  ext k
  have hs : ((s i : ℤ) : ℝ) * ((s i : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (s i) with e | e <;> simp [e]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  generalize (t i ᵥ* g⁻¹.1) k = m
  push_cast
  linear_combination (-(x.1.2 i k)) * hs

theorem profiniteFundamentalGroup_eq_closure_lifts (e : El) (K : Type) [Finite K] (x : X K) : (ProfiniteFundamentalGroup (e.Wm K x) : Set _) =
    closure {q | ∃ (y : X K) (p : Path x y), e.Wm K y = e.Wm K x ∧ q = e.w (cls p)} := by
  have h : (ProfiniteFundamentalGroup (e.Wm K x) : Set _) = P (e.Wm K x) (e.Wm K x) := Set.ext fun _ => mem_Pi
  rw [h]
  refine Set.Subset.antisymm (P.ind isClosed_closure fun l => subset_closure ?_)
    (closure_minimal ?_ (P.closed _ _))
  · obtain ⟨y, p, h1, h2⟩ := exists_lift_loop_valueMap e K x l
    exact ⟨y, p, h1, h2.symm⟩
  · rintro _ ⟨y, p, h1, rfl⟩
    have := P.map (e.Wm K) (cls_mem p)
    rwa [h1] at this

theorem forget_valueMap_subtuple (e : El) {K K' : Type} [Finite K] [Finite K'] (j : K' ↪ K) (x : X K) (x' : X K')
    (h : Sub j x x') : fg (sb j) (e.Wm K x) = e.Wm K' x' := by
  obtain ⟨a, ha, e1⟩ := e.cov.rep K x
  obtain ⟨b, hb, e2⟩ := e.cov.rep K' x'
  rw [e1, e2, fg_mk]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  change a.1 (sb j i) = b.1 i
  rw [ha, hb]
  simp only [h.1, h.2]
  cases i <;> rfl

end PadicSections.GrothendieckTeichmullerTheory.R
