import Gln.ForMathlib.Algebra.StarAlgebras.Matrices
import Gln.ForMathlib.Analysis.WeylIntegration.Cayley

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate

noncomputable section

namespace Science.WeylIntegration

variable {n : ℕ}

theorem continuous_diagU : Continuous (diagU (n := n)) := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal ?_) _
  fun_prop

theorem continuous_diagSU : Continuous (diagSU (n := n)) := by
  exact Continuous.subtype_mk
    (continuous_subtype_val.comp (continuous_diagU.comp continuous_subtype_val)) _

private theorem exists_unitary_perm (σ : Equiv.Perm (Fin n)) :
    ∃ P : unitaryGroup (Fin n) ℂ, ∀ d : Fin n → ℂ,
      (P : Mat n) * diagonal d * star (P : Mat n) = diagonal (d ∘ σ) := by
  have key : ∀ d : Fin n → ℂ, (1 : Mat n).submatrix σ id * diagonal d *
      star ((1 : Mat n).submatrix σ id) = diagonal (d ∘ σ) := by
    intro d
    ext i j
    simp [mul_apply, diagonal, one_apply, star_apply, apply_ite star]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  refine ⟨⟨(1 : Mat n).submatrix σ id, ?_⟩, key⟩
  rw [mem_unitaryGroup_iff]
  have := key fun _ => 1
  rw [diagonal_one, mul_one] at this
  rw [this]
  exact diagonal_one

theorem exists_hermConj_perm (σ : Equiv.Perm (Fin n)) :
    ∃ P : unitaryGroup (Fin n) ℂ, ∀ x : Fin n → ℝ, hermConj P (hermDiag x) = hermDiag (x ∘ σ) := by
  obtain ⟨P, hP⟩ := exists_unitary_perm σ
  exact ⟨P, fun x => Subtype.ext (hP fun i => (x i : ℂ))⟩

theorem exists_conj_diagU_perm (σ : Equiv.Perm (Fin n)) :
    ∃ P : unitaryGroup (Fin n) ℂ, ∀ z : Fin n → Circle, P * diagU z * P⁻¹ = diagU (z ∘ σ) := by
  obtain ⟨P, hP⟩ := exists_unitary_perm σ
  exact ⟨P, fun z => Subtype.ext (hP fun i => (z i : ℂ))⟩

theorem antitone_hermEigenvalues (H : Herm n) : Antitone (hermEigenvalues H) := by
  intro i j hij
  exact (Herm.isHermitian H).eigenvalues₀_antitone hij

theorem exists_perm_eigenvalues (H : Herm n) :
    ∃ σ : Equiv.Perm (Fin n), (Herm.isHermitian H).eigenvalues = hermEigenvalues H ∘ σ := by
  refine ⟨((Fintype.equivOfCardEq (Fintype.card_fin _)).symm).trans
    (finCongr (Fintype.card_fin n)), ?_⟩
  funext i
  rfl

private theorem charpoly_herm (H : Herm n) : (H : Mat n).charpoly =
    ∏ i, (Polynomial.X - Polynomial.C (hermEigenvalues H i : ℂ)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues H
  rw [(Herm.isHermitian H).charpoly_eq, hσ]
  exact Equiv.prod_comp σ fun i => (Polynomial.X - Polynomial.C (hermEigenvalues H i : ℂ))

private theorem charpoly_unitary_conj (U : unitaryGroup (Fin n) ℂ) (A : Mat n) :
    ((U : Mat n) * A * star (U : Mat n)).charpoly = A.charpoly := by
  have h1 : star (U : Mat n) * U = 1 := U.2.1
  rw [charpoly_mul_comm, ← mul_assoc, h1, one_mul]

private theorem exists_perm_hermEigenvalues_of_charpoly {H : Herm n} {x : Fin n → ℝ}
    (h : (H : Mat n).charpoly = ∏ i, (Polynomial.X - Polynomial.C (x i : ℂ))) :
    ∃ σ : Equiv.Perm (Fin n), hermEigenvalues H = x ∘ σ := by
  obtain ⟨σ, hσ⟩ := StarAlgebras.exists_equiv_of_prod_eq ((charpoly_herm H).symm.trans h)
  exact ⟨σ, funext fun i => Complex.ofReal_injective (hσ i).symm⟩

private theorem hermEigenvalues_eq_of_charpoly {H : Herm n} {x : Fin n → ℝ} (hx : Antitone x)
    (h : (H : Mat n).charpoly = ∏ i, (Polynomial.X - Polynomial.C (x i : ℂ))) :
    hermEigenvalues H = x := by
  obtain ⟨σ, hσ⟩ := exists_perm_hermEigenvalues_of_charpoly h
  rw [hσ]
  exact Tuple.unique_antitone (f := x) (σ := σ) (τ := 1) (hσ ▸ antitone_hermEigenvalues H) hx

theorem exists_hermConj_hermDiag (H : Herm n) :
    ∃ U : unitaryGroup (Fin n) ℂ, H = hermConj U (hermDiag (hermEigenvalues H)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues H
  obtain ⟨P, hP⟩ := exists_hermConj_perm σ
  refine ⟨(Herm.isHermitian H).eigenvectorUnitary * P, ?_⟩
  rw [hermConj_mul, hP, ← hσ]
  exact Subtype.ext (Herm.isHermitian H).spectral_theorem

theorem hermEigenvalues_hermConj (U : unitaryGroup (Fin n) ℂ) (H : Herm n) :
    hermEigenvalues (hermConj U H) = hermEigenvalues H := by
  apply hermEigenvalues_eq_of_charpoly (antitone_hermEigenvalues H)
  rw [← charpoly_herm]
  exact charpoly_unitary_conj U H

theorem hermEigenvalues_hermDiag_of_antitone {x : Fin n → ℝ} (hx : Antitone x) :
    hermEigenvalues (hermDiag x) = x := by
  exact hermEigenvalues_eq_of_charpoly hx (charpoly_diagonal _)

theorem exists_perm_hermEigenvalues_hermDiag (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), hermEigenvalues (hermDiag x) = x ∘ σ := by
  exact exists_perm_hermEigenvalues_of_charpoly (charpoly_diagonal _)

theorem hermConj_hermDiag_of_injective {x : Fin n → ℝ} (hx : Function.Injective x)
    {U : unitaryGroup (Fin n) ℂ} (h : hermConj U (hermDiag x) = hermDiag x) (y : Fin n → ℝ) :
    hermConj U (hermDiag y) = hermDiag y := by
  have h1 : star (U : Mat n) * U = 1 := U.2.1
  have h2 : (U : Mat n) * star (U : Mat n) = 1 := U.2.2
  have h3 : (U : Mat n) * diagonal (fun i => (x i : ℂ)) * star (U : Mat n) =
      diagonal fun i => (x i : ℂ) := congrArg Subtype.val h
  have h4 : (U : Mat n) * diagonal (fun i => (x i : ℂ)) = diagonal (fun i => (x i : ℂ)) * U := by
    conv_rhs => rw [← h3]
    rw [mul_assoc, h1, mul_one]
  have h5 : (U : Mat n) * diagonal (fun i => (y i : ℂ)) = diagonal (fun i => (y i : ℂ)) * U := by
    ext i j
    have := congrFun (congrFun h4 i) j
    rw [mul_diagonal, diagonal_mul] at this ⊢
    by_cases hij : i = j
    · rw [hij, mul_comm]
    · have hne : (x j : ℂ) - x i ≠ 0 :=
        sub_ne_zero.2 fun e => hij (hx (Complex.ofReal_injective e)).symm
      have : (U : Mat n) i j = 0 := by
        apply (mul_eq_zero.1 (_ : (U : Mat n) i j * ((x j : ℂ) - x i) = 0)).resolve_right hne
        linear_combination this
      simp [this]
  apply Subtype.ext
  change (U : Mat n) * diagonal (fun i => (y i : ℂ)) * star (U : Mat n) = diagonal _
  rw [h5, mul_assoc, h2, mul_one]

theorem continuous_hermEigenvalues {n : ℕ} : Continuous (hermEigenvalues (n := n)) := by
  rw [continuous_iff_isClosed]
  intro K hK
  let d : Herm n → Fin n → ℝ := fun M i => ((M : Mat n) i i).re
  have hd : Continuous d := by
    refine continuous_pi fun i => Complex.continuous_re.comp ?_
    exact continuous_subtype_val.matrix_elem i i
  have hdd : ∀ x, d (hermDiag x) = x := fun x => by
    funext i; simp [d, hermDiag]
  have hc : Continuous fun p : unitaryGroup (Fin n) ℂ × Herm n => hermConj p.1 p.2 :=
    continuous_hermConj
  have hS : IsClosed {p : unitaryGroup (Fin n) ℂ × Herm n |
      hermConj p.1 p.2 = hermDiag (d (hermConj p.1 p.2)) ∧
        d (hermConj p.1 p.2) ∈ K ∩ {x | Antitone x}} :=
    (isClosed_eq hc (continuous_hermDiag.comp (hd.comp hc))).inter
      ((hK.inter isClosed_antitone).preimage (hd.comp hc))
  convert isClosedMap_snd_of_compactSpace _ hS using 1
  ext H
  constructor
  · intro hH
    obtain ⟨U, hU⟩ := exists_hermConj_hermDiag H
    have : hermConj U⁻¹ H = hermDiag (hermEigenvalues H) := by
      conv_lhs => rw [hU]
      rw [← hermConj_mul, inv_mul_cancel, hermConj_one]
    refine ⟨(U⁻¹, H), ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, this, hdd, true_and]
    exact ⟨hH, antitone_hermEigenvalues H⟩
  · rintro ⟨⟨U, H⟩, ⟨h1, h2, h3⟩, rfl⟩
    have := hermEigenvalues_hermConj U H
    rw [h1, hermEigenvalues_hermDiag_of_antitone h3] at this
    change hermEigenvalues H ∈ K
    rwa [← this]

theorem charpoly_conj_diagU (g : unitaryGroup (Fin n) ℂ) (z : Fin n → Circle) :
    ((g * diagU z * g⁻¹ : unitaryGroup (Fin n) ℂ) : Mat n).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (z i : ℂ)) := by
  exact (charpoly_unitary_conj g _).trans (charpoly_diagonal _)

private theorem diagU_const_comm (c : Circle) (g : unitaryGroup (Fin n) ℂ) :
    diagU (fun _ => c) * g = g * diagU fun _ => c := by
  apply Subtype.ext
  ext i j
  change (diagonal (fun _ => (c : ℂ)) * (g : Mat n) : Mat n) i j =
    ((g : Mat n) * diagonal (fun _ => (c : ℂ)) : Mat n) i j
  rw [mul_diagonal, diagonal_mul, mul_comm]

private theorem exists_circle_det_ne_zero (A : Mat n) :
    ∃ c : Circle, (1 + diagonal (fun _ => (c : ℂ)) * A).det ≠ 0 := by
  classical
  have hinf : (Set.range (fun w : Circle => (w : ℂ))).Infinite := by
    have h1 : ((fun x : ℝ => (Circle.exp x : ℂ)) '' Set.Ioc 0 1).Infinite := by
      refine (Set.Ioc_infinite (zero_lt_one' ℝ)).image ?_
      intro x hx y hy h
      exact Circle.exp_injOn_Ioc (a := 0) (b := 1) (by linarith [Real.pi_gt_three]) hx hy
        (Subtype.ext h)
    refine h1.mono ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hinf.exists_notMem_finset A.charpoly.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot,
    eval_charpoly] at hw
  refine ⟨-w⁻¹, fun h => hw ?_⟩
  have : scalar (Fin n) (w : ℂ) - A =
      diagonal (fun _ => (w : ℂ)) * (1 + diagonal (fun _ => ((-w⁻¹ : Circle) : ℂ)) * A) := by
    rw [mul_add, mul_one, ← mul_assoc, diagonal_mul_diagonal]
    ext i j
    simp [sub_eq_add_neg, diagonal_mul]
  change (scalar (Fin n) (w : ℂ) - A).det = 0
  rw [this, det_mul, h, mul_zero]

theorem exists_conj_diagU (U : unitaryGroup (Fin n) ℂ) :
    ∃ (g : unitaryGroup (Fin n) ℂ) (z : Fin n → Circle), U = g * diagU z * g⁻¹ := by
  obtain ⟨c, hc⟩ := exists_circle_det_ne_zero (U : Mat n)
  obtain ⟨H, hH⟩ := (mem_range_cayley (diagU (fun _ => c) * U)).2 hc
  obtain ⟨g, hg⟩ := exists_hermConj_hermDiag H
  rw [hg, cayley_hermConj, cayley_hermDiag] at hH
  refine ⟨g, (fun _ => c⁻¹) * fun i => Circle.exp (2 * Real.arctan (hermEigenvalues H i)), ?_⟩
  rw [diagU_mul, ← mul_assoc, ← diagU_const_comm, mul_assoc, mul_assoc, ← mul_assoc g, hH,
    ← mul_assoc, ← diagU_mul]
  have : diagU ((fun _ => c⁻¹) * fun _ => c : Fin n → Circle) = 1 := by
    apply Subtype.ext
    change diagonal _ = (1 : Mat n)
    simp
  rw [this, one_mul]

theorem eigenangles_conj (g U : unitaryGroup (Fin n) ℂ) :
    eigenangles (g * U * g⁻¹) = eigenangles U := by
  funext i
  unfold eigenangles
  rw [show ((g * U * g⁻¹ : unitaryGroup (Fin n) ℂ) : Mat n).charpoly = (U : Mat n).charpoly from
    charpoly_unitary_conj g U]

theorem eigenangles_diagU_of_monotone {θ : Fin n → ℝ} (hθ : Monotone θ)
    (hθ' : ∀ i, θ i ∈ Set.Ioc (-π) π) :
    eigenangles (diagU fun i => Circle.exp (θ i)) = θ := by
  funext i
  unfold eigenangles
  rw [show (diagU fun i => Circle.exp (θ i)).1.charpoly = _ from charpoly_diagonal _,
    StarAlgebras.roots_prod_X_sub_C', Multiset.map_map]
  have h1 : (Complex.arg ∘ fun i => (Circle.exp (θ i) : ℂ)) = θ :=
    funext fun i => Circle.arg_exp (hθ' i).1 (hθ' i).2
  rw [h1, Fin.univ_val_map, Multiset.coe_sort, List.mergeSort_of_pairwise]
  · simp
  · simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
    exact hθ.sortedLE_ofFn

private theorem eigenangles_diagU (z : Fin n → Circle) :
    eigenangles (diagU z) =
      (fun i => Complex.arg (z i)) ∘ Tuple.sort fun i => Complex.arg (z i) := by
  obtain ⟨P, hP⟩ := exists_conj_diagU_perm (Tuple.sort fun i => Complex.arg (z i))
  rw [← eigenangles_conj P, hP,
    ← eigenangles_diagU_of_monotone (Tuple.monotone_sort fun i => Complex.arg (z i))
      fun i => Complex.arg_mem_Ioc _]
  congr 2
  funext i
  exact (Circle.exp_arg _).symm

theorem exists_perm_eigenangles_diagU (z : Fin n → Circle) :
    ∃ σ : Equiv.Perm (Fin n), (fun i => Circle.exp (eigenangles (diagU z) i)) = z ∘ σ := by
  refine ⟨Tuple.sort fun i => Complex.arg (z i), ?_⟩
  rw [eigenangles_diagU]
  funext i
  exact Circle.exp_arg _

theorem eigenangles_spec {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    Monotone (eigenangles U) ∧ (∀ i, eigenangles U i ∈ Set.Ioc (-π) π) ∧
    (U : Matrix (Fin n) (Fin n) ℂ).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (eigenangles U i * Complex.I))) ∧
    ∃ g : unitaryGroup (Fin n) ℂ, U = g * diagU (fun i => Circle.exp (eigenangles U i)) * g⁻¹ := by
  obtain ⟨g, z, hU⟩ := exists_conj_diagU U
  have h1 : eigenangles U = eigenangles (diagU z) := by rw [hU, eigenangles_conj]
  obtain ⟨σ, hσ⟩ := exists_perm_eigenangles_diagU z
  obtain ⟨P, hP⟩ := exists_conj_diagU_perm σ
  have h2 : U = g * P⁻¹ * diagU (fun i => Circle.exp (eigenangles U i)) * (g * P⁻¹)⁻¹ := by
    rw [h1, hσ, ← hP, hU]
    group
  refine ⟨?_, ?_, ?_, g * P⁻¹, h2⟩
  · rw [h1, eigenangles_diagU]; exact Tuple.monotone_sort _
  · intro i; rw [h1, eigenangles_diagU]; exact Complex.arg_mem_Ioc _
  · conv_lhs => rw [h2]
    rw [charpoly_conj_diagU]
    simp only [Circle.coe_exp]

theorem measurable_eigenangles {n : ℕ} : Measurable (eigenangles (n := n)) := by
  refine measurable_of_isClosed fun K hK => ?_
  let cj : unitaryGroup (Fin n) ℂ × (Fin n → ℝ) → unitaryGroup (Fin n) ℂ :=
    fun p => p.1 * diagU (fun i => Circle.exp (p.2 i)) * p.1⁻¹
  have hcj : Continuous cj := by
    refine (continuous_fst.mul (continuous_diagU.comp ?_)).mul continuous_fst.inv
    fun_prop
  have : eigenangles ⁻¹' K = ⋃ m : ℕ, cj '' (Set.univ ×ˢ
      ((Set.univ.pi fun _ => Set.Icc (-π + 1 / ((m : ℝ) + 1)) π) ∩ (K ∩ {θ | Monotone θ}))) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hU
      obtain ⟨h1, h2, -, g, hg⟩ := eigenangles_spec U
      have ht : Filter.Tendsto (fun m : ℕ => -π + 1 / ((m : ℝ) + 1)) Filter.atTop (nhds (-π)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (-π)
      have hev : ∀ᶠ m : ℕ in Filter.atTop, ∀ i, -π + 1 / ((m : ℝ) + 1) < eigenangles U i :=
        Filter.eventually_all.2 fun i => ht.eventually_lt_const (h2 i).1
      obtain ⟨m, hm⟩ := hev.exists
      exact ⟨m, (g, eigenangles U), ⟨trivial, fun i _ => ⟨(hm i).le, (h2 i).2⟩, hU, h1⟩, hg.symm⟩
    · rintro ⟨m, ⟨g, θ⟩, ⟨-, h1, h2, h3⟩, rfl⟩
      rw [eigenangles_conj, eigenangles_diagU_of_monotone h3]
      · exact h2
      · intro i
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨by linarith [(h1 i trivial).1], (h1 i trivial).2⟩
  rw [this]
  refine MeasurableSet.iUnion fun m => (IsCompact.image ?_ hcj).measurableSet
  exact isCompact_univ.prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).inter_right (hK.inter isClosed_monotone))

end Science.WeylIntegration
