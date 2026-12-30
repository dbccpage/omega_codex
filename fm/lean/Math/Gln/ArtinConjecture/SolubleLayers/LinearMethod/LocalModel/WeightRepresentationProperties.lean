import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HighestWeightCoefficient
namespace ArtinSoluble.L.Loc.Weight
variable {N : ℕ}

theorem exists_of_wt (hN : 0 < N) {w : Fin N → ℤ} (h : StrictAnti w) : ∃ 𝒱 : Weight N, 𝒱.wt = w := exists_wt hN w h
theorem exists_isBasic (W : Basic) (h : 0 < W.κ) : ∃ 𝒱 : Weight W.N, 𝒱.IsBasic W := by
  obtain ⟨𝒱, e⟩ := exists_of_wt (N := W.N) (Nat.succ_pos _) (w := fun i => W.wt i.rev) fun i j hij =>
    sub_lt_sub_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Fin.rev_lt_rev.2 hij)) (Nat.cast_pos.2 h)) _
  exact ⟨𝒱, congrFun e⟩
theorem isBasic_one : IsBasic .one one := by unfold IsBasic; decide
theorem IsBasic.low {W : Basic} {𝒱 : Weight W.N} (h : 𝒱.IsBasic W) : 𝒱.low = -W.top := by
  refine 𝒱.isLeast.unique ⟨⟨Fin.rev ⟨0, Nat.succ_pos _⟩, by rw [h, Fin.rev_rev]; simp [Basic.wt]⟩, Set.forall_mem_range.2 fun i => ?_⟩
  rw [h, Basic.wt, le_sub_iff_add_le, neg_add_cancel]; positivity
theorem IsBasic.fact {W : Basic} {𝒱 : Weight W.N} (h : 𝒱.IsBasic W) (k : ℤ) : 𝒱.fact k = W.fac k := 
  Fintype.prod_equiv Fin.revPerm _ _ fun i => by rw [h]; rfl
theorem IsBasic.doubledWeightSize_eq_size {W : Basic} {𝒱 : Weight W.N} (h : 𝒱.IsBasic W) (k : ℤ) : 𝒱.doubledWeightSize k = W.size k := by
  have h1 : ∀ i, 𝒱.wt i.rev = -𝒱.wt i := fun i => by
    have : ((i.rev : ℕ) : ℤ) = 2 * W.b - (i : ℕ) := by have := i.2; have : W.N = 2 * W.b + 1 := rfl; rw [Fin.val_rev]; omega
    rw [h, h, Fin.rev_rev, Basic.wt, Basic.wt, this, Basic.top]; push_cast; ring
  have h2 := Equiv.sum_comp Fin.revPerm 𝒱.wt
  simp only [Fin.revPerm_apply, h1, Finset.sum_neg_distrib] at h2
  simp [Weight.doubledWeightSize, Basic.size, ← Finset.mul_sum, Finset.sum_add_distrib]
  linarith

variable (𝒱 : Weight N) {R R' : Type} [CommRing R] [CommRing R']

theorem two_mul_deg (k : ℤ) : 2 * (∑ i, (𝒱.hw i : ℤ) + N * (k + 𝒱.shift)) = 𝒱.doubledWeightSize k + N ^ 2 := by
  have h1 : ∀ n : ℕ, 2 * ∑ i : Fin n, ((i : ℕ) : ℤ) = n * (n - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => simp [Fin.sum_univ_castSucc]; linarith
  have h2 := Finset.sum_congr (rfl (a := Finset.univ)) fun i _ => 𝒱.highestWeightEq i
  simp [Weight.doubledWeightSize, shift, ← Finset.mul_sum, Finset.sum_add_distrib] at h2 ⊢
  linarith [h1 N]
theorem ρ_smul (c : R) (g : Matrix (Fin N) (Fin N) R) : 𝒱.ρ (c • g) = c ^ (∑ i, 𝒱.hw i) • 𝒱.ρ g := by
  ext u v
  simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, Matrix.map_apply, evalMat, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_eq, smul_eq_mul, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← (𝒱.homog u v).degree_eq_sum_deg_support hm]; ring
theorem map_ρ (f : R →+* R') (g : Matrix (Fin N) (Fin N) R) : (𝒱.ρ g).map f = 𝒱.ρ (g.map f) := 
  Matrix.ext (Highest.apply_ρ 𝒱 f g)
theorem map_twist {S K : Type} [Fintype S] [DecidableEq S] [CommRing K] (f : R →+* R') (e : S → K →+* R) (χ : Kˣ →* Rˣ)
    (g : GL (Fin N) K) : (𝒱.twist e χ g).map f = 𝒱.twist (fun σ => f.comp (e σ)) ((Units.map f.toMonoidHom).comp χ) g := by
  ext u v
  simp only [Highest.twist_eq, Matrix.map_apply, Matrix.smul_apply, Units.smul_def, smul_eq_mul, map_mul f]
  congr 1
  · refine (Units.coe_map f.toMonoidHom _).symm.trans (congrArg _ ?_)
    simp only [map_mul, map_prod, map_zpow, Matrix.GeneralLinearGroup.map_det]; rfl
  · simp [tens, Highest.apply_ρ]
theorem span_rep (k : Type) [Field k] [CharZero k] : Submodule.span k (Set.range (𝒱.rep (R := k))) = ⊤ := by
  refine Highest.span_eq_top_of fun a h => Highest.indep_ρ 𝒱 a fun g => (Units.mul_right_eq_zero (g.det ^ 𝒱.shift)).1 ?_
  rw [← h _ ⟨g, rfl⟩]
  simp only [Finset.mul_sum, mul_left_comm _ (a _ _)]; rfl
theorem exists_covec : ∃ u : 𝒱.d → ℤ, u ⬝ᵥ 𝒱.vec ≠ 0 ∧ ∀ (R : Type) [CommRing R] (g : Matrix (Fin N) (Fin N) R),
    (fun i => (u i : R)) ⬝ᵥ (𝒱.ρ g).mulVec (fun i => (𝒱.vec i : R)) = (u ⬝ᵥ 𝒱.vec : ℤ) *
      ∏ i : Fin N, (g.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ (𝒱.hw i - if h : i.1 + 1 < N then 𝒱.hw ⟨_, h⟩ else 0) := by
  simpa only [Highest.top, Highest.minor_eq, Highest.diffs] using Highest.exists_covec 𝒱

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem continuous_loc [Algebra (PadicAlgCl p) R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul (PadicAlgCl p) R]
    (χ : Kˣ →ₜ* Rˣ) : Continuous (𝒱.loc χ) := by
  have he : ∀ σ : Emb p K, Continuous (embIn R σ) := fun σ =>
    (continuous_algebraMap (PadicAlgCl p) R).comp σ.toLinearMap.continuous_of_finiteDimensional
  have hρ : Continuous (𝒱.ρ (R := R)) := continuous_matrix fun u v => by
    simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply, evalMat, MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => continuous_id.matrix_elem _ _)
  have hr : Continuous (𝒱.rep (R := R)) :=
    (Units.continuous_val.comp (Matrix.GeneralLinearGroup.continuous_det.zpow _)).smul (hρ.comp Units.continuous_val)
  exact (Units.continuous_val.comp (χ.continuous.comp Matrix.GeneralLinearGroup.continuous_det)).smul <|
    continuous_matrix fun u v => continuous_finset_prod _ fun σ _ => (hr.comp (he σ).generalLinearGroup_map).matrix_elem _ _
theorem span_loc [Algebra (PadicAlgCl p) R] [TopologicalSpace R] (χ : Kˣ →ₜ* Rˣ) {U : Set (GL (Fin N) K)} (hU : IsOpen U)
    (h : U.Nonempty) : Submodule.span R (𝒱.loc χ '' U) = ⊤ := by
  have ho : IsOpen (Units.val '' U) := by
    have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
    let := Matrix.linftyOpNormedRing (n := Fin N) (α := K)
    have : @CompleteSpace (Matrix (Fin N) (Fin N) K) PseudoMetricSpace.toUniformSpace := inferInstanceAs (CompleteSpace (Fin N → Fin N → K))
    exact Units.isOpenMap_val (R := Matrix (Fin N) (Fin N) K) _ hU
  have key : ⊤ ≤ ((Submodule.span R (𝒱.loc χ '' U)).restrictScalars (PadicAlgCl p)).comap (Algebra.linearMap (PadicAlgCl p) R).mapMatrix := by
    rw [← Highest.span_tens 𝒱 (F := ℚ_[p]) ho (h.image _), Submodule.span_le]
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have : 𝒱.loc χ g ∈ Submodule.span R (𝒱.loc χ '' U) := Submodule.subset_span ⟨g, hg, rfl⟩
    rw [Highest.twist_eq, Submodule.smul_mem_iff'] at this
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem]
    convert this using 1
    ext u v
    simp [tens, Highest.apply_ρ, embIn]
  refine eq_top_iff.2 fun A _ => ?_
  rw [Matrix.matrix_eq_sum_single A]
  refine sum_mem fun u _ => sum_mem fun v _ => ?_
  convert Submodule.smul_mem (Submodule.span R (𝒱.loc χ '' U)) (A u v) (key (Submodule.mem_top (x := .single u v 1))) using 1
  ext; simp [Matrix.single_apply]

end ArtinSoluble.L.Loc.Weight
