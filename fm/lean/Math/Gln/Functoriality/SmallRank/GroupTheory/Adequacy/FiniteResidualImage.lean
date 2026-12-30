import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ReductionFiniteImage
variable {n l : ℕ} [Fact l.Prime]

def imageSubgroupOfIsHom (r : Rep n (kl l)) (S : Subgroup G) (hf : IsHom S r) : Subgroup (GL (Fin n) (kl l)) where
  carrier := r '' S
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, S.mul_mem ha hb, hf a ha b hb⟩
  one_mem' := ⟨1, S.one_mem, hf.one⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, S.inv_mem ha, hf.inv ha⟩

theorem fin_image {K : Fld} {R : Rep n (Ol l)} (hK : FiniteDimensional ℚ K) (h : IsRep (Gal K) R)
    {S : Subgroup G} (hS : S ≤ Gal K) : (red R '' S).Finite := by
  classical
  obtain ⟨N, fd, hN⟩ := exists_ker' hK h
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  have hf : IsHom S (red R) := h.1.red.mono hS
  refine (Set.finite_range fun q : G ⧸ Gal N =>
    if h : ∃ g ∈ S, (g : G ⧸ Gal N) = q then red R h.choose else 1).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have e : ∃ g' ∈ S, (g' : G ⧸ Gal N) = (g : G ⧸ Gal N) := ⟨g, hg, rfl⟩
  refine ⟨(g : G ⧸ Gal N), (dif_pos e).trans ?_⟩
  have h1 := S.mul_mem (S.inv_mem e.choose_spec.1) hg
  have h2 := hf _ e.choose_spec.1 _ h1
  rw [((hN _).1 (QuotientGroup.eq.1 e.choose_spec.2)).2, mul_one, mul_inv_cancel_left] at h2
  exact h2.symm
end ReductionFiniteImage

theorem big_of_irreducible_of_finiteIrreducibleAdequate (h : GuralnickHerzigTaylorThorneAdequacy) : BigImageOfIrreducible := by
  intro n hn
  obtain ⟨C', hC⟩ := h n hn
  refine ⟨max C' 2, ?_⟩
  intro l _ K R hl hK hR hI
  have h1 : C' < l := lt_of_le_of_lt (le_max_left _ _) hl
  have h2 : 2 < l := lt_of_le_of_lt (le_max_right _ _) hl
  have hS : Gal K ⊓ Gal (cyc l) ≤ Gal K := inf_le_left
  have hf : IsHom (Gal K ⊓ Gal (cyc l)) (red R) := hR.1.red.mono hS
  have fin : Finite (ReductionFiniteImage.imageSubgroupOfIsHom (red R) _ hf) := (ReductionFiniteImage.fin_image hK hR hS).to_subtype
  have irr : ActsIrreducibly₂ (ReductionFiniteImage.imageSubgroupOfIsHom (red R) _ hf) :=
    fun V hV => hI V fun g hg v hv => hV _ ⟨g, hg, rfl⟩ v hv
  obtain ⟨_, _, _, hA, _⟩ := hC l _ h1 fin irr
  exact ⟨hI, hA, fun e => absurd e h2.ne'⟩

end AutomorphyLifting.Q

end
end
section

open scoped Matrix Pointwise Kronecker
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphyLifting.Q.AdjointSemisimpleCoefficients

section Ad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]

theorem adMat_eq_kronecker_sub (g : Matrix ι ι R) :
    adMat g = g ⊗ₖ (1 : Matrix ι ι R) - (1 : Matrix ι ι R) ⊗ₖ g.transpose := by
  ext a b
  simp [adMat, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem adMat_map {S : Type} [CommRing S] (f : R →+* S) (g : Matrix ι ι R) :
    (adMat g).map f = adMat (g.map f) := by
  ext a b
  simp only [adMat, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul]
  split_ifs <;> simp

theorem adMat_sub (x y : Matrix ι ι R) : adMat (x - y) = adMat x - adMat y := by
  ext a b
  simp only [adMat, Matrix.sub_apply, Matrix.of_apply]
  ring

theorem charpoly_adMat_conj (A B A' : Matrix ι ι R) (h : A * A' = 1) :
    (adMat (A * B * A')).charpoly = (adMat B).charpoly := by
  have h' : A' * A = 1 := mul_eq_one_comm.mp h
  have ht : A'.transpose * A.transpose = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have ht' : A.transpose * A'.transpose = 1 := by
    rw [← Matrix.transpose_mul, h', Matrix.transpose_one]
  have e : adMat (A * B * A') =
      (A ⊗ₖ A'.transpose) * (adMat B * (A' ⊗ₖ A.transpose)) := by
    rw [adMat_eq_kronecker_sub, adMat_eq_kronecker_sub, sub_mul, mul_sub]
    congr 1
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, ht, mul_assoc]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, h,
        Matrix.transpose_mul, Matrix.transpose_mul]
  have e2 : (A' ⊗ₖ A.transpose) * (A ⊗ₖ A'.transpose) = (1 : Matrix (ι × ι) (ι × ι) R) := by
    rw [← Matrix.mul_kronecker_mul, h', ht', Matrix.kroneckerMap_one_one] <;> simp
  rw [e, Matrix.charpoly_mul_comm, mul_assoc, e2, mul_one]

theorem commute_adMat {x y : Matrix ι ι R} (h : x * y = y * x) : Commute (adMat x) (adMat y) := by
  have ht : x.transpose * y.transpose = y.transpose * x.transpose := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h]
  show adMat x * adMat y = adMat y * adMat x
  rw [adMat_eq_kronecker_sub, adMat_eq_kronecker_sub]
  simp only [sub_mul, mul_sub, ← Matrix.mul_kronecker_mul, one_mul, mul_one, h, ht]
  abel

theorem isNilpotent_adMat {w : Matrix ι ι R} (h : IsNilpotent w) : IsNilpotent (adMat w) := by
  obtain ⟨k, hk⟩ := h
  have p1 : ∀ m : ℕ, (w ⊗ₖ (1 : Matrix ι ι R)) ^ m = (w ^ m) ⊗ₖ (1 : Matrix ι ι R) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, mul_one, pow_succ]
  have p2 : ∀ m : ℕ, ((1 : Matrix ι ι R) ⊗ₖ w.transpose) ^ m
      = (1 : Matrix ι ι R) ⊗ₖ (w.transpose ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, mul_one, pow_succ]
  have n1 : IsNilpotent (w ⊗ₖ (1 : Matrix ι ι R)) := ⟨k, by rw [p1, hk]; simp⟩
  have n2 : IsNilpotent ((1 : Matrix ι ι R) ⊗ₖ w.transpose) :=
    ⟨k, by rw [p2, ← Matrix.transpose_pow, hk]; simp⟩
  have hc : Commute (w ⊗ₖ (1 : Matrix ι ι R)) ((1 : Matrix ι ι R) ⊗ₖ w.transpose) := by
    show _ * _ = _ * _
    simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [adMat_eq_kronecker_sub]
  exact hc.isNilpotent_sub n1 n2
end Ad

section Nil
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

theorem det_one_sub_nil {M : Matrix ι ι F} (hM : IsNilpotent M) : (1 - M).det = 1 := by
  have h0 : M.charpoly = Polynomial.X ^ Fintype.card ι :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
  have h1 := Matrix.eval_charpoly M 1
  rw [h0] at h1
  simpa using h1.symm

theorem det_sub_nil {B N : Matrix ι ι F} (hc : Commute B N) (hn : IsNilpotent N) :
    (B - N).det = B.det := by
  by_cases hB : IsUnit B
  · obtain ⟨u, rfl⟩ := hB
    have hM : IsNilpotent ((↑u⁻¹ : Matrix ι ι F) * N) := by
      have c : Commute (↑u⁻¹ : Matrix ι ι F) N := hc.units_inv_left
      exact c.isNilpotent_mul_left hn
    have e : (u : Matrix ι ι F) - N = u * (1 - (↑u⁻¹ : Matrix ι ι F) * N) := by
      rw [mul_sub, mul_one, Units.mul_inv_cancel_left]
    rw [e, Matrix.det_mul, det_one_sub_nil hM, mul_one]
  · have h2 : ¬ IsUnit (B - N) := fun h => hB (by
      have c : Commute N (B - N) := (hc.symm).sub_right (Commute.refl N)
      have := hn.isUnit_add_left_of_commute h c
      simpa using this)
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hB h2
    rw [hB, h2]

theorem charpoly_add_nil [Infinite F] {A N : Matrix ι ι F} (hc : Commute A N)
    (hn : IsNilpotent N) : (A + N).charpoly = A.charpoly := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, ← sub_sub]
  apply det_sub_nil _ hn
  exact Commute.sub_left (Matrix.scalar_commute t (fun r => Commute.all t r) N) hc
end Nil

end AutomorphyLifting.Q.AdjointSemisimpleCoefficients
end
end
section

open scoped Matrix Pointwise Kronecker
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphyLifting.Q.AdjointSemisimpleCoefficients

section Poly
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {K : Type} [Field K]

def adCharpolyCoeffPoly (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] (j : ℕ) : MvPolynomial (ι × ι) K :=
  (adMat (Matrix.of fun i i' => (X (i, i') : MvPolynomial (ι × ι) K))).charpoly.coeff j

theorem map_adCharpolyCoeffPoly {S : Type} [CommRing S] (f : MvPolynomial (ι × ι) K →+* S) (j : ℕ) :
    f (adCharpolyCoeffPoly ι K j) = (adMat (Matrix.of fun i i' => f (X (i, i')))).charpoly.coeff j := by
  have e : (Matrix.of fun i i' => f (X (i, i'))) =
      (Matrix.of fun i i' => (X (i, i') : MvPolynomial (ι × ι) K)).map f := by
    ext i i'; simp
  rw [e, ← adMat_map, Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

theorem evalAt_adCharpolyCoeffPoly (g : Matrix ι ι K) (j : ℕ) :
    evalAt g (adCharpolyCoeffPoly ι K j) = (adMat g).charpoly.coeff j := by
  have h := map_adCharpolyCoeffPoly (MvPolynomial.eval fun ij : ι × ι => g ij.1 ij.2) j
  have e : (Matrix.of fun i i' => (MvPolynomial.eval fun ij : ι × ι => g ij.1 ij.2) (X (i, i')
    : MvPolynomial (ι × ι) K)) = g := by
    ext i i'; simp
  rw [e] at h
  exact h

theorem evalT_adCharpolyCoeffPoly (g y : Matrix ι ι K) (j : ℕ) :
    evalExpSeries g y (adCharpolyCoeffPoly ι K j) = (adMat (g.map PowerSeries.C * expSeriesMatrix y)).charpoly.coeff j := by
  have h := map_adCharpolyCoeffPoly (MvPolynomial.eval₂Hom (PowerSeries.C (R := K))
    fun ij : ι × ι => (g.map PowerSeries.C * expSeriesMatrix y) ij.1 ij.2) j
  have e : (Matrix.of fun i i' => (MvPolynomial.eval₂Hom (PowerSeries.C (R := K))
    fun ij : ι × ι => (g.map PowerSeries.C * expSeriesMatrix y) ij.1 ij.2) (X (i, i')
    : MvPolynomial (ι × ι) K)) = g.map PowerSeries.C * expSeriesMatrix y := by
    ext1 i i'; simp
  rw [e] at h
  exact h

def blockAdCharpolyCoeffPoly (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (j : ℕ) :
    MvPolynomial ((ι ⊕ τ) × (ι ⊕ τ)) K :=
  rename (fun ij : ι × ι => ((Sum.inl ij.1 : ι ⊕ τ), (Sum.inl ij.2 : ι ⊕ τ))) (adCharpolyCoeffPoly ι K j)

theorem evalAt_blockAdCharpolyCoeffPoly (g : Matrix (ι ⊕ τ) (ι ⊕ τ) K) (j : ℕ) :
    evalAt g (blockAdCharpolyCoeffPoly ι τ K j) = (adMat g.toBlocks₁₁).charpoly.coeff j := by
  rw [evalAt, blockAdCharpolyCoeffPoly, eval_rename]
  exact evalAt_adCharpolyCoeffPoly g.toBlocks₁₁ j

theorem coeff_map_C_mul_mul_map_C (A A' : Matrix ι ι K) (M : Matrix ι ι (PowerSeries K)) (n : ℕ) (i j : ι) :
    PowerSeries.coeff n ((A.map PowerSeries.C * M * A'.map PowerSeries.C) i j) =
      (A * M.map (PowerSeries.coeff n) * A') i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, map_sum,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul]

theorem exp_series_conj (A A' y : Matrix ι ι K) (h : A * A' = 1) :
    expSeriesMatrix (A * y * A') = A.map PowerSeries.C * expSeriesMatrix y * A'.map PowerSeries.C := by
  have h' : A' * A = 1 := mul_eq_one_comm.mp h
  let U : (Matrix ι ι K)ˣ := ⟨A, A', h, h'⟩
  have hp : ∀ m : ℕ, (A * y * A') ^ m = A * y ^ m * A' := fun m => Units.conj_pow U y m
  ext1 i j
  ext n
  rw [coeff_map_C_mul_mul_map_C]
  have e : (expSeriesMatrix y).map (PowerSeries.coeff n) = ((n.factorial : K)⁻¹) • y ^ n := by
    ext a b
    simp [expSeriesMatrix]
  rw [e]
  simp [expSeriesMatrix, hp, Matrix.smul_apply]

theorem map_C_mul_map_C_eq_one (A A' : Matrix ι ι K) (h : A * A' = 1) :
    A.map PowerSeries.C * A'.map PowerSeries.C = (1 : Matrix ι ι (PowerSeries K)) := by
  have := Matrix.map_mul (L := A) (M := A') (f := (PowerSeries.C (R := K)))
  rw [← this, h]
  simp

theorem charpoly_adMat_conj_mul_exp_series (A A' B y : Matrix ι ι K) (h : A * A' = 1) :
    (adMat ((A * B * A').map PowerSeries.C * expSeriesMatrix (A * y * A'))).charpoly =
      (adMat (B.map PowerSeries.C * expSeriesMatrix y)).charpoly := by
  have h' : A' * A = 1 := mul_eq_one_comm.mp h
  have e : (A * B * A').map PowerSeries.C * expSeriesMatrix (A * y * A') =
      A.map PowerSeries.C * (B.map PowerSeries.C * expSeriesMatrix y) * A'.map PowerSeries.C := by
    rw [exp_series_conj A A' y h]
    simp only [Matrix.map_mul]
    have c := map_C_mul_map_C_eq_one A' A h'
    calc _ = A.map PowerSeries.C * B.map PowerSeries.C *
          (A'.map PowerSeries.C * A.map PowerSeries.C) * expSeriesMatrix y * A'.map PowerSeries.C := by
            simp only [mul_assoc]
      _ = _ := by rw [c]; simp only [mul_assoc, mul_one]
  rw [e]
  exact charpoly_adMat_conj _ _ _ (map_C_mul_map_C_eq_one A A' h)

theorem adMat_diagonal (d : ι → K) :
    adMat (Matrix.diagonal d) = Matrix.diagonal fun a : ι × ι => d a.1 - d a.2 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [adMat, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2, eq_comm]

theorem X_pow_cenDim_dvd_charpoly_adMat_diagonal (d : ι → K) :
    Polynomial.X ^ cenDim d ∣ (adMat (Matrix.diagonal d)).charpoly := by
  have key : ∀ S : Finset (ι × ι), (∀ a ∈ S, d a.1 = d a.2) →
      Polynomial.X ^ S.card ∣
        ∏ a : ι × ι, (Polynomial.X - Polynomial.C (d a.1 - d a.2)) := by
    intro S hS
    have e : ∏ a ∈ S, (Polynomial.X - Polynomial.C (d a.1 - d a.2)) =
        (Polynomial.X : Polynomial K) ^ S.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun a ha => ?_
      simp [hS a ha]
    rw [← e]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S)
  rw [adMat_diagonal, Matrix.charpoly_diagonal]
  unfold cenDim
  refine key _ fun a ha => ?_
  simp only [Finset.mem_filter] at ha
  exact ha.2

def conjLinearMap₂ (X : GL ι K) : Matrix ι ι K →ₗ[K] Matrix ι ι K where
  toFun y := X.val * y * X⁻¹.val
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' c a := by simp

theorem conjLinearMap_apply (X : GL ι K) (y : Matrix ι ι K) : conjLinearMap₂ X y = X.val * y * X⁻¹.val := rfl

theorem truncated_exp_zero_eq_one : expN (0 : Matrix ι ι K) = 1 := by
  by_cases hn : Nonempty ι
  · have : 0 < Fintype.card ι := Fintype.card_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    rw [expN, hm, Finset.sum_range_succ']
    simp
  · have : IsEmpty ι := not_nonempty_iff.mp hn
    exact Subsingleton.elim _ _
end Poly

section Blk
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {K : Type} [Field K]

theorem blk_mul {a b : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hb : b.toBlocks₂₁ = 0) :
    (a * b).toBlocks₁₁ = a.toBlocks₁₁ * b.toBlocks₁₁ := by
  ext i j
  have h : ∀ k, b (Sum.inr k) (Sum.inl j) = 0 := fun k => congrFun (congrFun hb k) j
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, h]

theorem blk_one : (1 : Matrix (ι ⊕ τ) (ι ⊕ τ) K).toBlocks₁₁ = 1 := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

variable {G : Subgroup (GL (ι ⊕ τ) K)}

def pUnit (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (g : GL (ι ⊕ τ) K) (hg : g ∈ G) : GL ι K where
  val := g.val.toBlocks₁₁
  inv := (g⁻¹).val.toBlocks₁₁
  val_inv := by
    rw [← blk_mul (hT.1 _ (G.inv_mem hg))]
    simp [blk_one]
  inv_val := by
    rw [← blk_mul (hT.1 _ hg)]
    simp [blk_one]

theorem pUnit_val (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (g : GL (ι ⊕ τ) K) (hg : g ∈ G) :
    (pUnit hT g hg).val = g.val.toBlocks₁₁ := rfl

def pGrp (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) : Subgroup (GL ι K) where
  carrier := pSet (G : Set (GL (ι ⊕ τ) K))
  one_mem' := ⟨1, G.one_mem, by simp [blk_one]⟩
  mul_mem' := by
    rintro a b ⟨g, hg, ha⟩ ⟨h, hh, hb⟩
    exact ⟨g * h, G.mul_mem hg hh, by
      rw [Units.val_mul, Units.val_mul, blk_mul (hT.1 _ hh), ha, hb]⟩
  inv_mem' := by
    rintro a ⟨g, hg, ha⟩
    refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
    have e : a = pUnit hT g hg := Units.ext ha
    rw [e]
    rfl

theorem coe_pGrp (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) :
    (pGrp hT : Set (GL ι K)) = pSet (G : Set (GL (ι ⊕ τ) K)) := rfl

theorem pUnit_mem (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (g : GL (ι ⊕ τ) K) (hg : g ∈ G) :
    pUnit hT g hg ∈ pGrp hT := ⟨g, hg, rfl⟩
end Blk

end AutomorphyLifting.Q.AdjointSemisimpleCoefficients
end
end
section

open scoped Matrix Pointwise Kronecker
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphyLifting.Q.AdjointSemisimpleCoefficients

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem dvd_of_coset (hE3 : PropE3) [CharZero K] (H : Subgroup (GL ι K)) (g1 s : GL ι K) (r : ℕ)
    (hr : ∀ j < r, ∀ h ∈ cosetP g1 (H : Set (GL ι K)), evalAt h.val (adCharpolyCoeffPoly ι K j) = 0)
    (hs : s ∈ cosetP g1 (H : Set (GL ι K))) {y : Matrix ι ι K}
    (hy : y ∈ noriLieAlgebra (H : Set (GL ι K))) :
    Polynomial.X ^ r ∣ (adMat (s.val.map PowerSeries.C * expSeriesMatrix y)).charpoly := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  rw [← evalT_adCharpolyCoeffPoly]
  have hz : s ∈ zClosure (cosetP g1 (H : Set (GL ι K))) := fun P hP => hP s hs
  exact (hE3 ι K H g1 (adCharpolyCoeffPoly ι K j) (hr j hj) s hz y hy).1

theorem cenDim_le (d : ι → K) {M : Matrix ι ι K} {r : ℕ}
    (hM : (adMat M).charpoly = (adMat (Matrix.diagonal d)).charpoly)
    (hc : (adMat M).charpoly.coeff r ≠ 0) : cenDim d ≤ r := by
  by_contra hlt
  exact hc (by
    rw [hM]
    exact Polynomial.X_pow_dvd_iff.mp (X_pow_cenDim_dvd_charpoly_adMat_diagonal d) r (not_le.mp hlt))

theorem diag_ne_zero {d : ι → K} (W : GL ι K) (hW : W.val = Matrix.diagonal d) (i : ι) :
    d i ≠ 0 := by
  have h1 : W.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp W.isUnit).ne_zero
  rw [hW, Matrix.det_diagonal] at h1
  exact (Finset.prod_ne_zero_iff.mp h1) i (Finset.mem_univ i)

theorem diag_inv {d : ι → K} (W : GL ι K) (hW : W.val = Matrix.diagonal d) :
    W⁻¹.val = Matrix.diagonal fun i => (d i)⁻¹ := by
  have h : W.val * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [hW, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (diag_ne_zero W hW i)
  calc W⁻¹.val = W⁻¹.val * (W.val * Matrix.diagonal (fun i => (d i)⁻¹)) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc]; simp

theorem nil_conj (X : GL ι K) {x : Matrix ι ι K} (hx : IsNilpotent x) :
    IsNilpotent (X⁻¹.val * x * X.val) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [Units.conj_pow' X x k, hk]
  simp

theorem log_comm (hE1 : PropE1) [CharZero K] (s u : GL ι K) (hsu : s * u = u * s) :
    unipotentLog₃ u.val * s.val = s.val * unipotentLog₃ u.val := by
  have h3 := (hE1 ι ι K).2.2.1 u.val s
  have e : s.val * u.val * s⁻¹.val = u.val := by
    rw [← Units.val_mul, hsu, Units.val_mul, mul_assoc]
    simp
  rw [e] at h3
  calc unipotentLog₃ u.val * s.val = (s.val * unipotentLog₃ u.val * s⁻¹.val) * s.val := by rw [← h3]
    _ = _ := by rw [mul_assoc]; simp

theorem unip_triv (hE1 : PropE1) (hE2 : PropE2) (hE3 : PropE3) (hR : PropR) (h0 : PropS0)
    (hs1 : PropS1) [IsAlgClosed K] [CharZero K] (H : Subgroup (GL ι K)) (G0 : Set (GL ι K))
    (hN : NormalisesSet G0 (H : Set (GL ι K))) (hS : SpanAll G0) (g1 s u : GL ι K) (r : ℕ)
    (hr : ∀ j < r, ∀ h ∈ cosetP g1 (H : Set (GL ι K)), evalAt h.val (adCharpolyCoeffPoly ι K j) = 0)
    (hs : s ∈ cosetP g1 (H : Set (GL ι K))) (hsH : s ∈ H) (hss : IsDiagonalisableMatrix s.val)
    (hc : (adMat s.val).charpoly.coeff r ≠ 0) (huH : u ∈ H) (hu : Unip u.val)
    (hsu : s * u = u * s) : u = 1 := by
  obtain ⟨X, d, hX⟩ := hss
  have e1 := hE1 ι ι K
  have e2 := hE2 ι K H
  obtain ⟨W, hWdef⟩ : ∃ W : GL ι K, W = X⁻¹ * s * X := ⟨_, rfl⟩
  have hW : W.val = Matrix.diagonal d := by
    rw [hWdef, Units.val_mul, Units.val_mul, hX]
    simp [mul_assoc]
  have hsW : s = X * W * X⁻¹ := by
    rw [hWdef]
    simp [mul_assoc]
  have hd := diag_ne_zero W hW
  have hdi := diag_inv W hW
  have hXX : X⁻¹.val * X.val = 1 := by simp
  set L := noriLieAlgebra (H : Set (GL ι K)) with hL
  let L' : Submodule K (Matrix ι ι K) := L.comap (conjLinearMap₂ X)
  have memL' : ∀ y, y ∈ L' ↔ X.val * y * X⁻¹.val ∈ L := fun y => Iff.rfl
  have hstab : ∀ z ∈ L', Matrix.diagonal d * z * Matrix.diagonal (fun i => (d i)⁻¹) ∈ L' := by
    intro z hz
    rw [memL']
    have hsN : NormalisesSet {s} (H : Set (GL ι K)) := by
      intro g hg h hh
      rw [Set.mem_singleton_iff.mp hg]
      exact H.mul_mem (H.mul_mem hsH hh) (H.inv_mem hsH)
    have := e2.2 s hsN _ ((memL' z).mp hz)
    have e : s.val * (X.val * z * X⁻¹.val) * s⁻¹.val =
        X.val * (Matrix.diagonal d * z * Matrix.diagonal (fun i => (d i)⁻¹)) * X⁻¹.val := by
      rw [← hW, ← hdi, hsW]
      simp [mul_assoc]
    rwa [e] at this
  have descentField1 : cenDim d ≤ r := by
    refine cenDim_le d ?_ hc
    rw [hX, ← hW]
    exact charpoly_adMat_conj _ _ _ (by simp)
  have hcond : ∀ y ∈ L', y * Matrix.diagonal d = Matrix.diagonal d * y →
      ∀ μ : K, (eigenspaceProjector₂ d μ).trace * ((eigenspaceProjector₂ d μ * y) ^ 2).trace = (eigenspaceProjector₂ d μ * y).trace ^ 2 := by
    intro y hy hyc
    refine h0 ι K d y hd hyc ?_
    have hdv := dvd_of_coset hE3 H g1 s r hr hs ((memL' y).mp hy)
    have e := charpoly_adMat_conj_mul_exp_series X⁻¹.val X.val s.val (X.val * y * X⁻¹.val) hXX
    have e3 : X⁻¹.val * s.val * X.val = Matrix.diagonal d := by
      rw [← hW, hWdef]; simp [mul_assoc]
    have e4 : X⁻¹.val * (X.val * y * X⁻¹.val) * X.val = y := by simp [mul_assoc]
    rw [e3, e4] at e
    rw [e]
    exact (pow_dvd_pow _ descentField1).trans hdv
  set x := unipotentLog₃ u.val with hxdef
  have hxL : x ∈ L := Submodule.subset_span ⟨u, huH, hu, rfl⟩
  have hxs : x * s.val = s.val * x := log_comm hE1 s u hsu
  have hxn : IsNilpotent x := (e1.1 u.val hu).1
  have hx'L : X⁻¹.val * x * X.val ∈ L' := by
    rw [memL']
    have : X.val * (X⁻¹.val * x * X.val) * X⁻¹.val = x := by simp [mul_assoc]
    rwa [this]
  have hx'c : (X⁻¹.val * x * X.val) * Matrix.diagonal d
      = Matrix.diagonal d * (X⁻¹.val * x * X.val) := by
    have e3 : Matrix.diagonal d = X⁻¹.val * s.val * X.val := by
      rw [← hW, hWdef]; simp [mul_assoc]
    rw [e3]
    calc X⁻¹.val * x * X.val * (X⁻¹.val * s.val * X.val) = X⁻¹.val * (x * s.val) * X.val := by
          simp [mul_assoc]
      _ = X⁻¹.val * (s.val * x) * X.val := by rw [hxs]
      _ = _ := by simp [mul_assoc]
  have horth' := hs1 ι K d L' hd hstab hcond _ hx'L hx'c (nil_conj X hxn)
  have horth : ∀ z ∈ L, (x * z).trace = 0 := by
    intro z hz
    have hz' : X⁻¹.val * z * X.val ∈ L' := by
      rw [memL']
      have : X.val * (X⁻¹.val * z * X.val) * X⁻¹.val = z := by simp [mul_assoc]
      rwa [this]
    have := horth' _ hz'
    have e : X⁻¹.val * x * X.val * (X⁻¹.val * z * X.val) = X⁻¹.val * (x * z) * X.val := by
      simp [mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← mul_assoc] at this
    simpa using this
  have hspan : L ≤ Submodule.span K {x | x ∈ L ∧ IsNilpotent x} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, hvu, rfl⟩
    exact Submodule.subset_span ⟨Submodule.subset_span ⟨v, hv, hvu, rfl⟩, (e1.1 v.val hvu).1⟩
  have hG0 : ∀ g ∈ G0, ∀ x ∈ L, g.val * x * g⁻¹.val ∈ L := by
    intro g hg x hx
    refine e2.2 g ?_ x hx
    intro g' hg' h hh
    rw [Set.mem_singleton_iff.mp hg']
    exact hN g hg h hh
  have hx0 : x = 0 := hR ι K L G0 e2.1 hspan hG0 hS x hxL horth
  have h2 := (e1.1 u.val hu).2.1
  rw [← hxdef, hx0, truncated_exp_zero_eq_one] at h2
  exact Units.ext h2.symm

end AutomorphyLifting.Q.AdjointSemisimpleCoefficients
end
end
section

open scoped Matrix Pointwise Kronecker
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphyLifting.Q.AdjointSemisimpleCoefficients

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {K : Type} [Field K]

theorem plus_le (G : Subgroup (GL (ι ⊕ τ) K)) :
    unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) ≤ G :=
  (Subgroup.closure_le _).mpr fun _ h => h.1

theorem semis_of_coef (h1 : PropE1) (h1b : JordanDecompositionUnipotents) (h2 : PropE2) (h3 : PropE3) (hR : PropR)
    (h0 : PropS0) (hs1 : PropS1) [IsAlgClosed K] [CharZero K]
    (G : Subgroup (GL (ι ⊕ τ) K)) (G0 : Set (GL ι K))
    (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (hJ : JordanC (G : Set (GL (ι ⊕ τ) K)))
    (hN : NormalisesSet G0 (pSet (G : Set (GL (ι ⊕ τ) K)))) (hS : SpanAll G0)
    (g0 : GL (ι ⊕ τ) K) (hg0 : g0 ∈ G) (r : ℕ)
    (hr : ∀ j < r, ∀ h ∈ cosetP g0 (G : Set (GL (ι ⊕ τ) K)), evalAt h.val (blockAdCharpolyCoeffPoly ι τ K j) = 0)
    (g : GL (ι ⊕ τ) K) (hg : g ∈ cosetP g0 (G : Set (GL (ι ⊕ τ) K)))
    (hne : evalAt g.val (blockAdCharpolyCoeffPoly ι τ K r) ≠ 0) : IsDiagonalisableMatrix g.val := by
  have hle := plus_le G
  have e1 := h1 ι τ K
  have eb := h1b ι τ K
  have hplus := (eb.2.2.2.2 G hT hJ).2
  obtain ⟨w, hw, rfl⟩ := hg
  replace hne : evalAt (g0 * w).val (blockAdCharpolyCoeffPoly ι τ K r) ≠ 0 := hne
  show IsDiagonalisableMatrix (g0 * w).val
  have hwG : w ∈ G := hle hw
  have hgG : g0 * w ∈ G := G.mul_mem hg0 hwG
  obtain ⟨s, hsG, u, huG, hgsu, hcomm, hss, hu⟩ := hJ _ hgG
  have huP : u ∈ unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) := Subgroup.subset_closure ⟨huG, hu⟩
  obtain ⟨w', hw', hsw⟩ : ∃ w' ∈ unipotentGenerated (G : Set (GL (ι ⊕ τ) K)), s = g0 * w' :=
    ⟨w * u⁻¹, Subgroup.mul_mem _ hw (Subgroup.inv_mem _ huP), by
      rw [← mul_assoc, hgsu]; simp⟩
  have hw'G : w' ∈ G := hle hw'
  set H := pGrp hT with hH
  set ps := pUnit hT s hsG with hps
  set pu := pUnit hT u huG with hpu
  set p0 := pUnit hT g0 hg0 with hp0
  have h21 : ∀ v ∈ G, v.val.toBlocks₂₁ = 0 := fun v hv => hT.1 v hv
  have hplus' : ((unipotentGenerated (H : Set (GL ι K)) : Subgroup (GL ι K)) : Set (GL ι K)) =
      pSet ((unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) : Set (GL (ι ⊕ τ) K))) := hplus
  have hr' : ∀ j < r, ∀ h ∈ cosetP p0 (H : Set (GL ι K)), evalAt h.val (adCharpolyCoeffPoly ι K j) = 0 := by
    rintro j hj _ ⟨h', hh', rfl⟩
    have hh2 : h' ∈ ((unipotentGenerated (H : Set (GL ι K)) : Subgroup (GL ι K)) : Set (GL ι K)) := hh'
    rw [hplus'] at hh2
    obtain ⟨v, hv, hvh⟩ := hh2
    have := hr j hj (g0 * v) ⟨v, hv, rfl⟩
    rw [evalAt_blockAdCharpolyCoeffPoly, Units.val_mul, blk_mul (h21 v (hle hv)), ← hvh] at this
    rw [evalAt_adCharpolyCoeffPoly, Units.val_mul]
    exact this
  have hs' : ps ∈ cosetP p0 (H : Set (GL ι K)) := by
    have hmem : pUnit hT w' hw'G ∈ unipotentGenerated (H : Set (GL ι K)) := by
      have : pUnit hT w' hw'G ∈ ((unipotentGenerated (H : Set (GL ι K)) : Subgroup (GL ι K)) : Set (GL ι K)) := by
        rw [hplus']
        exact ⟨w', hw', rfl⟩
      exact this
    refine ⟨_, hmem, ?_⟩
    apply Units.ext
    show p0.val * (pUnit hT w' hw'G).val = ps.val
    rw [hps, hp0, pUnit_val, pUnit_val, pUnit_val, hsw, Units.val_mul, blk_mul (h21 _ hw'G)]
  have hsem : IsDiagonalisableMatrix ps.val := eb.2.2.2.1 s.val (h21 s hsG) hss
  have hup : Unip pu.val := (e1.2.2.2 u.val (h21 u huG) hu).1
  have hmulg : (g0 * w).val.toBlocks₁₁ = ps.val * pu.val := by
    rw [hgsu, Units.val_mul, blk_mul (h21 u huG)]
    rfl
  have hcm : ps * pu = pu * ps := by
    apply Units.ext
    show ps.val * pu.val = pu.val * ps.val
    have := congrArg (fun m : GL (ι ⊕ τ) K => m.val.toBlocks₁₁) hcomm
    simp only [Units.val_mul, blk_mul (h21 u huG), blk_mul (h21 s hsG)] at this
    exact this
  have hcmv : ps.val * pu.val = pu.val * ps.val := congrArg Units.val hcm
  have hchar : (adMat (ps.val * pu.val)).charpoly = (adMat ps.val).charpoly := by
    have hw1 : ps.val * pu.val - ps.val = ps.val * (pu.val - 1) := by
      rw [mul_sub, mul_one]
    have hnil : IsNilpotent (ps.val * (pu.val - 1)) := by
      have c : Commute ps.val (pu.val - 1) := by
        show _ * _ = _ * _
        rw [mul_sub, sub_mul, mul_one, one_mul, hcmv]
      exact c.isNilpotent_mul_left hup
    have hcomm2 : ps.val * (ps.val * pu.val - ps.val) = (ps.val * pu.val - ps.val) * ps.val := by
      rw [mul_sub, sub_mul, mul_assoc ps.val pu.val ps.val, ← hcmv]
    have c2 : Commute (adMat ps.val) (adMat (ps.val * pu.val - ps.val)) := commute_adMat hcomm2
    have n2 : IsNilpotent (adMat (ps.val * pu.val - ps.val)) := isNilpotent_adMat (hw1 ▸ hnil)
    have := charpoly_add_nil c2 n2
    rwa [adMat_sub, add_sub_cancel] at this
  have hc : (adMat ps.val).charpoly.coeff r ≠ 0 := by
    rw [evalAt_blockAdCharpolyCoeffPoly, hmulg, hchar] at hne
    exact hne
  have hpu1 : pu = 1 := unip_triv h1 h2 h3 hR h0 hs1 H G0 hN hS p0 ps pu r hr' hs'
    (pUnit_mem hT s hsG) hsem hc (pUnit_mem hT u huG) hup hcm
  have hu1 : u = 1 := by
    apply hT.2 huG G.one_mem
    show u.val.toBlocks₁₁ = (1 : GL (ι ⊕ τ) K).val.toBlocks₁₁
    have := congrArg Units.val hpu1
    rw [Units.val_one, blk_one]
    exact this
  have : g0 * w = s := by rw [hgsu, hu1, mul_one]
  rw [this]
  exact hss

end AutomorphyLifting.Q.AdjointSemisimpleCoefficients

namespace AutomorphyLifting.Q
open AutomorphyLifting.Q.AdjointSemisimpleCoefficients

theorem propS_of (h1 : PropE1) (h1b : JordanDecompositionUnipotents) (h2 : PropE2) (h3 : PropE3) (h4 : PropE4)
    (hR : PropR) (h0 : PropS0) (hs1 : PropS1) : SemisimpleElementsDense := by
  intro ι τ K _ _ _ _ _ _ _ G G0 hT hJ hN hS g hg P hP
  have hgC : g ∈ cosetP g (G : Set (GL (ι ⊕ τ) K)) := ⟨1, Subgroup.one_mem _, by simp⟩
  have hle := plus_le G
  have hne : ∃ r, ∃ h ∈ cosetP g (G : Set (GL (ι ⊕ τ) K)), evalAt h.val (blockAdCharpolyCoeffPoly ι τ K r) ≠ 0 := by
    refine ⟨Fintype.card (ι × ι), g, hgC, ?_⟩
    rw [evalAt_blockAdCharpolyCoeffPoly]
    have hm := Matrix.charpoly_monic (adMat g.val.toBlocks₁₁)
    have hd := Matrix.charpoly_natDegree_eq_dim (adMat g.val.toBlocks₁₁)
    rw [← hd, hm.coeff_natDegree]
    exact one_ne_zero
  classical
  have hr : ∀ j < Nat.find hne, ∀ h ∈ cosetP g (G : Set (GL (ι ⊕ τ) K)),
      evalAt h.val (blockAdCharpolyCoeffPoly ι τ K j) = 0 := by
    intro j hj h hh
    by_contra hc
    exact Nat.find_min hne hj ⟨h, hh, hc⟩
  obtain ⟨h5, hh5, hn5⟩ := Nat.find_spec hne
  have hirr := (h4 (ι ⊕ τ) K G g).2 P (blockAdCharpolyCoeffPoly ι τ K (Nat.find hne)) (by
    rintro _ ⟨h, hh, rfl⟩
    by_cases hz : evalAt h.val (blockAdCharpolyCoeffPoly ι τ K (Nat.find hne)) = 0
    · have e : eval (fun ij : (ι ⊕ τ) × (ι ⊕ τ) => h.val ij.1 ij.2)
          (blockAdCharpolyCoeffPoly ι τ K (Nat.find hne)) = 0 := hz
      rw [e, mul_zero]
    · have hsem := semis_of_coef h1 h1b h2 h3 hR h0 hs1 G G0 hT hJ hN hS g hg _ hr h hh hz
      have hhG : h ∈ G := by
        obtain ⟨w, hw, rfl⟩ := hh
        exact G.mul_mem hg (hle hw)
      have e : eval (fun ij : (ι ⊕ τ) × (ι ⊕ τ) => h.val ij.1 ij.2) P = 0 := hP h ⟨hhG, hsem⟩
      rw [e, zero_mul])
  rcases hirr with h | h
  · exact h _ ⟨g, hgC, rfl⟩
  · exact absurd (h _ ⟨h5, hh5, rfl⟩) hn5

end AutomorphyLifting.Q

end
end
