import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationExistence
noncomputable section
open Matrix Finset
namespace ArtinSoluble.L.Loc.Highest
variable {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem exists_mul_lower (g : Matrix (Fin N) (Fin N) R) : ∃ b : Matrix (Fin N) (Fin N) R, b.BlockTriangular id ∧
    (∀ i j, i < j → (g * b) i j = 0) ∧ ∀ k, (g * b) k k = minor k g := by
  let b : Matrix (Fin N) (Fin N) R := .of fun i k =>
    if h : i ∈ Iic k then (g.submatrix ((↑) : Iic k → Fin N) ((↑) : Iic k → Fin N)).adjugate ⟨i, h⟩ ⟨k, mem_Iic.2 le_rfl⟩ else 0
  have key : ∀ i k, i ≤ k → (g * b) i k = if i = k then minor k g else 0 := fun i k h => by
    have := congrFun (congrFun (mul_adjugate (g.submatrix ((↑) : Iic k → Fin N) ((↑) : Iic k → Fin N))) ⟨i, mem_Iic.2 h⟩)
      ⟨k, mem_Iic.2 le_rfl⟩
    rw [mul_apply, ← sum_subset (subset_univ (Iic k)) fun l _ hl => by simp only [b, of_apply, dif_neg hl, mul_zero], ← sum_coe_sort]
    simpa [mul_apply, one_apply, b, minor, -mem_Iic] using this
  exact ⟨b, fun i k h => dif_neg (by simpa using h), fun i j h => by rw [key i j h.le, if_neg h.ne], fun k => by simp [key]⟩

theorem eq_zero_of_lower (m : Fin N → ℕ) {f : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℤ) → MvPolynomial (Fin N × Fin N) ℤ}
    (hb : ∀ g b, b.BlockTriangular id → f (g * b) = f g * top m b) (hl : ∀ l, (∀ i j, i < j → l i j = 0) → f l = 0) :
    f (mvPolynomialX _ _ ℤ) = 0 := by
  obtain ⟨b, h1, h2, h3⟩ := exists_mul_lower (mvPolynomialX (Fin N) (Fin N) ℤ)
  have hd : (mvPolynomialX (Fin N) (Fin N) ℤ * b).det ≠ 0 := by
    rw [det_of_lowerTriangular _ (by exact fun i j h => h2 i j h)]
    refine prod_ne_zero_iff.2 fun k _ h => ?_
    have := congrArg (evalMat (1 : Matrix (Fin N) (Fin N) ℤ)) h
    rw [h3, map_minor, show (mvPolynomialX (Fin N) (Fin N) ℤ).map (evalMat (1 : Matrix (Fin N) (Fin N) ℤ)) = 1 by ext; simp,
      minor_upper k blockTriangular_one] at this
    simp at this
  rw [det_mul, det_of_upperTriangular h1] at hd
  refine (mul_eq_zero.1 ((hb _ b h1).symm.trans (hl _ h2))).resolve_right ?_
  rw [top_upper m h1]
  exact prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hd) k hk)

theorem minor_eq (k : Fin N) (g : Matrix (Fin N) (Fin N) R) : minor k g = (g.submatrix (Fin.castLE k.2) (Fin.castLE k.2)).det := by
  let e : Fin (k.1 + 1) ≃ Iic k := ⟨fun i => ⟨Fin.castLE k.2 i, mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩,
    fun i => ⟨i.1.1, Nat.lt_succ_of_le (Fin.le_def.1 (mem_Iic.1 i.2))⟩, fun _ => rfl, fun _ => rfl⟩
  rw [minor, ← det_submatrix_equiv_self e]; rfl

variable (𝒱 : Weight N)

theorem highestWeight_antitone : Antitone 𝒱.hw := by
  obtain _ | n := N
  · exact Subsingleton.antitone _
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  have := 𝒱.anti (Fin.castSucc_lt_succ (i := i))
  have h1 := 𝒱.highestWeightEq i.succ
  have h2 := 𝒱.highestWeightEq i.castSucc
  simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
  omega

def diffs (i : Fin N) : ℕ := 𝒱.hw i - if h : i.1 + 1 < N then 𝒱.hw ⟨_, h⟩ else 0

theorem sum_diffs (i : Fin N) : ∑ k ∈ Ici i, diffs 𝒱 k = 𝒱.hw i := by
  obtain _ | n := N
  · exact i.elim0
  induction i using Fin.reverseInduction with
  | last => rw [show Ici (Fin.last n) = {Fin.last n} by ext; simp]; simp [diffs]
  | cast i ih =>
    rw [Ici_eq_cons_Ioi, sum_cons, show Ioi i.castSucc = Ici i.succ by ext; simp [Fin.castSucc_lt_iff_succ_le], ih, diffs,
      dif_pos (by simp)]
    exact Nat.sub_add_cancel (highestWeight_antitone 𝒱 (Fin.castSucc_le_succ i))

theorem apply_ρ (f : R →+* S) (g : Matrix (Fin N) (Fin N) R) (u v) : f (𝒱.ρ g u v) = 𝒱.ρ (g.map f) u v := map_evalMat _ _ _

theorem ρ_vec {g : Matrix (Fin N) (Fin N) R} (h : g.BlockTriangular id) :
    𝒱.ρ g *ᵥ (fun u => (𝒱.vec u : R)) = top (diffs 𝒱) g • fun u => (𝒱.vec u : R) := by
  simp only [top_upper _ h, sum_diffs]; exact 𝒱.poly_vec R g h

open Polynomial in
theorem exists_covec_lower (i₀ : 𝒱.d) : ∃ u : 𝒱.d → ℤ, ∀ l : Matrix (Fin N) (Fin N) R, (∀ i j, i < j → l i j = 0) →
    (fun i => (u i : R)) ⬝ᵥ 𝒱.ρ l *ᵥ (fun i => (𝒱.vec i : R)) = 𝒱.vec i₀ * top (diffs 𝒱) l := by
  let e := ∑ i : Fin N, (i : ℕ) * 𝒱.hw i
  refine ⟨fun j => (𝒱.ρ (cochar N (X : ℤ[X])) i₀ j).coeff e, fun l hl => ?_⟩
  let l' : Matrix (Fin N) (Fin N) R[X] := .of fun i j => C (l i j) * X ^ ((i : ℕ) - j)
  have h1 : cochar N X * l.map C = l' * cochar N X := Matrix.ext fun i j => by
    simp only [cochar, diagonal_mul, mul_diagonal, map_apply, l', of_apply]
    obtain h | h := lt_or_ge i j
    · simp [hl i j h]
    · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  have h2 : l'.map (evalRingHom 0) = diagonal fun i => l i i := Matrix.ext fun i j => by
    obtain h | rfl | h := lt_trichotomy i j
    · simp [l', hl i j h, h.ne]
    · simp [l']
    · simp [l', h.ne', Nat.sub_ne_zero_of_lt h]
  have h3 : top (diffs 𝒱) (cochar N (X : R[X])) = X ^ e := by
    simp [cochar, top_upper _ (blockTriangular_diagonal _), sum_diffs, ← pow_mul, prod_pow_eq_pow_sum, e]
  have h4 : top (diffs 𝒱) (diagonal fun i => l i i) = top (diffs 𝒱) l := by
    rw [show top (diffs 𝒱) l = top (diffs 𝒱) lᵀ by simp only [top, minor, ← transpose_submatrix, det_transpose],
      top_upper _ (blockTriangular_diagonal _), top_upper (b := lᵀ) _ (by exact fun i j h => hl j i h)]
    simp
  have hv : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g) (j),
      (𝒱.ρ (g.map f) *ᵥ fun i => (𝒱.vec i : B)) j = f ((𝒱.ρ g *ᵥ fun i => (𝒱.vec i : A)) j) := fun f g j => by
    simp [mulVec, dotProduct, apply_ρ]
  have := congrArg (fun g => ((𝒱.ρ g *ᵥ fun i => (𝒱.vec i : R[X])) i₀).coeff e) h1
  simp only [_root_.map_mul, ← mulVec_mulVec] at this
  rw [ρ_vec 𝒱 (g := cochar N X) (blockTriangular_diagonal _), h3, mulVec_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul',
    if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, ← coe_evalRingHom, ← hv, h2, ρ_vec 𝒱 (blockTriangular_diagonal _), h4,
    Pi.smul_apply, smul_eq_mul] at this
  rw [mul_comm, ← this, mulVec, dotProduct, dotProduct, finset_sum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [hv, coeff_mul_C, show cochar N (X : R[X]) = (cochar N (X : ℤ[X])).map (mapRingHom (Int.castRingHom R)) by simp [cochar],
    ← apply_ρ]
  simp

theorem exists_covec : ∃ u : 𝒱.d → ℤ, u ⬝ᵥ 𝒱.vec ≠ 0 ∧ ∀ (R : Type) [CommRing R] (g : Matrix (Fin N) (Fin N) R),
    (fun i => (u i : R)) ⬝ᵥ 𝒱.ρ g *ᵥ (fun i => (𝒱.vec i : R)) = (u ⬝ᵥ 𝒱.vec : ℤ) * top (diffs 𝒱) g := by
  obtain ⟨i₀, h0⟩ := Function.ne_iff.1 𝒱.vec_ne
  obtain ⟨u, hu⟩ := exists_covec_lower (R := MvPolynomial (Fin N × Fin N) ℤ) 𝒱 i₀
  have h1 := eq_zero_of_lower (diffs 𝒱) (by
    intro g b hb
    simp only [_root_.map_mul, ← mulVec_mulVec, ρ_vec 𝒱 hb, mulVec_smul, dotProduct_smul, top_mul_upper _ _ hb, smul_eq_mul]
    ring) fun l hl => sub_eq_zero.2 (hu l hl)
  have h2 : ∀ (R : Type) [CommRing R] (g : Matrix (Fin N) (Fin N) R),
      (fun i => (u i : R)) ⬝ᵥ 𝒱.ρ g *ᵥ (fun i => (𝒱.vec i : R)) = 𝒱.vec i₀ * top (diffs 𝒱) g := fun R _ g => by
    simpa [mulVec, dotProduct, apply_ρ, map_top, show (mvPolynomialX (Fin N) (Fin N) ℤ).map (evalMat g) = g by ext; simp]
      using congrArg (evalMat g) (sub_eq_zero.1 h1)
  have h3 : u ⬝ᵥ 𝒱.vec = 𝒱.vec i₀ := by simpa [top_upper _ blockTriangular_one] using h2 ℤ 1
  exact ⟨u, h3 ▸ h0, h3 ▸ h2⟩

variable {k : Type} [Field k] {d : Type} [Fintype d] [DecidableEq d]

theorem span_eq_top_of {s : Set (Matrix d d k)} (h : ∀ a : d → d → k, (∀ A ∈ s, ∑ u, ∑ v, a u v * A u v = 0) → a = 0) :
    Submodule.span k s = ⊤ := by
  by_contra hs
  obtain ⟨ℓ, h0, hℓ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
  have e : ∀ A, ℓ A = ∑ u, ∑ v, ℓ (single u v 1) * A u v := fun A => by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← _root_.map_smul]; simp
  have := funext_iff.1 (h _ fun A hA => (e A).symm.trans (hℓ (Submodule.subset_span hA)))
  simp only [funext_iff] at this
  exact h0 (LinearMap.ext fun A => by rw [e]; simp [this])

open MvPolynomial in
theorem indep_ρ [CharZero k] (a : 𝒱.d → 𝒱.d → k) (h : ∀ g : GL (Fin N) k, ∑ u, ∑ v, a u v * 𝒱.ρ g.1 u v = 0) : a = 0 := by
  have h1 := (Module.Flat.linearIndependent_one_tmul (S := k) 𝒱.indep).map'
    (algebraTensorAlgEquiv (σ := Fin N × Fin N) ℤ k).toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  have h2 : (∑ u, ∑ v, a u v • (𝒱.poly u v).map (Int.castRingHom k)) * (mvPolynomialX (Fin N) (Fin N) k).det = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [_root_.map_mul, _root_.map_zero, RingHom.map_det, mul_eq_zero, or_iff_not_imp_right]
    intro hx
    simpa [Weight.ρ, evalMat] using h (GeneralLinearGroup.mkOfDetNeZero _ hx)
  have h3 := (mul_eq_zero.1 h2).resolve_right (det_mvPolynomialX_ne_zero _ _)
  ext u v
  exact Fintype.linearIndependent_iff.1 h1 (fun i => a i.1 i.2) (by simpa [Fintype.sum_prod_type] using h3) (u, v)

theorem indep_tens [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι] (a : (ι → 𝒱.d) → (ι → 𝒱.d) → k)
    (h : ∀ g : ι → Matrix (Fin N) (Fin N) k, ∑ u, ∑ v, a u v * ∏ σ, 𝒱.ρ (g σ) (u σ) (v σ) = 0) : a = 0 := by
  classical
  have hs : Submodule.span k (Set.range (𝒱.ρ (R := k))) = ⊤ := span_eq_top_of fun a h => indep_ρ 𝒱 a fun g => h _ ⟨_, rfl⟩
  ext u v
  let f : MultilinearMap k (fun _ : ι => Matrix 𝒱.d 𝒱.d k) k :=
    ∑ u, ∑ v, a u v • (MultilinearMap.mkPiAlgebra k ι k).compLinearMap fun σ => entryLinearMap k k (u σ) (v σ)
  have : f = 0 := MultilinearMap.ext_of_span_eq_top (g := fun _ => 𝒱.ρ (R := k)) (fun _ => hs) fun g => by simpa [f] using h g
  have := DFunLike.congr_fun this fun σ => single (u σ) (v σ) 1
  simp [f, single_apply, prod_boole, forall_and, ← funext_iff] at this
  simpa [ite_and] using this

open MvPolynomial in
theorem eval_eq_zero_of_isOpen {F K L ι : Type} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K]
    [Field L] [Algebra F L] [Finite ι] {U : Set (ι → K)} (hU : IsOpen U) (hne : U.Nonempty) {Q : MvPolynomial ((K →ₐ[F] L) × ι) L}
    (h : ∀ g ∈ U, eval (fun e => e.1 (g e.2)) Q = 0) (x) : eval x Q = 0 := by
  classical
  let b := Module.finBasis F K
  let φ (c : Fin (Module.finrank F K) × ι → F) (i : ι) : K := ∑ j, c (j, i) • b j
  obtain ⟨g, hg⟩ := hne
  obtain ⟨s, hs, hsU⟩ := isOpen_pi_iff'.1 (hU.preimage (f := φ) (by fun_prop)) (fun e => b.repr (g e.2) e.1) (by simpa [φ] using hg)
  let Q' : MvPolynomial (Fin (Module.finrank F K) × ι) L := bind₁ (fun e => ∑ j, X (j, e.2) * C (e.1 (b j))) Q
  have hQ' : ∀ c, eval c Q' = eval (fun e => ∑ j, c (j, e.2) * e.1 (b j)) Q := fun c => by
    refine (eval₂Hom_bind₁ _ _ _ _).trans ?_; simp
  have h0 : Q' = 0 := funext_set (fun e => algebraMap F L '' s e)
    (fun e => (infinite_of_mem_nhds _ ((hs e).1.mem_nhds (hs e).2)).image (algebraMap F L).injective.injOn) fun c hc => by
      choose c' h1 h2 using fun e => hc e trivial
      simpa [hQ', φ, Algebra.smul_def, h2] using h (φ c') (hsU fun e _ => h1 e)
  have hli : LinearIndependent L fun (σ : K →ₐ[F] L) j => σ (b j) :=
    (linearIndependent_algHom_toLinearMap F K L).map' (b.constr L).symm.toLinearMap (LinearEquiv.ker _)
  have hsp := span_flip_eq_top_iff_linearIndependent.2 hli
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun L).1 (hsp.ge (Submodule.mem_top (x := fun σ => x (σ, i))))
  have := hQ' fun e => c e.2 e.1
  rw [h0, _root_.map_zero] at this
  rw [this]; congr 2; ext e
  simpa [flip] using (congrFun (hc e.2) e.1).symm

open MvPolynomial in
theorem span_tens {F K : Type} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K]
    [Algebra F k] [CharZero k] [DecidableEq (K →ₐ[F] k)] {U : Set (Matrix (Fin N) (Fin N) K)} (hU : IsOpen U) (hne : U.Nonempty) :
    Submodule.span k ((fun g => 𝒱.tens fun σ : K →ₐ[F] k => 𝒱.ρ (g.map σ)) '' U) = ⊤ := by
  refine span_eq_top_of fun a h => indep_tens 𝒱 a fun g => ?_
  let Q : MvPolynomial ((K →ₐ[F] k) × Fin N × Fin N) k := ∑ u, ∑ v, C (a u v) * ∏ σ, 𝒱.ρ (.of fun i j => X (σ, i, j)) (u σ) (v σ)
  have hQ : ∀ x, eval x Q = ∑ u, ∑ v, a u v * ∏ σ, 𝒱.ρ (.of fun i j => x (σ, i, j)) (u σ) (v σ) := fun x => by
    simp [Q, apply_ρ, Matrix.map]
  obtain ⟨g₀, h₀⟩ := hne
  have hc : Continuous fun x : Fin N × Fin N → K => Matrix.of fun i j => x (i, j) := continuous_matrix fun _ _ => continuous_apply _
  refine (hQ fun e => g e.1 e.2.1 e.2.2).symm.trans (eval_eq_zero_of_isOpen (hU.preimage hc) ⟨fun e => g₀ e.1 e.2, h₀⟩ (fun x hx => ?_) _)
  exact (hQ _).trans (h _ ⟨_, hx, rfl⟩)

theorem twist_eq {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → S →+* R) (χ : Sˣ →* Rˣ) (g : GL (Fin N) S) :
    𝒱.twist e χ g = (χ g.det * ∏ σ, (g.map (e σ)).det ^ 𝒱.shift) • 𝒱.tens fun σ => 𝒱.ρ (g.1.map (e σ)) := by
  ext u v
  simp only [Weight.twist, Weight.rep, Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, of_apply, Units.smul_def,
    smul_eq_mul, prod_mul_distrib, Units.val_mul, Units.coe_prod, mul_assoc]
  rfl

end ArtinSoluble.L.Loc.Highest
